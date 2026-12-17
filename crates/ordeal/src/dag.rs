//! The term DAG the proven encoder consumes (issue #192 phase 3).
//!
//! The solver's assertions are lowered to a `blast_kernel::DagNode` list —
//! topologically ordered, hash-consed, variables shared by name — and the
//! Lean-proven `blast_kernel::encode` turns that DAG into the AIG, calling
//! the proven rule for every node. `blast_kernel::compact` then applies the
//! constant folding and structural hashing the shipped `aig::Aig::and`
//! used to apply gate by gate, driven by the hints [`strash_hints`]
//! computes here. Everything in this module is UNTRUSTED glue: the builder
//! decides which node to create for which term (a wrong decision changes
//! the question asked, which phase 4's certificate-carried DAG and the
//! model self-check guard against, exactly as the old term walk was), and
//! the hints only steer gate sharing and ask for the kernel's mux fold —
//! `compact` checks every hint and a wrong one costs a duplicate gate,
//! never a wrong value (`lean/BlasterCompact.lean`, `compact_sound`).
//!
//! # Why the shipped CNF is byte-identical to the term walk's
//!
//! The old walk (`solver.rs` before this phase) blasted each assertion
//! recursively, creating a variable's inputs at its first occurrence and
//! replaying every rule through `Aig::and` (fold + hash) at once. This
//! builder visits the same terms in the same post-order, interns a node at
//! the first occurrence of a subterm and reuses it afterwards; the old walk
//! re-blasted a repeated subterm, but every one of its `Aig::and` calls
//! then hit the strash, so the arena did not change. The raw arena `encode`
//! builds is therefore the concatenation, in the walk's order, of the
//! reference arenas the old bridge replayed one rule at a time, and
//! `compact` over it makes the same fold and hash decisions gate by gate
//! (`compact_and` is `Aig::and` spelled in the Aeneas fragment, the hints
//! standing in for its `HashMap`). `tests::dag_path_matches_replay_*`
//! pins that claim on every bench and oracle corpus; the
//! `cnf_gap_digest` digests and the v0.25.0 CLI byte comparison in
//! `docs/design/query-cnf-gap.md` pin it on the shipped bytes.
//!
//! That holds for [`strash_hints`], the lowering of every release up to
//! v0.37.0 (`AigOptions::V0_37`). Since v0.38.0 (issue #314) production
//! uses [`fold_hints`], which additionally asks for the kernel's
//! `mux_fold`; on a query where it fires the CNF is smaller than the term
//! walk's, and equal to the `Aig::and` replay with `AigOptions::mux` on.
//! `solver::cnf_gap_measurement::v0_37_lowering_is_byte_identical_*`
//! pins the old digests under the old hints.

use crate::blast_kernel as k;
use crate::deadline::{Clock, Expired};
use crate::eval::{self, EvalError};
use crate::term::{BoolTerm, BvTerm};
use std::collections::HashMap;

/// A lowered query: the DAG, its constant table, the asserted root nodes
/// and the variables in creation order.
#[derive(Clone, Default)]
pub struct Dag {
    /// Topologically ordered nodes (every operand index is smaller).
    pub nodes: Vec<k::DagNode>,
    /// The constant table `Const(s, w)` nodes slice, LSB first.
    pub bits: Vec<bool>,
    /// The asserted boolean nodes, one per assertion.
    pub roots: Vec<usize>,
    /// Variables in creation order: `(name, width, node)`.
    pub vars: Vec<(String, u32, usize)>,
}

/// Operator tags for the hash-consing key.
mod tag {
    pub const ADD: u8 = 1;
    pub const SUB: u8 = 2;
    pub const MUL: u8 = 3;
    pub const UDIV: u8 = 4;
    pub const UREM: u8 = 5;
    pub const AND: u8 = 6;
    pub const OR: u8 = 7;
    pub const XOR: u8 = 8;
    pub const SHL: u8 = 9;
    pub const LSHR: u8 = 10;
    pub const ASHR: u8 = 11;
    pub const ROTR: u8 = 12;
    pub const EXTRACT: u8 = 13;
    pub const CONCAT: u8 = 14;
    pub const ZEXT: u8 = 15;
    pub const SEXT: u8 = 16;
    pub const ITE: u8 = 17;
    pub const EQ: u8 = 18;
    pub const NE: u8 = 19;
    pub const ULT: u8 = 20;
    pub const ULE: u8 = 21;
    pub const UGT: u8 = 22;
    pub const UGE: u8 = 23;
    pub const SLT: u8 = 24;
    pub const SLE: u8 = 25;
    pub const SGT: u8 = 26;
    pub const SGE: u8 = 27;
    pub const NOT: u8 = 28;
    pub const BAND: u8 = 29;
    pub const BOR: u8 = 30;
    // The formerly derived ops (#192 phase 5).
    pub const BVNOT: u8 = 31;
    pub const NEG: u8 = 32;
    pub const ROTL: u8 = 33;
    pub const SDIV: u8 = 34;
    pub const SREM: u8 = 35;
}

/// Builds a [`Dag`] from (canonicalized) assertions.
#[derive(Default)]
pub struct DagBuilder {
    dag: Dag,
    /// Structural hash-consing: `(tag, operand, operand, operand)` → node.
    memo: HashMap<(u8, usize, usize, usize), usize>,
    /// Constants by `(value, width)`.
    consts: HashMap<(u128, u32), usize>,
    /// Variables by name.
    var_index: HashMap<String, usize>,
    /// Whether repeated subterms share a node. Off, every occurrence gets
    /// its own node (the `AigOptions::RAW` / `FOLD_ONLY` measurement
    /// configurations, where the old walk re-blasted repeats too).
    hash_cons: bool,
}

impl DagBuilder {
    /// A builder; `hash_cons` is the production setting (`true`).
    pub fn new(hash_cons: bool) -> Self {
        DagBuilder {
            hash_cons,
            ..Default::default()
        }
    }

    fn push(&mut self, node: k::DagNode) -> usize {
        let i = self.dag.nodes.len();
        self.dag.nodes.push(node);
        i
    }

    fn intern(&mut self, key: (u8, usize, usize, usize), node: k::DagNode) -> usize {
        if self.hash_cons
            && let Some(&i) = self.memo.get(&key)
        {
            return i;
        }
        let i = self.push(node);
        if self.hash_cons {
            self.memo.insert(key, i);
        }
        i
    }

    /// The hash-consing key of an operator node — the key [`DagBuilder::bv`]
    /// / [`DagBuilder::boolean`] intern it under; `None` for a variable or
    /// a constant (interned by name / by value instead).
    fn key_of(node: k::DagNode) -> Option<(u8, usize, usize, usize)> {
        use k::DagNode as N;
        Some(match node {
            N::Var(_) | N::Const(_, _) => return None,
            N::Add(a, b) => (tag::ADD, a, b, 0),
            N::Sub(a, b) => (tag::SUB, a, b, 0),
            N::Mul(a, b) => (tag::MUL, a, b, 0),
            N::Udiv(a, b) => (tag::UDIV, a, b, 0),
            N::Urem(a, b) => (tag::UREM, a, b, 0),
            N::And(a, b) => (tag::AND, a, b, 0),
            N::Or(a, b) => (tag::OR, a, b, 0),
            N::Xor(a, b) => (tag::XOR, a, b, 0),
            N::Shl(a, b) => (tag::SHL, a, b, 0),
            N::Lshr(a, b) => (tag::LSHR, a, b, 0),
            N::Ashr(a, b) => (tag::ASHR, a, b, 0),
            N::Rotr(a, b) => (tag::ROTR, a, b, 0),
            N::Extract(hi, lo, a) => (tag::EXTRACT, a, hi, lo),
            N::Concat(a, b) => (tag::CONCAT, a, b, 0),
            N::ZeroExt(a, by) => (tag::ZEXT, a, by, 0),
            N::SignExt(a, by) => (tag::SEXT, a, by, 0),
            N::Ite(c, t, e) => (tag::ITE, c, t, e),
            N::Eq(a, b) => (tag::EQ, a, b, 0),
            N::Ne(a, b) => (tag::NE, a, b, 0),
            N::Ult(a, b) => (tag::ULT, a, b, 0),
            N::Ule(a, b) => (tag::ULE, a, b, 0),
            N::Ugt(a, b) => (tag::UGT, a, b, 0),
            N::Uge(a, b) => (tag::UGE, a, b, 0),
            N::Slt(a, b) => (tag::SLT, a, b, 0),
            N::Sle(a, b) => (tag::SLE, a, b, 0),
            N::Sgt(a, b) => (tag::SGT, a, b, 0),
            N::Sge(a, b) => (tag::SGE, a, b, 0),
            N::Not(a) => (tag::NOT, a, 0, 0),
            N::BoolAnd(a, b) => (tag::BAND, a, b, 0),
            N::BoolOr(a, b) => (tag::BOR, a, b, 0),
            N::BvNot(a) => (tag::BVNOT, a, 0, 0),
            N::Neg(a) => (tag::NEG, a, 0, 0),
            N::Rotl(a, b) => (tag::ROTL, a, b, 0),
            N::Sdiv(a, b) => (tag::SDIV, a, b, 0),
            N::Srem(a, b) => (tag::SREM, a, b, 0),
        })
    }

    /// Intern an operator node whose operands are already nodes of this
    /// builder (TR-072: the sliver mapper finds an extended operator's
    /// core image as the operator over its operands' images). The same
    /// key as the term walk, so the node is shared with any equal one the
    /// walk built. `None` for a variable or a constant.
    pub fn intern_node(&mut self, node: k::DagNode) -> Option<usize> {
        let key = Self::key_of(node)?;
        Some(self.intern(key, node))
    }

    /// The node of a bitvector term. Visits operands left to right (the
    /// old walk's order), sort-checking each term as it did.
    pub fn bv(&mut self, t: &BvTerm) -> Result<usize, EvalError> {
        self.bv_m(t, None).map_err(Halt::eval)
    }

    /// [`DagBuilder::bv`], charging `m` (when given) the cost of each
    /// node's sort check — the size of its subterm — before it runs.
    fn bv_m(&mut self, t: &BvTerm, mut m: Option<&mut Meter<'_>>) -> Result<usize, Halt> {
        if let Some(m) = m.as_deref_mut() {
            m.charge(t)?;
        }
        let width = eval::bv_sort(t)?.width;
        Ok(match t {
            BvTerm::Const { value, .. } => {
                if let Some(&i) = self.consts.get(&(*value, width)) {
                    return Ok(i);
                }
                let s = self.dag.bits.len();
                for j in 0..width {
                    self.dag.bits.push((*value >> j) & 1 == 1);
                }
                let i = self.push(k::DagNode::Const(s, width as usize));
                self.consts.insert((*value, width), i);
                i
            }
            BvTerm::Var { name, .. } => {
                if let Some(&i) = self.var_index.get(name) {
                    return Ok(i);
                }
                let i = self.push(k::DagNode::Var(width as usize));
                self.var_index.insert(name.clone(), i);
                self.dag.vars.push((name.clone(), width, i));
                i
            }
            BvTerm::Add(a, b) => self.bin(m, tag::ADD, a, b, k::DagNode::Add)?,
            BvTerm::Sub(a, b) => self.bin(m, tag::SUB, a, b, k::DagNode::Sub)?,
            BvTerm::Mul(a, b) => self.bin(m, tag::MUL, a, b, k::DagNode::Mul)?,
            BvTerm::Udiv(a, b) => self.bin(m, tag::UDIV, a, b, k::DagNode::Udiv)?,
            BvTerm::Urem(a, b) => self.bin(m, tag::UREM, a, b, k::DagNode::Urem)?,
            BvTerm::And(a, b) => self.bin(m, tag::AND, a, b, k::DagNode::And)?,
            BvTerm::Or(a, b) => self.bin(m, tag::OR, a, b, k::DagNode::Or)?,
            BvTerm::Xor(a, b) => self.bin(m, tag::XOR, a, b, k::DagNode::Xor)?,
            BvTerm::Shl(a, b) => self.bin(m, tag::SHL, a, b, k::DagNode::Shl)?,
            BvTerm::Lshr(a, b) => self.bin(m, tag::LSHR, a, b, k::DagNode::Lshr)?,
            BvTerm::Ashr(a, b) => self.bin(m, tag::ASHR, a, b, k::DagNode::Ashr)?,
            BvTerm::Rotr(a, b) => self.bin(m, tag::ROTR, a, b, k::DagNode::Rotr)?,
            // The formerly derived ops (#192 phase 5) become nodes of their
            // own; `Solver::check`'s default path never shows them to the
            // builder (it rewrites them first), `check_with_query` does.
            BvTerm::Not(a) => {
                let x = self.bv_m(a, m)?;
                self.intern((tag::BVNOT, x, 0, 0), k::DagNode::BvNot(x))
            }
            BvTerm::Neg(a) => {
                let x = self.bv_m(a, m)?;
                self.intern((tag::NEG, x, 0, 0), k::DagNode::Neg(x))
            }
            BvTerm::Rotl(a, b) => self.bin(m, tag::ROTL, a, b, k::DagNode::Rotl)?,
            BvTerm::Sdiv(a, b) => self.bin(m, tag::SDIV, a, b, k::DagNode::Sdiv)?,
            BvTerm::Srem(a, b) => self.bin(m, tag::SREM, a, b, k::DagNode::Srem)?,
            BvTerm::Extract { hi, lo, arg } => {
                let x = self.bv_m(arg, m)?;
                let (hi, lo) = (*hi as usize, *lo as usize);
                self.intern((tag::EXTRACT, x, hi, lo), k::DagNode::Extract(hi, lo, x))
            }
            BvTerm::Concat(a, b) => self.bin(m, tag::CONCAT, a, b, k::DagNode::Concat)?,
            BvTerm::ZeroExt { by, arg } => {
                let x = self.bv_m(arg, m)?;
                let by = *by as usize;
                self.intern((tag::ZEXT, x, by, 0), k::DagNode::ZeroExt(x, by))
            }
            BvTerm::SignExt { by, arg } => {
                let x = self.bv_m(arg, m)?;
                let by = *by as usize;
                self.intern((tag::SEXT, x, by, 0), k::DagNode::SignExt(x, by))
            }
            BvTerm::Ite { cond, then_, else_ } => {
                let c = self.boolean_m(cond, m.as_deref_mut())?;
                let (x, y) = (self.bv_m(then_, m.as_deref_mut())?, self.bv_m(else_, m)?);
                self.intern((tag::ITE, c, x, y), k::DagNode::Ite(c, x, y))
            }
        })
    }

    fn bin(
        &mut self,
        mut m: Option<&mut Meter<'_>>,
        tag: u8,
        a: &BvTerm,
        b: &BvTerm,
        mk: fn(usize, usize) -> k::DagNode,
    ) -> Result<usize, Halt> {
        let (x, y) = (self.bv_m(a, m.as_deref_mut())?, self.bv_m(b, m)?);
        Ok(self.intern((tag, x, y, 0), mk(x, y)))
    }

    fn cmp(
        &mut self,
        mut m: Option<&mut Meter<'_>>,
        tag: u8,
        a: &BvTerm,
        b: &BvTerm,
        mk: fn(usize, usize) -> k::DagNode,
    ) -> Result<usize, Halt> {
        let (x, y) = (self.bv_m(a, m.as_deref_mut())?, self.bv_m(b, m)?);
        Ok(self.intern((tag, x, y, 0), mk(x, y)))
    }

    /// The node of a boolean term.
    pub fn boolean(&mut self, t: &BoolTerm) -> Result<usize, EvalError> {
        self.boolean_m(t, None).map_err(Halt::eval)
    }

    /// [`DagBuilder::boolean`] under an optional [`Meter`].
    fn boolean_m(&mut self, t: &BoolTerm, mut m: Option<&mut Meter<'_>>) -> Result<usize, Halt> {
        Ok(match t {
            BoolTerm::Eq(a, b) => self.cmp(m, tag::EQ, a, b, k::DagNode::Eq)?,
            BoolTerm::Ne(a, b) => self.cmp(m, tag::NE, a, b, k::DagNode::Ne)?,
            BoolTerm::Ult(a, b) => self.cmp(m, tag::ULT, a, b, k::DagNode::Ult)?,
            BoolTerm::Ule(a, b) => self.cmp(m, tag::ULE, a, b, k::DagNode::Ule)?,
            BoolTerm::Ugt(a, b) => self.cmp(m, tag::UGT, a, b, k::DagNode::Ugt)?,
            BoolTerm::Uge(a, b) => self.cmp(m, tag::UGE, a, b, k::DagNode::Uge)?,
            BoolTerm::Slt(a, b) => self.cmp(m, tag::SLT, a, b, k::DagNode::Slt)?,
            BoolTerm::Sle(a, b) => self.cmp(m, tag::SLE, a, b, k::DagNode::Sle)?,
            BoolTerm::Sgt(a, b) => self.cmp(m, tag::SGT, a, b, k::DagNode::Sgt)?,
            BoolTerm::Sge(a, b) => self.cmp(m, tag::SGE, a, b, k::DagNode::Sge)?,
            BoolTerm::Not(x) => {
                let x = self.boolean_m(x, m)?;
                self.intern((tag::NOT, x, 0, 0), k::DagNode::Not(x))
            }
            BoolTerm::And(a, b) => {
                let (x, y) = (self.boolean_m(a, m.as_deref_mut())?, self.boolean_m(b, m)?);
                self.intern((tag::BAND, x, y, 0), k::DagNode::BoolAnd(x, y))
            }
            BoolTerm::Or(a, b) => {
                let (x, y) = (self.boolean_m(a, m.as_deref_mut())?, self.boolean_m(b, m)?);
                self.intern((tag::BOR, x, y, 0), k::DagNode::BoolOr(x, y))
            }
        })
    }

    /// Assert a (canonicalized) boolean term: its node becomes a root.
    pub fn assert_root(&mut self, t: &BoolTerm) -> Result<(), EvalError> {
        let r = self.boolean(t)?;
        self.dag.roots.push(r);
        Ok(())
    }

    /// [`DagBuilder::assert_root`] on the clock of a bounded call (#387):
    /// the same nodes in the same order, or `Err(Ok(Expired))` once the
    /// deadline passes part-way (`Err(Err(e))` where `assert_root` fails
    /// with `e`). The walk sort-checks every subterm it enters
    /// (`eval::bv_sort`, linear in the subterm), so on a deep chain it is
    /// quadratic; each check is charged its subterm's size before it runs,
    /// from sizes taken in one linear pass first. With no deadline the
    /// sizes are not taken and this is `assert_root`.
    pub(crate) fn assert_root_until(
        &mut self,
        t: &BoolTerm,
        clock: &mut Clock,
    ) -> Result<(), Result<Expired, EvalError>> {
        if !clock.is_bounded() {
            return self.assert_root(t).map_err(Err);
        }
        let mut sizes = HashMap::new();
        bool_sizes(t, &mut sizes, clock).map_err(Ok)?;
        let mut m = Meter {
            clock,
            sizes: &sizes,
        };
        let r = self.boolean_m(t, Some(&mut m)).map_err(|h| match h {
            Halt::Expired => Ok(Expired),
            Halt::Eval(e) => Err(e),
        })?;
        self.dag.roots.push(r);
        Ok(())
    }

    /// Assert an existing boolean node of this builder (issue #374: the
    /// shared-term input builds its nodes one at a time, not from a tree).
    pub fn assert_node(&mut self, node: usize) {
        self.dag.roots.push(node);
    }

    /// The finished DAG.
    pub fn finish(self) -> Dag {
        self.dag
    }
}

/// Why a metered walk of [`DagBuilder`] stopped: an ill-sorted term (the
/// unmetered walk's error) or an expired deadline.
enum Halt {
    Eval(EvalError),
    Expired,
}

impl Halt {
    /// The error of an unmetered walk, which has no clock to expire.
    fn eval(self) -> EvalError {
        match self {
            Halt::Eval(e) => e,
            Halt::Expired => unreachable!("an unmetered walk has no clock"),
        }
    }
}

impl From<EvalError> for Halt {
    fn from(e: EvalError) -> Self {
        Halt::Eval(e)
    }
}

/// The clock of a metered [`DagBuilder`] walk and the size of every
/// bitvector subterm of the term it walks, keyed by address (the term is
/// borrowed for the whole walk, so the addresses are stable and distinct).
struct Meter<'a> {
    clock: &'a mut Clock,
    sizes: &'a HashMap<*const BvTerm, u64>,
}

impl Meter<'_> {
    /// Charge the sort check of `t`: its size.
    fn charge(&mut self, t: &BvTerm) -> Result<(), Halt> {
        let units = self.sizes.get(&std::ptr::from_ref(t)).copied().unwrap_or(1);
        self.clock.charge(units).map_err(|Expired| Halt::Expired)
    }
}

/// The size (nodes, conditions included) of every bitvector subterm under
/// `t`, one clock tick per node.
fn bool_sizes(
    t: &BoolTerm,
    sizes: &mut HashMap<*const BvTerm, u64>,
    clock: &mut Clock,
) -> Result<u64, Expired> {
    clock.tick()?;
    Ok(match t {
        BoolTerm::Eq(a, b)
        | BoolTerm::Ne(a, b)
        | BoolTerm::Ult(a, b)
        | BoolTerm::Ule(a, b)
        | BoolTerm::Ugt(a, b)
        | BoolTerm::Uge(a, b)
        | BoolTerm::Slt(a, b)
        | BoolTerm::Sle(a, b)
        | BoolTerm::Sgt(a, b)
        | BoolTerm::Sge(a, b) => 1 + bv_sizes(a, sizes, clock)? + bv_sizes(b, sizes, clock)?,
        BoolTerm::Not(x) => 1 + bool_sizes(x, sizes, clock)?,
        BoolTerm::And(a, b) | BoolTerm::Or(a, b) => {
            1 + bool_sizes(a, sizes, clock)? + bool_sizes(b, sizes, clock)?
        }
    })
}

fn bv_sizes(
    t: &BvTerm,
    sizes: &mut HashMap<*const BvTerm, u64>,
    clock: &mut Clock,
) -> Result<u64, Expired> {
    clock.tick()?;
    let n = match t {
        BvTerm::Const { .. } | BvTerm::Var { .. } => 1,
        BvTerm::Add(a, b)
        | BvTerm::Sub(a, b)
        | BvTerm::Mul(a, b)
        | BvTerm::Udiv(a, b)
        | BvTerm::Urem(a, b)
        | BvTerm::And(a, b)
        | BvTerm::Or(a, b)
        | BvTerm::Xor(a, b)
        | BvTerm::Shl(a, b)
        | BvTerm::Lshr(a, b)
        | BvTerm::Ashr(a, b)
        | BvTerm::Rotr(a, b)
        | BvTerm::Rotl(a, b)
        | BvTerm::Sdiv(a, b)
        | BvTerm::Srem(a, b)
        | BvTerm::Concat(a, b) => 1 + bv_sizes(a, sizes, clock)? + bv_sizes(b, sizes, clock)?,
        BvTerm::Not(a)
        | BvTerm::Neg(a)
        | BvTerm::Extract { arg: a, .. }
        | BvTerm::ZeroExt { arg: a, .. }
        | BvTerm::SignExt { arg: a, .. } => 1 + bv_sizes(a, sizes, clock)?,
        BvTerm::Ite { cond, then_, else_ } => {
            1 + bool_sizes(cond, sizes, clock)?
                + bv_sizes(then_, sizes, clock)?
                + bv_sizes(else_, sizes, clock)?
        }
    };
    sizes.insert(std::ptr::from_ref(t), n);
    Ok(n)
}

/// The hint that asks `blast_kernel::compact` for its checked two-level
/// fold of a mux with equal arms (`blast_kernel::mux_fold`, issue #314).
/// It names no source node, so on a gate where the fold does not apply —
/// and for every reader older than v0.38.0 — it means "no sharing". A
/// query whose hints carry it is tagged `ordeal-dag/v3`
/// (`QueryDag::encoding`).
pub const MUX_FOLD_HINT: usize = crate::query::MUX_FOLD_HINT;

/// Structural-hashing hints for `blast_kernel::compact` (untrusted): for
/// every node of the raw arena, the earlier node whose compacted gate it
/// may share — itself when there is none. Computed by running the
/// compaction's own fold and normalisation with a `HashMap` keyed on the
/// normalised operand pair, exactly the shipped `Aig::and`'s strash, so
/// `compact` reproduces the gate sharing of the old `Aig::and` replay gate
/// for gate. A hint is advice: `compact` checks each one against the gate
/// it names and ignores a wrong one.
///
/// These hints never request the mux fold: they are the lowering of every
/// release up to v0.37.0 (`AigOptions::V0_37`). The production lowering
/// since v0.38.0 is [`fold_hints`].
pub fn strash_hints(raw: &k::Aig) -> Vec<usize> {
    hints_with(raw, false, &mut Clock::unbounded()).expect(UNBOUNDED)
}

/// [`strash_hints`] plus the fold request [`MUX_FOLD_HINT`] on every gate
/// where `blast_kernel::mux_fold` applies (issue #314): the production
/// hints. The fold is tried before sharing, as `compact_and` tries it, so
/// replaying these hints through `compact` reproduces this function's
/// arena gate for gate.
pub fn fold_hints(raw: &k::Aig) -> Vec<usize> {
    hints_with(raw, true, &mut Clock::unbounded()).expect(UNBOUNDED)
}

/// [`fold_hints`] (`mux`) or [`strash_hints`] under a deadline (#375): one
/// clock tick per raw gate, `Err` once the clock expires — the hint pass
/// is linear in the raw AIG and the slowest untrusted step of a large
/// lowering, so a bounded call must be able to stop inside it.
pub(crate) fn hints_until(
    raw: &k::Aig,
    mux: bool,
    clock: &mut Clock,
) -> Result<Vec<usize>, Expired> {
    hints_with(raw, mux, clock)
}

const UNBOUNDED: &str = "an unbounded clock never expires";

/// How many hints request the mux fold — on hints from [`fold_hints`],
/// the number of gates `compact` folds away (every request there is one
/// the kernel's check accepts).
pub fn mux_fold_requests(hints: &[usize]) -> usize {
    hints.iter().filter(|h| **h == MUX_FOLD_HINT).count()
}

fn hints_with(raw: &k::Aig, mux: bool, clock: &mut Clock) -> Result<Vec<usize>, Expired> {
    let n = raw.nodes.len();
    let mut hints: Vec<usize> = Vec::with_capacity(n);
    let mut map: Vec<k::Lit> = Vec::with_capacity(n);
    // The compacted arena as `compact` will build it: `mux_fold` reads the
    // operands of the gates already there.
    let mut out = k::aig_new();
    // Sized up front (#375): growing it rehashes every entry so far in one
    // uninterruptible step, tens of milliseconds on a large raw AIG.
    let mut table: HashMap<(usize, bool, usize, bool), usize> = HashMap::with_capacity(n);
    let f = k::lit_false();
    let t = k::lit_true();
    for (i, nd) in raw.nodes.iter().enumerate() {
        clock.tick()?;
        let (lit, hint) = match *nd {
            k::Node::False => (f, i),
            k::Node::Input(j) => (k::push_input(&mut out, j), i),
            k::Node::And(x, y) => {
                let (rx, ry) = (k::map_lit(&map, x), k::map_lit(&map, y));
                if k::lit_eq(rx, f) || k::lit_eq(ry, f) || k::lit_eq(rx, k::lit_not(ry)) {
                    (f, i)
                } else if k::lit_eq(rx, t) {
                    (ry, i)
                } else if k::lit_eq(ry, t) || k::lit_eq(rx, ry) {
                    (rx, i)
                } else if mux && let (true, l) = k::mux_fold(&out, rx, ry) {
                    (l, MUX_FOLD_HINT)
                } else {
                    let (p, q) = if k::lit_le(rx, ry) {
                        (rx, ry)
                    } else {
                        (ry, rx)
                    };
                    let key = (p.node, p.neg, q.node, q.neg);
                    if let Some(&j) = table.get(&key) {
                        (map[j], j)
                    } else {
                        table.insert(key, i);
                        (k::push_and(&mut out, p, q), i)
                    }
                }
            }
        };
        map.push(lit);
        hints.push(hint);
    }
    Ok(hints)
}

/// Hints that share nothing (`AigOptions::FOLD_ONLY`: folding, no hashing).
pub fn no_hints(raw: &k::Aig) -> Vec<usize> {
    (0..raw.nodes.len()).collect()
}

// ── #192 phase 7: the term as asked, and its map to the lowered DAG ──────

/// The term as the caller asked it (#192 phase 7, `ordeal-term/v1`): the
/// assertions flattened with NO canonicalization and NO hash-consing —
/// variables shared by name, constants interned, every other subterm its
/// own node, operands before operators, left to right. The same
/// [`DagBuilder`] walk the lowered DAG comes from, minus the two things a
/// consumer cannot audit without re-running them. The trusted
/// `ordeal_lrat::check_term_dag` relates this to the lowered DAG along
/// [`term_map`]'s map.
pub fn flatten(assertions: &[BoolTerm]) -> Result<Dag, EvalError> {
    let mut builder = DagBuilder::new(false);
    for a in assertions {
        builder.assert_root(a)?;
    }
    Ok(builder.finish())
}

/// `usize::MAX`: the map entry of a term node that has no image.
pub const NO_IMAGE: usize = ordeal_cert::query::NO_IMAGE;

/// The operands of a node (the earlier nodes whose values it reads), in
/// constructor order.
fn operands(n: &k::DagNode) -> Vec<usize> {
    use k::DagNode as N;
    match *n {
        N::Var(_) | N::Const(_, _) => vec![],
        N::Extract(_, _, a)
        | N::ZeroExt(a, _)
        | N::SignExt(a, _)
        | N::Not(a)
        | N::BvNot(a)
        | N::Neg(a) => vec![a],
        N::Ite(c, t, e) => vec![c, t, e],
        N::Add(a, b)
        | N::Sub(a, b)
        | N::Mul(a, b)
        | N::Udiv(a, b)
        | N::Urem(a, b)
        | N::And(a, b)
        | N::Or(a, b)
        | N::Xor(a, b)
        | N::Shl(a, b)
        | N::Lshr(a, b)
        | N::Ashr(a, b)
        | N::Rotr(a, b)
        | N::Concat(a, b)
        | N::Eq(a, b)
        | N::Ne(a, b)
        | N::Ult(a, b)
        | N::Ule(a, b)
        | N::Ugt(a, b)
        | N::Uge(a, b)
        | N::Slt(a, b)
        | N::Sle(a, b)
        | N::Sgt(a, b)
        | N::Sge(a, b)
        | N::BoolAnd(a, b)
        | N::BoolOr(a, b)
        | N::Rotl(a, b)
        | N::Sdiv(a, b)
        | N::Srem(a, b) => vec![a, b],
    }
}

/// A node with its operands replaced by `f(operand)`; `None` if `f` has no
/// image for one of them.
pub(crate) fn map_operands(
    n: &k::DagNode,
    f: impl Fn(usize) -> Option<usize>,
) -> Option<k::DagNode> {
    use k::DagNode as N;
    Some(match *n {
        N::Var(w) => N::Var(w),
        N::Const(s, w) => N::Const(s, w),
        N::Extract(hi, lo, a) => N::Extract(hi, lo, f(a)?),
        N::ZeroExt(a, by) => N::ZeroExt(f(a)?, by),
        N::SignExt(a, by) => N::SignExt(f(a)?, by),
        N::Not(a) => N::Not(f(a)?),
        N::BvNot(a) => N::BvNot(f(a)?),
        N::Neg(a) => N::Neg(f(a)?),
        N::Ite(c, t, e) => N::Ite(f(c)?, f(t)?, f(e)?),
        N::Add(a, b) => N::Add(f(a)?, f(b)?),
        N::Sub(a, b) => N::Sub(f(a)?, f(b)?),
        N::Mul(a, b) => N::Mul(f(a)?, f(b)?),
        N::Udiv(a, b) => N::Udiv(f(a)?, f(b)?),
        N::Urem(a, b) => N::Urem(f(a)?, f(b)?),
        N::And(a, b) => N::And(f(a)?, f(b)?),
        N::Or(a, b) => N::Or(f(a)?, f(b)?),
        N::Xor(a, b) => N::Xor(f(a)?, f(b)?),
        N::Shl(a, b) => N::Shl(f(a)?, f(b)?),
        N::Lshr(a, b) => N::Lshr(f(a)?, f(b)?),
        N::Ashr(a, b) => N::Ashr(f(a)?, f(b)?),
        N::Rotr(a, b) => N::Rotr(f(a)?, f(b)?),
        N::Concat(a, b) => N::Concat(f(a)?, f(b)?),
        N::Eq(a, b) => N::Eq(f(a)?, f(b)?),
        N::Ne(a, b) => N::Ne(f(a)?, f(b)?),
        N::Ult(a, b) => N::Ult(f(a)?, f(b)?),
        N::Ule(a, b) => N::Ule(f(a)?, f(b)?),
        N::Ugt(a, b) => N::Ugt(f(a)?, f(b)?),
        N::Uge(a, b) => N::Uge(f(a)?, f(b)?),
        N::Slt(a, b) => N::Slt(f(a)?, f(b)?),
        N::Sle(a, b) => N::Sle(f(a)?, f(b)?),
        N::Sgt(a, b) => N::Sgt(f(a)?, f(b)?),
        N::Sge(a, b) => N::Sge(f(a)?, f(b)?),
        N::BoolAnd(a, b) => N::BoolAnd(f(a)?, f(b)?),
        N::BoolOr(a, b) => N::BoolOr(f(a)?, f(b)?),
        N::Rotl(a, b) => N::Rotl(f(a)?, f(b)?),
        N::Sdiv(a, b) => N::Sdiv(f(a)?, f(b)?),
        N::Srem(a, b) => N::Srem(f(a)?, f(b)?),
    })
}

/// A commutative node with its operands swapped (what `canon.rs` may do).
fn swap_comm(n: &k::DagNode) -> k::DagNode {
    use k::DagNode as N;
    match *n {
        N::Add(a, b) => N::Add(b, a),
        N::Mul(a, b) => N::Mul(b, a),
        N::And(a, b) => N::And(b, a),
        N::Or(a, b) => N::Or(b, a),
        N::Xor(a, b) => N::Xor(b, a),
        N::Eq(a, b) => N::Eq(b, a),
        N::Ne(a, b) => N::Ne(b, a),
        N::BoolAnd(a, b) => N::BoolAnd(b, a),
        N::BoolOr(a, b) => N::BoolOr(b, a),
        other => other,
    }
}

/// A comparison mirrored (`a > b` as `b < a`, …; what `canon.rs` does to
/// the four "greater" forms).
fn mirror(n: &k::DagNode) -> k::DagNode {
    use k::DagNode as N;
    match *n {
        N::Ult(a, b) => N::Ugt(b, a),
        N::Ule(a, b) => N::Uge(b, a),
        N::Ugt(a, b) => N::Ult(b, a),
        N::Uge(a, b) => N::Ule(b, a),
        N::Slt(a, b) => N::Sgt(b, a),
        N::Sle(a, b) => N::Sge(b, a),
        N::Sgt(a, b) => N::Slt(b, a),
        N::Sge(a, b) => N::Sle(b, a),
        other => other,
    }
}

/// The map from the term's nodes to the lowered DAG's (#192 phase 7):
/// `map[i]` is the DAG node term node `i` became under canonicalization
/// and hash-consing, or [`NO_IMAGE`] — the inside of a folded constant
/// subterm, whose children do not exist in the DAG. UNTRUSTED: the
/// trusted `ordeal_lrat::check_term_dag` verifies every entry (a wrong
/// map is rejected and the verdict degrades to `Unknown`, never
/// accepted on a different formula); `denotation_guard` is its positive
/// control.
///
/// Computed after the fact, with no access to the builder's tables: a
/// variable by its name (`vars`, the lowered DAG's `(name, width, node)`
/// map), a constant by its bits, an operator by the structural key of its
/// mapped image — as is, with a commutative swap, or with a comparison
/// mirror (hash-consing made each key unique) — and, when none of those
/// hits, a closed operator by the constant its value interned to: the
/// value comes from the proven encoder and simulator at the all-false
/// assignment, which is exactly how the trusted check will evaluate it.
///
/// A constant may have SEVERAL DAG nodes with the same bits (the builder
/// interns by the `u128` value, and two input constants can agree on
/// their low `w` bits and differ above), and then a parent's key may
/// exist for more than one of them too — the DAG built `mul(c, v)` over
/// both. So every term node keeps every candidate image, each with the
/// operand images its key used, and the map is resolved top-down: the
/// DAG's `roots` fix the term roots' images, a chosen image fixes its
/// operands' (the trusted check demands exactly that), and only a node
/// nothing above it reaches — the inside of a fold — takes its first
/// candidate. (TR-070: the greedy first-hit choice refused four queries
/// of `gen_corpus(0xC0FFEE, 1000)` at the root.)
pub fn term_map(
    term: &Dag,
    nodes: &[k::DagNode],
    bits: &[bool],
    roots: &[usize],
    vars: &[(String, u32, usize)],
) -> Vec<usize> {
    use k::DagNode as N;
    /// A candidate image of a term node, with the operand images its
    /// structural key used (`(term operand, image)`; empty for a variable,
    /// a constant and a fold, which constrain nothing below them).
    struct Cand {
        image: usize,
        choice: Vec<(usize, usize)>,
    }
    /// The most operand-image combinations tried for one node (the
    /// product of its operands' candidate counts is almost always 1).
    const COMBO_LIMIT: usize = 256;
    // The lowered DAG's lookup tables.
    let mut by_key: HashMap<(&'static str, Vec<usize>), usize> = HashMap::new();
    let mut by_bits: HashMap<Vec<bool>, Vec<usize>> = HashMap::new();
    for (j, n) in nodes.iter().enumerate() {
        match *n {
            N::Var(_) => {}
            N::Const(s, w) => {
                if s.saturating_add(w) <= bits.len() {
                    by_bits.entry(bits[s..s + w].to_vec()).or_default().push(j);
                }
            }
            _ => {
                by_key.entry(crate::query::node_op(n)).or_insert(j);
            }
        }
    }
    let var_by_name: HashMap<&str, usize> = vars
        .iter()
        .map(|(name, _, node)| (name.as_str(), *node))
        .collect();
    let name_of: HashMap<usize, &str> = term
        .vars
        .iter()
        .map(|(name, _, node)| (*node, name.as_str()))
        .collect();
    // The term's values under the proven encoder and simulator, all
    // inputs false, and from them which nodes are constant-valued — the
    // trusted check's own rule (`kernel::node_const`): a constant is, a
    // variable is not, an operator is iff its operands are, except the
    // three short-circuits of the evaluator behind canonicalization: an
    // `ite` with a constant condition through the branch it selects, a
    // boolean `and` / `or` with a constant operand that decides it.
    let nin: usize = term
        .nodes
        .iter()
        .map(|n| if let N::Var(w) = n { *w } else { 0 })
        .sum();
    let mut raw = k::aig_new();
    let (words, _) = k::encode(&mut raw, &term.nodes, &term.bits, &[]);
    let vals = k::simulate(&raw, &vec![false; nin]);
    let cond = |c: usize| k::eval_lit(&vals, words[c][0]);
    let mut closed: Vec<bool> = Vec::with_capacity(term.nodes.len());
    for n in &term.nodes {
        let c = match *n {
            N::Var(_) => false,
            N::Const(_, _) => true,
            N::Ite(c, t, e) => closed[c] && if cond(c) { closed[t] } else { closed[e] },
            N::BoolAnd(a, b) => {
                (closed[a] && !cond(a)) || (closed[b] && !cond(b)) || (closed[a] && closed[b])
            }
            N::BoolOr(a, b) => {
                (closed[a] && cond(a)) || (closed[b] && cond(b)) || (closed[a] && closed[b])
            }
            _ => operands(n).iter().all(|&a| closed[a]),
        };
        closed.push(c);
    }
    let lookup = |e: &k::DagNode| -> Option<usize> {
        by_key
            .get(&crate::query::node_op(e))
            .or_else(|| by_key.get(&crate::query::node_op(&swap_comm(e))))
            .or_else(|| by_key.get(&crate::query::node_op(&mirror(e))))
            .copied()
    };
    let consts = |value: &[bool]| -> Vec<Cand> {
        by_bits
            .get(value)
            .map(|cs| {
                cs.iter()
                    .map(|&j| Cand {
                        image: j,
                        choice: Vec::new(),
                    })
                    .collect()
            })
            .unwrap_or_default()
    };
    // Forward: every node's candidates, operands before operators.
    let mut cands: Vec<Vec<Cand>> = Vec::with_capacity(term.nodes.len());
    for (i, n) in term.nodes.iter().enumerate() {
        let cs: Vec<Cand> = match *n {
            N::Var(_) => name_of
                .get(&i)
                .and_then(|name| var_by_name.get(name))
                .map(|&j| {
                    vec![Cand {
                        image: j,
                        choice: Vec::new(),
                    }]
                })
                .unwrap_or_default(),
            N::Const(s, w) => consts(&term.bits[s..s + w]),
            _ => {
                // The structural lookup, over every combination of the
                // operands' candidate images (almost always one); every
                // hit is a candidate of this node, with the combination
                // that produced it.
                let ops = operands(n);
                let mut out: Vec<Cand> = Vec::new();
                if ops.iter().all(|&a| !cands[a].is_empty()) {
                    let mut idx = vec![0usize; ops.len()];
                    let mut combos = 0usize;
                    loop {
                        let choice: Vec<(usize, usize)> = ops
                            .iter()
                            .zip(&idx)
                            .map(|(&a, &c)| (a, cands[a][c].image))
                            .collect();
                        let at = |a: usize| -> Option<usize> {
                            choice.iter().find(|(x, _)| *x == a).map(|(_, img)| *img)
                        };
                        if let Some(hit) = map_operands(n, at).and_then(|e| lookup(&e))
                            && !out.iter().any(|c| c.image == hit)
                        {
                            out.push(Cand { image: hit, choice });
                        }
                        combos += 1;
                        if combos >= COMBO_LIMIT {
                            break;
                        }
                        // The next combination (mixed radix), or done.
                        let mut pos = 0;
                        loop {
                            if pos == idx.len() {
                                break;
                            }
                            idx[pos] += 1;
                            if idx[pos] < cands[ops[pos]].len() {
                                break;
                            }
                            idx[pos] = 0;
                            pos += 1;
                        }
                        if pos == idx.len() {
                            break;
                        }
                    }
                }
                if out.is_empty() && closed[i] {
                    // A fold: the constants with the node's value.
                    let value: Vec<bool> =
                        words[i].iter().map(|l| k::eval_lit(&vals, *l)).collect();
                    out = consts(&value);
                }
                out
            }
        };
        cands.push(cs);
    }
    // Backward: the DAG's roots demand the term roots' images; a chosen
    // image demands its operands'; a node nothing demands takes its first
    // candidate (the inside of a fold keeps its natural image). A demand
    // no candidate meets — only possible for a root the DAG does not have
    // — leaves the node without an image; the trusted check then rejects.
    let mut demanded: Vec<Option<usize>> = vec![None; term.nodes.len()];
    for (k, &r) in term.roots.iter().enumerate() {
        if let (Some(&dr), Some(slot)) = (roots.get(k), demanded.get_mut(r))
            && cands[r].iter().any(|c| c.image == dr)
        {
            *slot = Some(dr);
        }
    }
    let mut map: Vec<usize> = vec![NO_IMAGE; term.nodes.len()];
    for i in (0..term.nodes.len()).rev() {
        let pick = match demanded[i] {
            Some(x) => cands[i].iter().find(|c| c.image == x),
            None => cands[i].first(),
        };
        if let Some(c) = pick {
            map[i] = c.image;
            for &(a, img) in &c.choice {
                // The first demand wins; a conflict (a shared constant
                // reached through two swapped keys) is the trusted
                // check's to reject.
                demanded[a].get_or_insert(img);
            }
        }
    }
    map
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aig::{self, AigOptions};
    use crate::term::Sort;

    /// #387: the metered walk builds the same DAG as the unmetered one —
    /// same nodes in the same order, same constants, roots and variables —
    /// on a far deadline, with and without hash-consing, and over an `ite`
    /// whose condition holds comparisons (the sizes are keyed by subterm).
    #[test]
    fn metered_walk_builds_the_same_dag() {
        use std::time::{Duration, Instant};
        let mut a = var("x0", 8);
        for k in 1..300 {
            let x = var(&format!("x{}", k % 7), 8);
            a = match k % 4 {
                0 => BvTerm::Add(Box::new(a), Box::new(x)),
                1 => BvTerm::Mul(Box::new(x), Box::new(a)),
                2 => BvTerm::Ite {
                    cond: Box::new(BoolTerm::Ult(Box::new(x.clone()), Box::new(var("c", 8)))),
                    then_: Box::new(a),
                    else_: Box::new(x),
                },
                _ => BvTerm::Extract {
                    hi: 7,
                    lo: 0,
                    arg: Box::new(BvTerm::Concat(
                        Box::new(a),
                        Box::new(BvTerm::Const {
                            value: k as u128,
                            sort: Sort::new(8),
                        }),
                    )),
                },
            };
        }
        let q = BoolTerm::Or(
            Box::new(BoolTerm::Ne(Box::new(a.clone()), Box::new(var("y", 8)))),
            Box::new(BoolTerm::Not(Box::new(BoolTerm::Eq(
                Box::new(a),
                Box::new(var("x3", 8)),
            )))),
        );
        for hash_cons in [true, false] {
            let mut plain = DagBuilder::new(hash_cons);
            plain.assert_root(&q).expect("sorted");
            let mut metered = DagBuilder::new(hash_cons);
            let mut clock = Clock::until(Instant::now() + Duration::from_secs(3600));
            assert!(clock.is_bounded());
            metered
                .assert_root_until(&q, &mut clock)
                .expect("far deadline, sorted");
            let (p, m) = (plain.finish(), metered.finish());
            assert!(p.nodes == m.nodes, "nodes differ (hash_cons {hash_cons})");
            assert_eq!(p.bits, m.bits);
            assert_eq!(p.roots, m.roots);
            assert_eq!(p.vars, m.vars);
        }
    }

    fn var(name: &str, w: u32) -> BvTerm {
        BvTerm::Var {
            name: name.into(),
            sort: Sort::new(w),
        }
    }
    fn c(value: u128, w: u32) -> BvTerm {
        BvTerm::Const {
            value,
            sort: Sort::new(w),
        }
    }
    fn b(t: BvTerm) -> Box<BvTerm> {
        Box::new(t)
    }
    fn bb(t: BoolTerm) -> Box<BoolTerm> {
        Box::new(t)
    }

    /// The shipped replay (phase 2's bridge, one `Aig::and` per raw gate),
    /// as the reference for `compact`: the raw arena node by node through
    /// `aig::Aig` with the given options.
    fn replay(raw: &k::Aig, opts: AigOptions) -> (aig::Aig, Vec<aig::Lit>) {
        let mut g = aig::Aig::with_options(opts);
        let mut map: Vec<aig::Lit> = Vec::with_capacity(raw.nodes.len());
        let lift = |map: &[aig::Lit], l: k::Lit| {
            if l.neg {
                map[l.node].not()
            } else {
                map[l.node]
            }
        };
        for n in &raw.nodes {
            let r = match *n {
                k::Node::False => aig::Lit::FALSE,
                k::Node::Input(_) => g.input(),
                k::Node::And(x, y) => {
                    let (rx, ry) = (lift(&map, x), lift(&map, y));
                    g.and(rx, ry)
                }
            };
            map.push(r);
        }
        (g, map)
    }

    /// `compact` with `strash_hints` IS the `Aig::and` replay: the same
    /// arena node for node (inputs and gates, operands included) and the
    /// same literal for every raw node; and the kernel `tseitin` on it is
    /// `cnf::tseitin` on the replay, clause for clause.
    pub(crate) fn assert_compact_is_replay(raw: &k::Aig, outs: &[k::Lit], what: &str) {
        for (opts, hints) in [
            (AigOptions::default(), fold_hints(raw)),
            (AigOptions::V0_37, strash_hints(raw)),
            (AigOptions::FOLD_ONLY, no_hints(raw)),
        ] {
            let (ref_aig, ref_map) = replay(raw, opts);
            let (got, map) = k::compact(raw, &hints);
            assert_eq!(
                got.nodes.len(),
                ref_aig.num_vars() as usize,
                "{what} {opts:?}: node count"
            );
            let ref_gates: Vec<(u32, u32, u32)> = ref_aig
                .and_gates()
                .map(|(v, a, b)| (v, a.raw(), b.raw()))
                .collect();
            let got_gates: Vec<(u32, u32, u32)> = got
                .nodes
                .iter()
                .enumerate()
                .filter_map(|(i, n)| match n {
                    k::Node::And(x, y) => Some((
                        i as u32,
                        (x.node as u32) << 1 | x.neg as u32,
                        (y.node as u32) << 1 | y.neg as u32,
                    )),
                    _ => None,
                })
                .collect();
            assert_eq!(got_gates, ref_gates, "{what} {opts:?}: gates");
            for (i, (m, r)) in map.iter().zip(&ref_map).enumerate() {
                assert_eq!(
                    (m.node as u32) << 1 | m.neg as u32,
                    r.raw(),
                    "{what} {opts:?}: map of raw node {i}"
                );
            }
            let mapped = k::map_word(&map, outs);
            let ref_outs: Vec<aig::Lit> = outs
                .iter()
                .map(|&l| {
                    if l.neg {
                        ref_map[l.node].not()
                    } else {
                        ref_map[l.node]
                    }
                })
                .collect();
            let (ref_cnf, _) = crate::cnf::tseitin(&ref_aig, &ref_outs);
            let cnf = k::tseitin(&got, &mapped);
            assert_eq!(
                ref_cnf.num_vars as usize,
                got.nodes.len(),
                "{what} {opts:?}: num_vars"
            );
            assert_eq!(ref_cnf.clauses, cnf, "{what} {opts:?}: CNF");
        }
    }

    // rivet: verifies VER-061
    /// The DAG path's compaction equals the shipped replay on a query that
    /// exercises folding (constants), sharing (a repeated subterm) and
    /// every boolean connective.
    #[test]
    fn compact_matches_replay_on_a_shared_query() {
        let x = var("x", 8);
        let y = var("y", 8);
        let t = BvTerm::Add(b(x.clone()), b(y.clone()));
        let q = vec![
            BoolTerm::Or(
                bb(BoolTerm::Ult(b(t.clone()), b(c(17, 8)))),
                bb(BoolTerm::Not(bb(BoolTerm::Eq(
                    b(BvTerm::Mul(b(t.clone()), b(c(3, 8)))),
                    b(BvTerm::And(b(x.clone()), b(c(0xF0, 8)))),
                )))),
            ),
            BoolTerm::And(
                bb(BoolTerm::Sle(b(t), b(y))),
                bb(BoolTerm::Ne(b(x), b(c(0, 8)))),
            ),
        ];
        let mut bld = DagBuilder::new(true);
        for a in &q {
            bld.assert_root(&crate::canon::canonicalize_bool(a))
                .unwrap();
        }
        let dag = bld.finish();
        assert_eq!(dag.roots.len(), 2);
        let mut raw = k::aig_new();
        let (_, outs) = k::encode(&mut raw, &dag.nodes, &dag.bits, &dag.roots);
        assert!(
            raw.nodes.len() > 100,
            "the raw arena holds the full circuits"
        );
        assert_compact_is_replay(&raw, &outs, "shared query");
    }

    /// `x udiv d` (or `urem`) compared with `y`, both `w` bits wide: a
    /// query whose raw arena holds one full restoring divider.
    fn div_query(urem: bool, w: u32, d: BvTerm) -> BoolTerm {
        let x = var("x", w);
        let lhs = if urem {
            BvTerm::Urem(b(x), b(d))
        } else {
            BvTerm::Udiv(b(x), b(d))
        };
        BoolTerm::Eq(b(lhs), b(var("y", w)))
    }

    fn raw_of(q: &BoolTerm) -> (k::Aig, Vec<k::Lit>) {
        let mut bld = DagBuilder::new(true);
        bld.assert_root(&crate::canon::canonicalize_bool(q))
            .unwrap();
        let dag = bld.finish();
        let mut raw = k::aig_new();
        let (_, outs) = k::encode(&mut raw, &dag.nodes, &dag.bits, &dag.roots);
        (raw, outs)
    }

    // rivet: verifies VER-096
    /// #314, the fold's meaning, exhaustively: `compact` with the fold
    /// hints carries EVERY raw node's value (the statement of
    /// `compact_sound`, here over every input assignment), at the odd
    /// widths 3 and 5 where the #182 class hid, for `udiv` and `urem` by
    /// every constant and by a variable. The fold fires on every
    /// power-of-two divisor, `k * (w - k)` times for `2^k` — the muxes
    /// `ge ? r : r` of the remainder bits below the divisor's set bit —
    /// and the arena it leaves is the `Aig::and` replay's, gate for gate.
    #[test]
    fn mux_fold_carries_every_node_value_at_odd_widths() {
        let mut fired_total = 0usize;
        let mut check = |q: &BoolTerm, n_in: u32, expect: Option<usize>, what: &str| {
            let (raw, outs) = raw_of(q);
            let hints = fold_hints(&raw);
            let fired = mux_fold_requests(&hints);
            if let Some(e) = expect {
                assert_eq!(fired, e, "{what}: fold count");
            }
            fired_total += fired;
            let (folded, map) = k::compact(&raw, &hints);
            let (legacy, lmap) = k::compact(&raw, &strash_hints(&raw));
            assert!(
                legacy.nodes.len() - folded.nodes.len() >= fired,
                "{what}: every fold removes at least its own gate"
            );
            for bits in 0u32..1 << n_in {
                let inputs: Vec<bool> = (0..n_in).map(|j| bits >> j & 1 == 1).collect();
                let v_raw = k::simulate(&raw, &inputs);
                let v_new = k::simulate(&folded, &inputs);
                let v_old = k::simulate(&legacy, &inputs);
                for i in 0..raw.nodes.len() {
                    assert_eq!(
                        k::eval_lit(&v_new, map[i]),
                        v_raw[i],
                        "{what}: raw node {i} under inputs {bits:#b}"
                    );
                    assert_eq!(k::eval_lit(&v_old, lmap[i]), v_raw[i], "{what}: legacy");
                }
            }
            assert_compact_is_replay(&raw, &outs, what);
        };
        for w in [3u32, 5] {
            for d in 0..1u128 << w {
                for urem in [false, true] {
                    // The divisor is a constant: inputs are x and y.
                    let expect = (d != 0 && d.is_power_of_two()).then(|| {
                        let kk = d.trailing_zeros() as usize;
                        kk * (w as usize - kk)
                    });
                    check(
                        &div_query(urem, w, c(d, w)),
                        2 * w,
                        expect,
                        &format!("w={w} d={d} urem={urem}"),
                    );
                }
            }
        }
        // A variable divisor at width 3 (x, d, y: 9 inputs).
        for urem in [false, true] {
            check(
                &div_query(urem, 3, var("d", 3)),
                9,
                None,
                &format!("w=3 variable divisor urem={urem}"),
            );
        }
        assert!(fired_total > 0, "the fold never fired: the test is vacuous");
    }

    // rivet: verifies VER-096
    /// #314: `fold_hints` only ever ADDS the fold request to
    /// `strash_hints`. Where the fold applies nowhere the two hint lists
    /// are equal, so such a query keeps its `ordeal-dag/v1` / `v2` tag,
    /// its CNF and its hash; and a fold request on a gate the fold does
    /// not apply to is harmless — the kernel's own check declines it.
    #[test]
    fn fold_hints_are_strash_hints_plus_requests() {
        let x = var("x", 8);
        let y = var("y", 8);
        let no_mux = BoolTerm::Ult(b(BvTerm::Add(b(x.clone()), b(y.clone()))), b(c(17, 8)));
        let (raw, _) = raw_of(&no_mux);
        assert_eq!(fold_hints(&raw), strash_hints(&raw));
        assert_eq!(mux_fold_requests(&fold_hints(&raw)), 0);

        let (raw, outs) = raw_of(&div_query(false, 8, c(16, 8)));
        let (fold, plain) = (fold_hints(&raw), strash_hints(&raw));
        assert_eq!(mux_fold_requests(&fold), 4 * 4);
        assert_eq!(mux_fold_requests(&plain), 0);
        // Requesting the fold EVERYWHERE: it is taken where the check
        // passes and declined elsewhere, and no output changes.
        let all = vec![MUX_FOLD_HINT; raw.nodes.len()];
        let (a_all, m_all) = k::compact(&raw, &all);
        let (a_ref, m_ref) = k::compact(&raw, &fold);
        let (o_all, o_ref) = (k::map_word(&m_all, &outs), k::map_word(&m_ref, &outs));
        for bits in 0u32..1 << 16 {
            let inputs: Vec<bool> = (0..16).map(|j| bits >> j & 1 == 1).collect();
            assert_eq!(
                k::eval_lit(&k::simulate(&a_all, &inputs), o_all[0]),
                k::eval_lit(&k::simulate(&a_ref, &inputs), o_ref[0]),
            );
        }
    }

    // rivet: verifies VER-096
    /// #314, adversarial hints: a bundle's hints are untrusted, so the
    /// kernel's own shape check in `mux_fold` is all that stands between a
    /// fold request on a gate that is NOT `g ? r : r` and a wrong CNF.
    /// Requesting the fold on EVERY node of queries full of near-miss
    /// shapes (`!(a & r) & !(c & r)` with `c != !a` arises in adders,
    /// comparators, multipliers and dividers) must still carry every raw
    /// node's value under every input. A guard weakened to check only the
    /// shared operand passed every other Rust test and is caught here.
    #[test]
    fn mux_fold_requested_everywhere_keeps_every_node_value() {
        // Every gate pair over the literals of three inputs, and every
        // `!g1 & !g2` over them in both operand orders: the true mux
        // shapes in both of `mux_fold`'s branches and every near miss.
        let mut raw = k::aig_new();
        let ins: Vec<k::Lit> = (0..3).map(|i| k::push_input(&mut raw, i)).collect();
        let lits: Vec<k::Lit> = ins.iter().flat_map(|&l| [l, k::lit_not(l)]).collect();
        let mut gates = Vec::new();
        for &p in &lits {
            for &q in &lits {
                gates.push(k::push_and(&mut raw, p, q));
            }
        }
        for &g1 in &gates {
            for &g2 in &gates {
                k::push_and(&mut raw, k::lit_not(g1), k::lit_not(g2));
            }
        }
        let all = vec![MUX_FOLD_HINT; raw.nodes.len()];
        let (folded, map) = k::compact(&raw, &all);
        // Baseline: a hint that names no node and requests nothing (no
        // sharing, no fold), so the only difference is the fold.
        let (plain, _) = k::compact(&raw, &vec![usize::MAX - 1; raw.nodes.len()]);
        assert!(
            folded.nodes.len() < plain.nodes.len(),
            "no fold was taken anywhere: the test is vacuous"
        );
        for bits in 0u32..8 {
            let inputs: Vec<bool> = (0..3).map(|j| bits >> j & 1 == 1).collect();
            let v_raw = k::simulate(&raw, &inputs);
            let v_new = k::simulate(&folded, &inputs);
            for i in 0..raw.nodes.len() {
                assert_eq!(
                    k::eval_lit(&v_new, map[i]),
                    v_raw[i],
                    "raw node {i} under inputs {bits:#b}, fold requested everywhere"
                );
            }
        }
    }

    // rivet: verifies VER-061
    /// Wrong hints are harmless: pointing every gate at node 0, at a
    /// random earlier node, or past the end gives a correct (merely
    /// unshared) arena whose outputs simulate like the raw ones.
    #[test]
    fn wrong_hints_only_cost_sharing() {
        let x = var("x", 6);
        let y = var("y", 6);
        let q = BoolTerm::Eq(
            b(BvTerm::Mul(b(x.clone()), b(y.clone()))),
            b(BvTerm::Mul(b(y), b(x))),
        );
        let mut bld = DagBuilder::new(true);
        bld.assert_root(&q).unwrap();
        let dag = bld.finish();
        let mut raw = k::aig_new();
        let (_, outs) = k::encode(&mut raw, &dag.nodes, &dag.bits, &dag.roots);
        let n = raw.nodes.len();
        let good = strash_hints(&raw);
        let (ref_aig, ref_map) = k::compact(&raw, &good);
        let ref_out = k::map_word(&ref_map, &outs);
        let bad_sets: [Vec<usize>; 4] = [
            vec![0; n],
            (0..n).map(|i| (i * 7919) % n).collect(),
            vec![usize::MAX; n],
            vec![],
        ];
        for (k_, bad) in bad_sets.iter().enumerate() {
            let (aig2, map2) = k::compact(&raw, bad);
            let out2 = k::map_word(&map2, &outs);
            assert!(
                aig2.nodes.len() >= ref_aig.nodes.len(),
                "hint set {k_}: no better than the real strash"
            );
            for bits in 0u32..4096 {
                let inputs: Vec<bool> = (0..12).map(|j| bits >> j & 1 == 1).collect();
                let v_raw = k::eval_lit(&k::simulate(&raw, &inputs), outs[0]);
                let v_ref = k::eval_lit(&k::simulate(&ref_aig, &inputs), ref_out[0]);
                let v2 = k::eval_lit(&k::simulate(&aig2, &inputs), out2[0]);
                assert_eq!(v_raw, v_ref, "hinted compaction preserves the output");
                assert_eq!(v_raw, v2, "hint set {k_}: wrong hints preserve the output");
            }
        }
    }
}

/// #192 evidence before proof: the untrusted translation from a term to the
/// trusted crate's DAG — `canon.rs`, `dag.rs` and the model→inputs glue —
/// checked against the independent evaluator `eval.rs`. For random
/// assertions over every operator at the odd widths the #182 class hid at,
/// and random models, `ordeal_lrat::check_query_model` (proven against the
/// Lean `BitVec` semantics of the DAG) must accept exactly when `eval.rs`
/// says the ORIGINAL assertion holds. A translation bug that changes the
/// meaning of a term shows up as a disagreement here.
#[cfg(test)]
mod denotation_guard {
    use super::DagBuilder;
    use crate::eval::{self, Env};
    use crate::query::{QueryDag, QueryInputs};
    use crate::solver::Model;
    use crate::term::{BoolTerm, BvTerm, Sort};
    use ordeal_lrat as k;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
        fn value(&mut self, w: u32) -> u128 {
            let r = (u128::from(self.next()) << 64) | u128::from(self.next());
            // Bias toward the edge values the SMT-LIB corner cases live at.
            let v = match self.below(6) {
                0 => 0,
                1 => u128::MAX,
                2 => 1,
                3 => 1u128 << (w - 1),
                _ => r,
            };
            if w >= 128 { v } else { v & ((1u128 << w) - 1) }
        }
    }

    /// The widths: the odd ones #182 hid at, the powers of two, and the
    /// extremes.
    const WIDTHS: [u32; 10] = [1, 3, 5, 8, 12, 16, 24, 32, 64, 128];

    fn b<T>(t: T) -> Box<T> {
        Box::new(t)
    }

    fn var(w: u32, k: u64) -> BvTerm {
        BvTerm::Var {
            name: format!("v{w}_{k}"),
            sort: Sort::new(w),
        }
    }

    /// A random term of exactly width `w`.
    fn gen_bv(rng: &mut Rng, w: u32, depth: u32) -> BvTerm {
        if depth == 0 || rng.below(4) == 0 {
            return if rng.below(3) == 0 {
                BvTerm::Const {
                    value: rng.value(w),
                    sort: Sort::new(w),
                }
            } else {
                var(w, rng.below(3))
            };
        }
        let d = depth - 1;
        let sub = |rng: &mut Rng| gen_bv(rng, w, d);
        match rng.below(24) {
            0 => BvTerm::Add(b(sub(rng)), b(sub(rng))),
            1 => BvTerm::Sub(b(sub(rng)), b(sub(rng))),
            2 => BvTerm::Mul(b(sub(rng)), b(sub(rng))),
            3 => BvTerm::Udiv(b(sub(rng)), b(sub(rng))),
            4 => BvTerm::Urem(b(sub(rng)), b(sub(rng))),
            5 => BvTerm::And(b(sub(rng)), b(sub(rng))),
            6 => BvTerm::Or(b(sub(rng)), b(sub(rng))),
            7 => BvTerm::Xor(b(sub(rng)), b(sub(rng))),
            8 => BvTerm::Shl(b(sub(rng)), b(sub(rng))),
            9 => BvTerm::Lshr(b(sub(rng)), b(sub(rng))),
            10 => BvTerm::Ashr(b(sub(rng)), b(sub(rng))),
            11 => BvTerm::Rotr(b(sub(rng)), b(sub(rng))),
            12 => BvTerm::Rotl(b(sub(rng)), b(sub(rng))),
            13 => BvTerm::Sdiv(b(sub(rng)), b(sub(rng))),
            14 => BvTerm::Srem(b(sub(rng)), b(sub(rng))),
            15 => BvTerm::Not(b(sub(rng))),
            16 => BvTerm::Neg(b(sub(rng))),
            17 => BvTerm::Ite {
                cond: b(gen_bool(rng, d)),
                then_: b(sub(rng)),
                else_: b(sub(rng)),
            },
            // Width-changing constructs, each producing exactly `w`.
            18 if w > 1 => {
                let lo_w = 1 + rng.below(u64::from(w - 1)) as u32;
                BvTerm::Concat(b(gen_bv(rng, w - lo_w, d)), b(gen_bv(rng, lo_w, d)))
            }
            19 if w < 128 => {
                let wider = w + 1 + rng.below(u64::from(128 - w).min(16)) as u32;
                let lo = rng.below(u64::from(wider - w + 1)) as u32;
                BvTerm::Extract {
                    hi: lo + w - 1,
                    lo,
                    arg: b(gen_bv(rng, wider, d)),
                }
            }
            20 | 21 if w > 1 => {
                let by = 1 + rng.below(u64::from(w - 1)) as u32;
                let arg = b(gen_bv(rng, w - by, d));
                if rng.below(2) == 0 {
                    BvTerm::ZeroExt { by, arg }
                } else {
                    BvTerm::SignExt { by, arg }
                }
            }
            // Commuted operands, so canonicalization's reordering is hit.
            _ => {
                let (x, y) = (sub(rng), sub(rng));
                BvTerm::Add(
                    b(BvTerm::Mul(b(x.clone()), b(y.clone()))),
                    b(BvTerm::Mul(b(y), b(x))),
                )
            }
        }
    }

    // rivet: verifies VER-073
    /// TR-073: `dag::flatten` is the differential twin of the trusted
    /// `ordeal_lrat::flatten_tree` — node for node, bit for bit, variable
    /// for variable — on 1500 seeded assertion sets of this generator,
    /// and the copy into the kernel's tree round-trips on each.
    #[test]
    fn flatten_tree_matches_dag_flatten_on_the_seeded_assertions() {
        let mut rng = Rng(0x7_7E73_F1A7_0001);
        let mut checked = 0usize;
        for case in 0..1500 {
            let n = 1 + rng.below(3) as usize;
            let assertions: Vec<BoolTerm> = (0..n).map(|_| gen_bool(&mut rng, 3)).collect();
            let twin = super::flatten(&assertions).expect("well-sorted");
            let flat = ordeal_lrat::flatten_tree(&crate::mirror::of_bools(&assertions))
                .expect("the kernel accepts a well-sorted closed tree");
            let nodes = ordeal_lrat::project_core(&flat.nodes).expect("closed");
            assert!(nodes == twin.nodes, "case {case}: nodes differ");
            assert_eq!(flat.bits, twin.bits, "case {case}: bits differ");
            assert_eq!(flat.roots, twin.roots, "case {case}: roots differ");
            assert_eq!(
                crate::mirror::var_table(&flat).expect("utf-8"),
                twin.vars,
                "case {case}: variable tables differ"
            );
            assert!(flat.side.is_empty());
            for a in &assertions {
                let back = crate::mirror::to_bool(&crate::mirror::of_bool(a)).expect("closed");
                assert_eq!(
                    format!("{back:?}"),
                    format!("{a:?}"),
                    "case {case}: round trip"
                );
            }
            checked += 1;
        }
        assert_eq!(checked, 1500);
    }

    fn gen_bool(rng: &mut Rng, depth: u32) -> BoolTerm {
        if depth == 0 || rng.below(3) != 0 {
            let w = WIDTHS[rng.below(WIDTHS.len() as u64) as usize];
            let d = depth.min(2);
            let (x, y) = (b(gen_bv(rng, w, d)), b(gen_bv(rng, w, d)));
            return match rng.below(10) {
                0 => BoolTerm::Eq(x, y),
                1 => BoolTerm::Ne(x, y),
                2 => BoolTerm::Ult(x, y),
                3 => BoolTerm::Ule(x, y),
                4 => BoolTerm::Ugt(x, y),
                5 => BoolTerm::Uge(x, y),
                6 => BoolTerm::Slt(x, y),
                7 => BoolTerm::Sle(x, y),
                8 => BoolTerm::Sgt(x, y),
                _ => BoolTerm::Sge(x, y),
            };
        }
        let d = depth - 1;
        match rng.below(3) {
            0 => BoolTerm::Not(b(gen_bool(rng, d))),
            1 => BoolTerm::And(b(gen_bool(rng, d)), b(gen_bool(rng, d))),
            _ => BoolTerm::Or(b(gen_bool(rng, d)), b(gen_bool(rng, d))),
        }
    }

    /// Does the trusted crate accept the assertion under `env`, after the
    /// production translation (optionally rewriting the derived ops first,
    /// as the default path does)?
    fn trusted_accepts(a: &BoolTerm, env: &Env, rewrite: bool) -> bool {
        let a = if rewrite {
            crate::lowering::expand_bool(a).expect("well-sorted")
        } else {
            a.clone()
        };
        let a = crate::canon::canonicalize_bool(&a);
        let mut builder = DagBuilder::new(true);
        builder.assert_root(&a).expect("well-sorted");
        let dag = builder.finish();
        let query = QueryDag {
            nodes: dag.nodes,
            bits: dag.bits,
            roots: dag.roots,
            hints: Vec::new(),
        };
        let model = Model {
            assignments: env.iter().map(|(k, v)| (k.clone(), *v)).collect(),
        };
        let inputs = QueryInputs::from_model(&query, &dag.vars, &model);
        match k::check_query_model(&query.nodes, &query.bits, &query.roots, &inputs.bits) {
            Ok(()) => true,
            Err(k::ModelError::RootFalse { .. }) => false,
            Err(e) => panic!("the DAG of a well-sorted assertion was refused: {e:?}"),
        }
    }

    /// The term-to-DAG correspondence of the production translation of
    /// `a` — `canon` + `DagBuilder` against `flatten` + `term_map` — is
    /// accepted by the trusted `check_term_dag`.
    fn term_is_mapped_and_accepted(a: &BoolTerm, case: usize) {
        terms_are_mapped_and_accepted(std::slice::from_ref(a), &format!("case {case}"));
    }

    /// The same for a whole assertion set (the production lowering
    /// canonicalizes each assertion and builds one hash-consed DAG).
    fn terms_are_mapped_and_accepted(assertions: &[BoolTerm], what: &str) {
        let mut builder = DagBuilder::new(true);
        for a in assertions {
            let canon = crate::canon::canonicalize_bool(a);
            builder.assert_root(&canon).expect("well-sorted");
        }
        let dag = builder.finish();
        let query = QueryDag {
            nodes: dag.nodes,
            bits: dag.bits,
            roots: dag.roots,
            hints: Vec::new(),
        };
        let term = <crate::query::QueryTerm as crate::query::QueryTermFlatten>::flatten(
            assertions, &query, &dag.vars,
        )
        .expect("well-sorted");
        assert_eq!(
            term.check(&query),
            Ok(()),
            "{what}: the trusted term check must accept the production translation of {assertions:?} (map {:?})",
            term.map
        );
    }

    // rivet: verifies VER-070
    /// TR-070 regression, found by the default-path verdict scan over
    /// `oracle::gen_corpus(0xC0FFEE, 1000)` (query 140, and three more):
    /// two input constants with equal low bits are two DAG constant nodes
    /// (the builder interns by the `u128` value), and when BOTH `mul(c, v)`
    /// keys exist in the DAG — one per constant — a term parent must take
    /// the one the DAG built above it, which only the root tells. The old
    /// `term_map` committed the first candidate that hit, mapped the
    /// `bvnot` above it to nothing, and the trusted check rejected the
    /// root; the verdict degraded to `Unknown`.
    #[test]
    fn term_map_resolves_equal_bits_constants_from_the_roots() {
        let b = Box::new;
        let v = BvTerm::Var {
            name: "v".into(),
            sort: Sort::new(3),
        };
        let c_lo = BvTerm::Const {
            value: 5,
            sort: Sort::new(3),
        }; // bits 101
        let c_hi = BvTerm::Const {
            value: (1u128 << 64) + 5,
            sort: Sort::new(3),
        }; // bits 101 too, another node
        let a1 = BoolTerm::Eq(b(BvTerm::Mul(b(c_lo.clone()), b(v.clone()))), b(v.clone()));
        let a2 = BoolTerm::Eq(
            b(BvTerm::Not(b(BvTerm::Mul(b(c_hi.clone()), b(v.clone()))))),
            b(v.clone()),
        );
        terms_are_mapped_and_accepted(&[a1.clone(), a2.clone()], "lo first");
        terms_are_mapped_and_accepted(&[a2, a1], "hi first");
        // And with the ambiguity on a root itself: both `ult(v, c)` keys
        // exist, and only the DAG's root list says which is which.
        let r1 = BoolTerm::Ult(b(v.clone()), b(c_lo));
        let r2 = BoolTerm::Ult(b(v), b(c_hi));
        terms_are_mapped_and_accepted(&[r1.clone(), r2.clone()], "roots lo first");
        terms_are_mapped_and_accepted(&[r2, r1], "roots hi first");
    }

    fn env_for(rng: &mut Rng) -> Env {
        let mut env = Env::new();
        // Every width: Concat / Extract / ZeroExt / SignExt reach widths
        // outside WIDTHS.
        for w in 1..=128u32 {
            for k in 0..3 {
                env.insert(format!("v{w}_{k}"), rng.value(w));
            }
        }
        env
    }

    // rivet: verifies VER-068
    // rivet: verifies VER-069
    #[test]
    fn dag_translation_agrees_with_the_evaluator() {
        let mut rng = Rng(0x0192_DE40_7A71_0001);
        let (mut trues, mut falses) = (0u32, 0u32);
        for i in 0..1500 {
            let a = gen_bool(&mut rng, 3);
            let env = env_for(&mut rng);
            let want = eval::eval_bool(&a, &env).expect("well-sorted");
            // canon.rs alone must preserve the meaning…
            assert_eq!(
                eval::eval_bool(&crate::canon::canonicalize_bool(&a), &env),
                Ok(want),
                "case {i}: canonicalization changed the value of {a:?}"
            );
            // …and so must the whole translation, on both paths.
            for rewrite in [false, true] {
                assert_eq!(
                    trusted_accepts(&a, &env, rewrite),
                    want,
                    "case {i} (rewrite = {rewrite}): the trusted DAG value differs from eval.rs for {a:?} under {env:?}"
                );
            }
            // #192 phase 7 (TR-069): the production translation is also
            // accepted by the trusted term-to-DAG check — the positive
            // control of `term_map` on every operator and width.
            term_is_mapped_and_accepted(&a, i);
            if want { trues += 1 } else { falses += 1 }
        }
        // Both outcomes must be well represented, or the check is lopsided.
        assert!(
            trues > 300 && falses > 300,
            "trues {trues}, falses {falses}"
        );
    }
}

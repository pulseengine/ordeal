//! Shared-term (DAG) input (issue #374): a term built once and referenced
//! many times, for the closed core and for the array / UF sliver.
//!
//! [`BvTerm`] / [`BoolTerm`] and the sliver's [`ArrayTerm`] / [`ExtBvTerm`]
//! hold their children by `Box`, so a caller has to copy a shared subterm
//! into every place that uses it, and a term whose subterms are reused at
//! every level (loom's store chains, whose stored values are loads from the
//! memory below) grows exponentially in the number of levels. A
//! [`TermDag`] is an arena instead: every constructor takes the HANDLES of
//! nodes built before it ([`BvId`], [`BoolId`], [`ArrayId`]) and returns
//! the handle of the new node, so a node is built once and referenced as
//! often as the caller likes.
//!
//! # Why an arena, and why it means exactly its tree expansion
//!
//! - **No cycles, by construction.** A handle exists only once its node is
//!   in the arena, and a node's operands are handles the caller already
//!   holds, so every operand index is smaller than the node's own: the
//!   arena is topologically ordered as it is built, and no API can make a
//!   node reach itself. (`Rc` would rule out cycles too, but it is not
//!   `Send`, needs pointer-identity hashing to memoize, and every pass
//!   below would first have to sort it; the arena IS the node list the
//!   kernel's checks are stated over.)
//! - **No mutable sharing.** The arena is append-only: no method changes or
//!   removes a node, so a handle denotes the same term forever.
//! - **No foreign handles.** Every handle carries the id of the arena that
//!   issued it; a handle from another arena, or the handle of a node whose
//!   construction failed, is refused (it can never alias a node of this
//!   arena).
//! - **Well-sorted at construction.** Each node's sort is computed from its
//!   operands' when it is built, with the evaluator's rules (`eval::bv_sort`)
//!   and the sliver's (BV32 indices, BV8 values, one signature per
//!   function); a variable name has one width. A node that fails is not
//!   built: its handle is refused wherever it is used, and the first
//!   failure is kept for diagnosis ([`TermDag::error`]).
//! - **Structural sharing.** Identical nodes are one node (hash-consing on
//!   the operator and the operand handles; variables by name, constants by
//!   bits). Two equal handles mean the same term; that is all it changes.
//!
//! The meaning of a node is the operation applied to the meanings of its
//! operands, so a node means exactly the tree it expands to
//! ([`TermDag::tree_size`] counts that tree without building it).
//!
//! # How a DAG is decided ([`crate::Solver::from_dag`])
//!
//! Every pass between the input and the CNF visits each node of the DAG
//! once and memoizes by node index; none walks the tree expansion:
//!
//! 1. **Extraction** ([`TermDag::sub_dag`]): the nodes the asserted roots
//!    reach, copied in order into a fresh arena (one visit per node).
//! 2. **The trusted copy.** A closed DAG is copied node for node into the
//!    kernel's node list — the `ordeal-term/v2` term the trusted
//!    `check_term_dag` relates to the solver's DAG. A DAG with arrays or
//!    calls is copied node for node into the kernel's extended node list
//!    (`ordeal-ext/v1`), where a `select` lists its store chain in the
//!    side table (the kernel's format: one entry per level of the chain
//!    under each `select`). This copy replaces, for DAG input, the
//!    mirror-and-flatten of trees (`crate::mirror`, `flatten_tree`); like
//!    the mirror it decides nothing, and like the mirror it is trusted.
//! 3. **Sliver elimination** (untrusted, verified by the trusted
//!    `check_sliver_lowering`): eager read-over-write and Ackermannization
//!    into a hash-consed core arena, memoized on `(store node, index
//!    node)` and on `(function, argument nodes)`.
//! 4. **Canonicalization and DAG building** (untrusted): `canon.rs`'s
//!    rewrites — constant folding, commutative ordering (by node index
//!    instead of by printed form), comparison mirroring — one node at a
//!    time into the hash-consing `dag::DagBuilder`.
//! 5. The proven `encode` / `compact` / `tseitin`, the search and the
//!    trusted gate, unchanged: they are stated over node lists already.
//!
//! Sizes are linear in the DAG, except two terms that are the sliver's
//! own and that tree input pays too: the side table lists, per `select`,
//! every level of its store chain (the kernel's `ExtNode::Select` format),
//! and congruence relates every pair of reads of one array (every pair of
//! calls of one function).

use crate::blast_kernel::DagNode;
use crate::dag::{Dag, DagBuilder};
use crate::deadline::{Clock, Expired};
use crate::eval::{self, Env, EvalError};
use crate::query::{NO_IMAGE, SliverBlock};
use crate::sliver::{ArrayTerm, ExtBoolTerm, ExtBvTerm, ExtOp, ExtQuery};
use crate::term::{BoolTerm, BvTerm, Sort};
use ordeal_lrat::ExtNode;
use std::collections::{BTreeSet, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};

/// Arena ids: every [`TermDag`] gets its own, so a handle can be traced to
/// the arena that issued it.
static NEXT_DAG: AtomicUsize = AtomicUsize::new(1);

/// The index a refused construction returns: never a node of any arena.
const NONE: usize = usize::MAX;

/// The width recorded for a boolean node.
const BOOL: u32 = 0;
/// The width recorded for an array node.
const ARRAY: u32 = u32::MAX;

/// A bitvector node of a [`TermDag`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BvId {
    dag: usize,
    ix: usize,
}

/// A boolean node of a [`TermDag`] — what a query asserts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BoolId {
    dag: usize,
    ix: usize,
}

/// An array node of a [`TermDag`]: a base array or a `store` over one.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ArrayId {
    dag: usize,
    ix: usize,
}

/// Why a node of a [`TermDag`] could not be built, or why a query over it
/// was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum DagError {
    /// A handle from another arena, or the handle of a node whose own
    /// construction failed.
    ForeignHandle,
    /// An ill-sorted operation.
    Sort {
        /// The operation, spelled as in a certificate's node list
        /// (`"add"`, `"extract"`, `"ite"`, …; `"const"` / `"var"` for a
        /// leaf at an unsupported width).
        op: &'static str,
        /// The sort error, as [`Solver::validate`](crate::Solver::validate)
        /// reports it for a tree.
        error: EvalError,
    },
    /// A variable name used at two widths.
    NameWidth {
        /// The name.
        name: String,
        /// The width it was first declared at.
        first: u32,
        /// The width of the conflicting declaration.
        second: u32,
    },
    /// A `select` / `store` index that is not BV32, or a stored value that
    /// is not BV8 (the sliver's [`crate::sliver::SliverError::BadArraySort`]).
    BadArraySort,
    /// A `pure_call` whose argument widths or result width disagree with
    /// an earlier call of the same function.
    InconsistentCall {
        /// The function.
        name: String,
    },
}

impl std::fmt::Display for DagError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            DagError::ForeignHandle => write!(f, "a handle from another TermDag or a failed node"),
            DagError::Sort { op, error } => write!(f, "ill-sorted {op}: {error:?}"),
            DagError::NameWidth {
                name,
                first,
                second,
            } => write!(f, "variable {name} at widths {first} and {second}"),
            DagError::BadArraySort => write!(f, "array index not BV32 or value not BV8"),
            DagError::InconsistentCall { name } => {
                write!(f, "inconsistent signature for pure_call {name}")
            }
        }
    }
}

impl std::error::Error for DagError {}

/// One arena node. A closed-fragment node is a kernel `DagNode` over arena
/// indices (`Var(w)` named in [`TermDag::var_names`], `Const(s, w)` with
/// its bits at `s` in [`TermDag::bits`]); the sliver's four constructs are
/// their own.
#[derive(Clone, Copy)]
enum Item {
    Core(DagNode),
    /// A base array (its name's index in `arrays`).
    Array(usize),
    /// `store(array, index, value)`.
    Store(usize, usize, usize),
    /// `select(array, index)`.
    Select(usize, usize),
    /// `pure_call`: function index, first argument in `args`, arity, width.
    Call(usize, usize, usize, u32),
}

/// An arena of shared terms (issue #374): build a node once, reference it
/// by handle as often as needed, then hand the arena and the asserted
/// roots to [`crate::Solver::from_dag`] (or [`crate::Solver::check_dag`]
/// and its bounded twins). See the [module documentation](self) for the
/// guarantees: no cycles, no mutation, no foreign handles, sorts checked
/// at construction, and a node means exactly its tree expansion.
///
/// The constructors are the closed fragment's (`term.rs`) one for one —
/// no operation is added — plus the sliver's `array` / `store` / `select`
/// / `pure_call`.
#[derive(Clone)]
pub struct TermDag {
    id: usize,
    items: Vec<Item>,
    /// Per node: the bitvector width, [`BOOL`] or [`ARRAY`].
    widths: Vec<u32>,
    /// The constant table (LSB first).
    bits: Vec<bool>,
    consts: HashMap<(u128, u32), usize>,
    /// Variables in creation order: `(name, width, node)`.
    vars: Vec<(String, u32, usize)>,
    var_index: HashMap<String, usize>,
    /// Per `Var` node: its index in `vars`.
    var_of: HashMap<usize, usize>,
    arrays: Vec<String>,
    array_index: HashMap<String, usize>,
    /// Functions: `(name, argument widths, result width)`.
    funcs: Vec<(String, Vec<u32>, u32)>,
    func_index: HashMap<String, usize>,
    /// The calls' argument nodes.
    args: Vec<usize>,
    /// Hash-consing: operator spelling and operands → node.
    memo: HashMap<(&'static str, Vec<usize>), usize>,
    /// The first construction that failed.
    error: Option<DagError>,
}

impl Default for TermDag {
    fn default() -> Self {
        TermDag::new()
    }
}

impl std::fmt::Debug for TermDag {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("TermDag")
            .field("nodes", &self.items.len())
            .field("vars", &self.vars.len())
            .field("arrays", &self.arrays.len())
            .field("funcs", &self.funcs.len())
            .field("error", &self.error)
            .finish()
    }
}

/// The operands of a closed-fragment node, in constructor order.
fn operands(n: &DagNode) -> ([usize; 3], usize) {
    use DagNode as N;
    match *n {
        N::Var(_) | N::Const(_, _) => ([0; 3], 0),
        N::Extract(_, _, a)
        | N::ZeroExt(a, _)
        | N::SignExt(a, _)
        | N::Not(a)
        | N::BvNot(a)
        | N::Neg(a) => ([a, 0, 0], 1),
        N::Ite(c, t, e) => ([c, t, e], 3),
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
        | N::Srem(a, b) => ([a, b, 0], 2),
    }
}

/// A node with every operand replaced by `f(operand)` (total: the arena
/// and its copies are complete maps).
fn remap(n: &DagNode, f: impl Fn(usize) -> usize) -> DagNode {
    crate::dag::map_operands(n, |a| Some(f(a))).expect("a total map")
}

/// The certificate spelling of a closed-fragment operator, for sort
/// errors.
fn op_name(n: &DagNode) -> &'static str {
    crate::query::node_op(n).0
}

impl TermDag {
    /// An empty arena with a fresh id.
    pub fn new() -> Self {
        TermDag {
            id: NEXT_DAG.fetch_add(1, Ordering::Relaxed),
            items: Vec::new(),
            widths: Vec::new(),
            bits: Vec::new(),
            consts: HashMap::new(),
            vars: Vec::new(),
            var_index: HashMap::new(),
            var_of: HashMap::new(),
            arrays: Vec::new(),
            array_index: HashMap::new(),
            funcs: Vec::new(),
            func_index: HashMap::new(),
            args: Vec::new(),
            memo: HashMap::new(),
            error: None,
        }
    }

    /// The number of nodes (the input size of a query over this arena).
    pub fn len(&self) -> usize {
        self.items.len()
    }

    /// Whether the arena has no node.
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// The first construction that failed, if any. A failed node is never
    /// built: its handle is refused wherever it is used (every node above
    /// it fails too), and a query asserting it is refused.
    pub fn error(&self) -> Option<&DagError> {
        self.error.as_ref()
    }

    fn fail(&mut self, e: DagError) -> usize {
        if self.error.is_none() {
            self.error = Some(e);
        }
        NONE
    }

    /// The arena index of a handle, or [`NONE`] (recorded) for a handle
    /// from another arena or of a failed node.
    fn own(&mut self, dag: usize, ix: usize) -> usize {
        if dag == self.id && ix < self.items.len() {
            ix
        } else {
            self.fail(DagError::ForeignHandle)
        }
    }

    fn push(&mut self, item: Item, width: u32) -> usize {
        let i = self.items.len();
        self.items.push(item);
        self.widths.push(width);
        i
    }

    fn live(&self, i: usize) -> bool {
        i < self.items.len()
    }

    // ── The raw constructors (arena indices; NONE propagates) ──────────

    fn raw_const(&mut self, value: u128, width: u32) -> usize {
        if width == 0 || width > 128 {
            return self.fail(DagError::Sort {
                op: "const",
                error: EvalError::UnsupportedWidth(width),
            });
        }
        let value = eval::mask_to(value, width);
        if let Some(&i) = self.consts.get(&(value, width)) {
            return i;
        }
        let s = self.bits.len();
        for j in 0..width {
            self.bits.push((value >> j) & 1 == 1);
        }
        let i = self.push(Item::Core(DagNode::Const(s, width as usize)), width);
        self.consts.insert((value, width), i);
        i
    }

    fn raw_var(&mut self, name: &str, width: u32) -> usize {
        if width == 0 || width > 128 {
            return self.fail(DagError::Sort {
                op: "var",
                error: EvalError::UnsupportedWidth(width),
            });
        }
        if let Some(&i) = self.var_index.get(name) {
            let first = self.widths[i];
            if first == width {
                return i;
            }
            return self.fail(DagError::NameWidth {
                name: name.to_string(),
                first,
                second: width,
            });
        }
        let i = self.push(Item::Core(DagNode::Var(width as usize)), width);
        self.var_index.insert(name.to_string(), i);
        self.var_of.insert(i, self.vars.len());
        self.vars.push((name.to_string(), width, i));
        i
    }

    /// The sort of a closed-fragment operator over existing nodes:
    /// [`eval::bv_sort`]'s rules, one node at a time.
    fn op_width(&self, n: &DagNode) -> Result<u32, DagError> {
        use DagNode as N;
        let op = op_name(n);
        let sort = |error| DagError::Sort { op, error };
        let bv = |i: usize| -> Result<u32, DagError> {
            match self.widths[i] {
                BOOL | ARRAY => Err(sort(EvalError::UnsupportedWidth(0))),
                w => Ok(w),
            }
        };
        let boolean = |i: usize| -> Result<(), DagError> {
            if self.widths[i] == BOOL {
                Ok(())
            } else {
                Err(sort(EvalError::UnsupportedWidth(self.widths[i])))
            }
        };
        let same = |a: usize, b: usize| -> Result<u32, DagError> {
            let (x, y) = (bv(a)?, bv(b)?);
            if x == y {
                Ok(x)
            } else {
                Err(sort(EvalError::WidthMismatch { left: x, right: y }))
            }
        };
        let fits = |w: u32| -> Result<u32, DagError> {
            if w == 0 || w > 128 {
                Err(sort(EvalError::UnsupportedWidth(w)))
            } else {
                Ok(w)
            }
        };
        Ok(match *n {
            N::Var(_) | N::Const(_, _) => unreachable!("leaves have their own constructors"),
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
            | N::Rotl(a, b)
            | N::Sdiv(a, b)
            | N::Srem(a, b) => same(a, b)?,
            N::BvNot(a) | N::Neg(a) => bv(a)?,
            N::Extract(hi, lo, a) => {
                let w = bv(a)?;
                if hi < lo || hi >= w as usize {
                    return Err(sort(EvalError::BadExtract {
                        hi: hi as u32,
                        lo: lo as u32,
                        width: w,
                    }));
                }
                (hi - lo + 1) as u32
            }
            N::Concat(a, b) => fits(bv(a)?.saturating_add(bv(b)?))?,
            N::ZeroExt(a, by) | N::SignExt(a, by) => {
                let by = u32::try_from(by).unwrap_or(u32::MAX);
                fits(bv(a)?.saturating_add(by))?
            }
            N::Ite(c, t, e) => {
                boolean(c)?;
                same(t, e)?
            }
            N::Eq(a, b)
            | N::Ne(a, b)
            | N::Ult(a, b)
            | N::Ule(a, b)
            | N::Ugt(a, b)
            | N::Uge(a, b)
            | N::Slt(a, b)
            | N::Sle(a, b)
            | N::Sgt(a, b)
            | N::Sge(a, b) => {
                same(a, b)?;
                BOOL
            }
            N::Not(a) => {
                boolean(a)?;
                BOOL
            }
            N::BoolAnd(a, b) | N::BoolOr(a, b) => {
                boolean(a)?;
                boolean(b)?;
                BOOL
            }
        })
    }

    fn raw_op(&mut self, n: DagNode) -> usize {
        let (ops, k) = operands(&n);
        if ops[..k].iter().any(|&a| !self.live(a)) {
            return NONE;
        }
        let width = match self.op_width(&n) {
            Ok(w) => w,
            Err(e) => return self.fail(e),
        };
        let key = crate::query::node_op(&n);
        if let Some(&i) = self.memo.get(&key) {
            return i;
        }
        let i = self.push(Item::Core(n), width);
        self.memo.insert(key, i);
        i
    }

    fn raw_array(&mut self, name: &str) -> usize {
        if let Some(&i) = self.array_index.get(name) {
            return i;
        }
        let a = self.arrays.len();
        self.arrays.push(name.to_string());
        let i = self.push(Item::Array(a), ARRAY);
        self.array_index.insert(name.to_string(), i);
        i
    }

    fn raw_store(&mut self, array: usize, index: usize, value: usize) -> usize {
        if !(self.live(array) && self.live(index) && self.live(value)) {
            return NONE;
        }
        if self.widths[array] != ARRAY || self.widths[index] != 32 || self.widths[value] != 8 {
            return self.fail(DagError::BadArraySort);
        }
        let key = ("$store", vec![array, index, value]);
        if let Some(&i) = self.memo.get(&key) {
            return i;
        }
        let i = self.push(Item::Store(array, index, value), ARRAY);
        self.memo.insert(key, i);
        i
    }

    fn raw_select(&mut self, array: usize, index: usize) -> usize {
        if !(self.live(array) && self.live(index)) {
            return NONE;
        }
        if self.widths[array] != ARRAY || self.widths[index] != 32 {
            return self.fail(DagError::BadArraySort);
        }
        let key = ("$select", vec![array, index]);
        if let Some(&i) = self.memo.get(&key) {
            return i;
        }
        let i = self.push(Item::Select(array, index), 8);
        self.memo.insert(key, i);
        i
    }

    fn raw_call(&mut self, name: &str, args: &[usize], width: u32) -> usize {
        if args.iter().any(|&a| !self.live(a)) {
            return NONE;
        }
        let inconsistent = || DagError::InconsistentCall {
            name: name.to_string(),
        };
        if width == 0 || width > 128 {
            return self.fail(inconsistent());
        }
        let mut widths = Vec::with_capacity(args.len());
        for &a in args {
            match self.widths[a] {
                BOOL | ARRAY => return self.fail(inconsistent()),
                w => widths.push(w),
            }
        }
        let fid = match self.func_index.get(name) {
            Some(&f) => {
                let (_, ws, w) = &self.funcs[f];
                if *ws != widths || *w != width {
                    return self.fail(inconsistent());
                }
                f
            }
            None => {
                let f = self.funcs.len();
                self.funcs.push((name.to_string(), widths, width));
                self.func_index.insert(name.to_string(), f);
                f
            }
        };
        let mut key = vec![fid];
        key.extend_from_slice(args);
        let key = ("$call", key);
        if let Some(&i) = self.memo.get(&key) {
            return i;
        }
        let s = self.args.len();
        self.args.extend_from_slice(args);
        let i = self.push(Item::Call(fid, s, args.len(), width), width);
        self.memo.insert(key, i);
        i
    }

    // ── The public constructors ─────────────────────────────────────────

    fn bv_id(&self, ix: usize) -> BvId {
        BvId { dag: self.id, ix }
    }

    fn bool_id(&self, ix: usize) -> BoolId {
        BoolId { dag: self.id, ix }
    }

    fn bv_op(&mut self, n: Option<DagNode>) -> BvId {
        let ix = match n {
            Some(n) => self.raw_op(n),
            None => NONE,
        };
        self.bv_id(ix)
    }

    fn bool_op(&mut self, n: Option<DagNode>) -> BoolId {
        let ix = match n {
            Some(n) => self.raw_op(n),
            None => NONE,
        };
        self.bool_id(ix)
    }

    fn bv2(&mut self, a: BvId, b: BvId) -> Option<(usize, usize)> {
        let (x, y) = (self.own(a.dag, a.ix), self.own(b.dag, b.ix));
        (x != NONE && y != NONE).then_some((x, y))
    }

    fn bv1(&mut self, a: BvId) -> Option<usize> {
        let x = self.own(a.dag, a.ix);
        (x != NONE).then_some(x)
    }

    fn bool1(&mut self, a: BoolId) -> Option<usize> {
        let x = self.own(a.dag, a.ix);
        (x != NONE).then_some(x)
    }

    /// A `width`-bit constant (its low `width` bits; `width` in 1..=128).
    pub fn constant(&mut self, value: u128, width: u32) -> BvId {
        let ix = self.raw_const(value, width);
        self.bv_id(ix)
    }

    /// The free variable `name` at `width` bits. One name is one variable:
    /// a second call with the same name returns the same node, and with
    /// another width fails ([`DagError::NameWidth`]).
    pub fn var(&mut self, name: &str, width: u32) -> BvId {
        let ix = self.raw_var(name, width);
        self.bv_id(ix)
    }
}

/// The binary bitvector constructors: `fn $name(&mut self, a, b) -> BvId`.
macro_rules! bv_binary {
    ($($(#[$doc:meta])* $name:ident => $ctor:ident;)*) => {
        impl TermDag {
            $(
                $(#[$doc])*
                pub fn $name(&mut self, a: BvId, b: BvId) -> BvId {
                    let n = self.bv2(a, b).map(|(x, y)| DagNode::$ctor(x, y));
                    self.bv_op(n)
                }
            )*
        }
    };
}

bv_binary! {
    /// `bvadd`.
    bvadd => Add;
    /// `bvsub`.
    bvsub => Sub;
    /// `bvmul`.
    bvmul => Mul;
    /// `bvudiv` (division by zero is all-ones).
    bvudiv => Udiv;
    /// `bvurem` (remainder by zero is the dividend).
    bvurem => Urem;
    /// `bvsdiv`.
    bvsdiv => Sdiv;
    /// `bvsrem`.
    bvsrem => Srem;
    /// `bvand`.
    bvand => And;
    /// `bvor`.
    bvor => Or;
    /// `bvxor`.
    bvxor => Xor;
    /// `bvshl`.
    bvshl => Shl;
    /// `bvlshr`.
    bvlshr => Lshr;
    /// `bvashr`.
    bvashr => Ashr;
    /// Rotate right by a term amount (`bvrotr`).
    bvrotr => Rotr;
    /// Rotate left by a term amount (`bvrotl`).
    bvrotl => Rotl;
    /// `concat`: `a` becomes the high bits.
    concat => Concat;
}

/// The comparisons: `fn $name(&mut self, a, b) -> BoolId`.
macro_rules! bv_compare {
    ($($(#[$doc:meta])* $name:ident => $ctor:ident;)*) => {
        impl TermDag {
            $(
                $(#[$doc])*
                pub fn $name(&mut self, a: BvId, b: BvId) -> BoolId {
                    let n = self.bv2(a, b).map(|(x, y)| DagNode::$ctor(x, y));
                    self.bool_op(n)
                }
            )*
        }
    };
}

bv_compare! {
    /// `=`.
    eq => Eq;
    /// `distinct`.
    ne => Ne;
    /// `bvult`.
    bvult => Ult;
    /// `bvule`.
    bvule => Ule;
    /// `bvugt`.
    bvugt => Ugt;
    /// `bvuge`.
    bvuge => Uge;
    /// `bvslt`.
    bvslt => Slt;
    /// `bvsle`.
    bvsle => Sle;
    /// `bvsgt`.
    bvsgt => Sgt;
    /// `bvsge`.
    bvsge => Sge;
}

impl TermDag {
    /// `bvnot`.
    pub fn bvnot(&mut self, a: BvId) -> BvId {
        let n = self.bv1(a).map(DagNode::BvNot);
        self.bv_op(n)
    }

    /// `bvneg`.
    pub fn bvneg(&mut self, a: BvId) -> BvId {
        let n = self.bv1(a).map(DagNode::Neg);
        self.bv_op(n)
    }

    /// `extract[hi:lo]` (inclusive), `hi - lo + 1` bits.
    pub fn extract(&mut self, hi: u32, lo: u32, a: BvId) -> BvId {
        let n = self
            .bv1(a)
            .map(|x| DagNode::Extract(hi as usize, lo as usize, x));
        self.bv_op(n)
    }

    /// `zero_extend` by `by` bits.
    pub fn zero_ext(&mut self, by: u32, a: BvId) -> BvId {
        let n = self.bv1(a).map(|x| DagNode::ZeroExt(x, by as usize));
        self.bv_op(n)
    }

    /// `sign_extend` by `by` bits.
    pub fn sign_ext(&mut self, by: u32, a: BvId) -> BvId {
        let n = self.bv1(a).map(|x| DagNode::SignExt(x, by as usize));
        self.bv_op(n)
    }

    /// `ite(cond, then_, else_)`.
    pub fn ite(&mut self, cond: BoolId, then_: BvId, else_: BvId) -> BvId {
        let c = self.bool1(cond);
        let te = self.bv2(then_, else_);
        let n = match (c, te) {
            (Some(c), Some((t, e))) => Some(DagNode::Ite(c, t, e)),
            _ => None,
        };
        self.bv_op(n)
    }

    /// Boolean negation.
    pub fn not(&mut self, a: BoolId) -> BoolId {
        let n = self.bool1(a).map(DagNode::Not);
        self.bool_op(n)
    }

    /// Boolean conjunction.
    pub fn and(&mut self, a: BoolId, b: BoolId) -> BoolId {
        let (x, y) = (self.bool1(a), self.bool1(b));
        let n = x.zip(y).map(|(x, y)| DagNode::BoolAnd(x, y));
        self.bool_op(n)
    }

    /// Boolean disjunction.
    pub fn or(&mut self, a: BoolId, b: BoolId) -> BoolId {
        let (x, y) = (self.bool1(a), self.bool1(b));
        let n = x.zip(y).map(|(x, y)| DagNode::BoolOr(x, y));
        self.bool_op(n)
    }

    // ── The sliver ──────────────────────────────────────────────────────

    /// The base array `name`: `Array(BV32 → BV8)`, non-extensional. One
    /// name is one array.
    pub fn array(&mut self, name: &str) -> ArrayId {
        let ix = self.raw_array(name);
        ArrayId { dag: self.id, ix }
    }

    /// `store(array, index, value)`: `index` BV32, `value` BV8.
    pub fn store(&mut self, array: ArrayId, index: BvId, value: BvId) -> ArrayId {
        let a = self.own(array.dag, array.ix);
        let i = self.own(index.dag, index.ix);
        let v = self.own(value.dag, value.ix);
        let ix = self.raw_store(a, i, v);
        ArrayId { dag: self.id, ix }
    }

    /// `select(array, index)`: the byte at BV32 `index`.
    pub fn select(&mut self, array: ArrayId, index: BvId) -> BvId {
        let a = self.own(array.dag, array.ix);
        let i = self.own(index.dag, index.ix);
        let ix = self.raw_select(a, i);
        self.bv_id(ix)
    }

    /// An uninterpreted `pure_call` of `name` returning `width` bits;
    /// every call of one name must agree on the argument and result
    /// widths ([`DagError::InconsistentCall`]).
    pub fn pure_call(&mut self, name: &str, args: &[BvId], width: u32) -> BvId {
        let mut ixs = Vec::with_capacity(args.len());
        for a in args {
            ixs.push(self.own(a.dag, a.ix));
        }
        let ix = self.raw_call(name, &ixs, width);
        self.bv_id(ix)
    }

    // ── Trees in ────────────────────────────────────────────────────────

    /// Import a closed bitvector tree (one visit per tree node; repeated
    /// subtrees become one node).
    pub fn import_bv(&mut self, t: &BvTerm) -> BvId {
        let ix = self.tree_bv(t);
        self.bv_id(ix)
    }

    /// Import a closed boolean tree.
    pub fn import_bool(&mut self, t: &BoolTerm) -> BoolId {
        let ix = self.tree_bool(t);
        self.bool_id(ix)
    }

    /// Import an extended (sliver) bitvector tree.
    pub fn import_ext_bv(&mut self, t: &ExtBvTerm) -> BvId {
        let ix = self.tree_ext_bv(t);
        self.bv_id(ix)
    }

    /// Import an extended (sliver) boolean tree.
    pub fn import_ext_bool(&mut self, t: &ExtBoolTerm) -> BoolId {
        let ix = self.tree_ext_bool(t);
        self.bool_id(ix)
    }

    /// Import an array tree.
    pub fn import_array(&mut self, a: &ArrayTerm) -> ArrayId {
        let ix = self.tree_array(a);
        ArrayId { dag: self.id, ix }
    }

    fn tree_bv(&mut self, t: &BvTerm) -> usize {
        use BvTerm as B;
        use DagNode as N;
        let bin = |s: &mut Self, a: &BvTerm, b: &BvTerm, mk: fn(usize, usize) -> DagNode| {
            let (x, y) = (s.tree_bv(a), s.tree_bv(b));
            s.raw_op(mk(x, y))
        };
        match t {
            B::Const { value, sort } => self.raw_const(*value, sort.width),
            B::Var { name, sort } => self.raw_var(name, sort.width),
            B::Add(a, b) => bin(self, a, b, N::Add),
            B::Sub(a, b) => bin(self, a, b, N::Sub),
            B::Mul(a, b) => bin(self, a, b, N::Mul),
            B::Udiv(a, b) => bin(self, a, b, N::Udiv),
            B::Urem(a, b) => bin(self, a, b, N::Urem),
            B::And(a, b) => bin(self, a, b, N::And),
            B::Or(a, b) => bin(self, a, b, N::Or),
            B::Xor(a, b) => bin(self, a, b, N::Xor),
            B::Shl(a, b) => bin(self, a, b, N::Shl),
            B::Lshr(a, b) => bin(self, a, b, N::Lshr),
            B::Ashr(a, b) => bin(self, a, b, N::Ashr),
            B::Rotr(a, b) => bin(self, a, b, N::Rotr),
            B::Rotl(a, b) => bin(self, a, b, N::Rotl),
            B::Sdiv(a, b) => bin(self, a, b, N::Sdiv),
            B::Srem(a, b) => bin(self, a, b, N::Srem),
            B::Concat(a, b) => bin(self, a, b, N::Concat),
            B::Not(a) => {
                let x = self.tree_bv(a);
                self.raw_op(N::BvNot(x))
            }
            B::Neg(a) => {
                let x = self.tree_bv(a);
                self.raw_op(N::Neg(x))
            }
            B::Extract { hi, lo, arg } => {
                let x = self.tree_bv(arg);
                self.raw_op(N::Extract(*hi as usize, *lo as usize, x))
            }
            B::ZeroExt { by, arg } => {
                let x = self.tree_bv(arg);
                self.raw_op(N::ZeroExt(x, *by as usize))
            }
            B::SignExt { by, arg } => {
                let x = self.tree_bv(arg);
                self.raw_op(N::SignExt(x, *by as usize))
            }
            B::Ite { cond, then_, else_ } => {
                let c = self.tree_bool(cond);
                let (x, y) = (self.tree_bv(then_), self.tree_bv(else_));
                self.raw_op(N::Ite(c, x, y))
            }
        }
    }

    fn tree_bool(&mut self, t: &BoolTerm) -> usize {
        use BoolTerm as T;
        use DagNode as N;
        let cmp = |s: &mut Self, a: &BvTerm, b: &BvTerm, mk: fn(usize, usize) -> DagNode| {
            let (x, y) = (s.tree_bv(a), s.tree_bv(b));
            s.raw_op(mk(x, y))
        };
        match t {
            T::Eq(a, b) => cmp(self, a, b, N::Eq),
            T::Ne(a, b) => cmp(self, a, b, N::Ne),
            T::Ult(a, b) => cmp(self, a, b, N::Ult),
            T::Ule(a, b) => cmp(self, a, b, N::Ule),
            T::Ugt(a, b) => cmp(self, a, b, N::Ugt),
            T::Uge(a, b) => cmp(self, a, b, N::Uge),
            T::Slt(a, b) => cmp(self, a, b, N::Slt),
            T::Sle(a, b) => cmp(self, a, b, N::Sle),
            T::Sgt(a, b) => cmp(self, a, b, N::Sgt),
            T::Sge(a, b) => cmp(self, a, b, N::Sge),
            T::Not(a) => {
                let x = self.tree_bool(a);
                self.raw_op(N::Not(x))
            }
            T::And(a, b) => {
                let (x, y) = (self.tree_bool(a), self.tree_bool(b));
                self.raw_op(N::BoolAnd(x, y))
            }
            T::Or(a, b) => {
                let (x, y) = (self.tree_bool(a), self.tree_bool(b));
                self.raw_op(N::BoolOr(x, y))
            }
        }
    }

    fn tree_array(&mut self, a: &ArrayTerm) -> usize {
        match a {
            ArrayTerm::Var { name } => self.raw_array(name),
            ArrayTerm::Store {
                array,
                index,
                value,
            } => {
                let a = self.tree_array(array);
                let i = self.tree_ext_bv(index);
                let v = self.tree_ext_bv(value);
                self.raw_store(a, i, v)
            }
        }
    }

    fn tree_ext_bv(&mut self, t: &ExtBvTerm) -> usize {
        match t {
            ExtBvTerm::Core(bv) => self.tree_bv(bv),
            ExtBvTerm::Op(op) => self.tree_ext_op(op),
            ExtBvTerm::Select { array, index } => {
                let a = self.tree_array(array);
                let i = self.tree_ext_bv(index);
                self.raw_select(a, i)
            }
            ExtBvTerm::PureCall { name, args, sort } => {
                let ixs: Vec<usize> = args.iter().map(|a| self.tree_ext_bv(a)).collect();
                self.raw_call(name, &ixs, sort.width)
            }
        }
    }

    fn tree_ext_op(&mut self, op: &ExtOp) -> usize {
        use DagNode as N;
        let bin = |s: &mut Self, a: &ExtBvTerm, b: &ExtBvTerm, mk: fn(usize, usize) -> DagNode| {
            let (x, y) = (s.tree_ext_bv(a), s.tree_ext_bv(b));
            s.raw_op(mk(x, y))
        };
        match op {
            ExtOp::Add(a, b) => bin(self, a, b, N::Add),
            ExtOp::Sub(a, b) => bin(self, a, b, N::Sub),
            ExtOp::Mul(a, b) => bin(self, a, b, N::Mul),
            ExtOp::Udiv(a, b) => bin(self, a, b, N::Udiv),
            ExtOp::Urem(a, b) => bin(self, a, b, N::Urem),
            ExtOp::Sdiv(a, b) => bin(self, a, b, N::Sdiv),
            ExtOp::Srem(a, b) => bin(self, a, b, N::Srem),
            ExtOp::And(a, b) => bin(self, a, b, N::And),
            ExtOp::Or(a, b) => bin(self, a, b, N::Or),
            ExtOp::Xor(a, b) => bin(self, a, b, N::Xor),
            ExtOp::Shl(a, b) => bin(self, a, b, N::Shl),
            ExtOp::Lshr(a, b) => bin(self, a, b, N::Lshr),
            ExtOp::Ashr(a, b) => bin(self, a, b, N::Ashr),
            ExtOp::Rotr(a, b) => bin(self, a, b, N::Rotr),
            ExtOp::Rotl(a, b) => bin(self, a, b, N::Rotl),
            ExtOp::Concat(a, b) => bin(self, a, b, N::Concat),
            ExtOp::Not(a) => {
                let x = self.tree_ext_bv(a);
                self.raw_op(N::BvNot(x))
            }
            ExtOp::Neg(a) => {
                let x = self.tree_ext_bv(a);
                self.raw_op(N::Neg(x))
            }
            ExtOp::Extract { hi, lo, arg } => {
                let x = self.tree_ext_bv(arg);
                self.raw_op(N::Extract(*hi as usize, *lo as usize, x))
            }
            ExtOp::ZeroExt { by, arg } => {
                let x = self.tree_ext_bv(arg);
                self.raw_op(N::ZeroExt(x, *by as usize))
            }
            ExtOp::SignExt { by, arg } => {
                let x = self.tree_ext_bv(arg);
                self.raw_op(N::SignExt(x, *by as usize))
            }
            ExtOp::Ite { cond, then_, else_ } => {
                let c = self.tree_ext_bool(cond);
                let (x, y) = (self.tree_ext_bv(then_), self.tree_ext_bv(else_));
                self.raw_op(N::Ite(c, x, y))
            }
        }
    }

    fn tree_ext_bool(&mut self, t: &ExtBoolTerm) -> usize {
        use DagNode as N;
        use ExtBoolTerm as T;
        let cmp = |s: &mut Self, a: &ExtBvTerm, b: &ExtBvTerm, mk: fn(usize, usize) -> DagNode| {
            let (x, y) = (s.tree_ext_bv(a), s.tree_ext_bv(b));
            s.raw_op(mk(x, y))
        };
        match t {
            T::Eq(a, b) => cmp(self, a, b, N::Eq),
            T::Ne(a, b) => cmp(self, a, b, N::Ne),
            T::Ult(a, b) => cmp(self, a, b, N::Ult),
            T::Ule(a, b) => cmp(self, a, b, N::Ule),
            T::Ugt(a, b) => cmp(self, a, b, N::Ugt),
            T::Uge(a, b) => cmp(self, a, b, N::Uge),
            T::Slt(a, b) => cmp(self, a, b, N::Slt),
            T::Sle(a, b) => cmp(self, a, b, N::Sle),
            T::Sgt(a, b) => cmp(self, a, b, N::Sgt),
            T::Sge(a, b) => cmp(self, a, b, N::Sge),
            T::Not(a) => {
                let x = self.tree_ext_bool(a);
                self.raw_op(N::Not(x))
            }
            T::And(a, b) => {
                let (x, y) = (self.tree_ext_bool(a), self.tree_ext_bool(b));
                self.raw_op(N::BoolAnd(x, y))
            }
            T::Or(a, b) => {
                let (x, y) = (self.tree_ext_bool(a), self.tree_ext_bool(b));
                self.raw_op(N::BoolOr(x, y))
            }
        }
    }

    // ── Introspection ───────────────────────────────────────────────────

    /// The number of nodes of the TREE `root` expands to (saturating at
    /// `u128::MAX`), computed over the DAG without building the tree: what
    /// the same query costs as `Box` trees.
    pub fn tree_size(&self, root: BoolId) -> u128 {
        if root.dag != self.id || root.ix >= self.items.len() {
            return 0;
        }
        let mut size: Vec<u128> = Vec::with_capacity(root.ix + 1);
        for i in 0..=root.ix {
            let s = match &self.items[i] {
                Item::Core(n) => {
                    let (ops, k) = operands(n);
                    ops[..k]
                        .iter()
                        .fold(1u128, |acc, &a| acc.saturating_add(size[a]))
                }
                Item::Array(_) => 1,
                Item::Store(a, x, v) => 1u128
                    .saturating_add(size[*a])
                    .saturating_add(size[*x])
                    .saturating_add(size[*v]),
                Item::Select(a, x) => 1u128.saturating_add(size[*a]).saturating_add(size[*x]),
                Item::Call(_, s0, k, _) => self.args[*s0..*s0 + *k]
                    .iter()
                    .fold(1u128, |acc, &a| acc.saturating_add(size[a])),
            };
            size.push(s);
        }
        size[root.ix]
    }

    /// The arena index of a root handle of this arena.
    fn root_ix(&self, r: BoolId) -> Option<usize> {
        (r.dag == self.id && r.ix < self.items.len() && self.widths[r.ix] == BOOL).then_some(r.ix)
    }

    /// The operand indices of an arena node (arrays included).
    fn kids(&self, i: usize) -> Vec<usize> {
        match &self.items[i] {
            Item::Core(n) => {
                let (ops, k) = operands(n);
                ops[..k].to_vec()
            }
            Item::Array(_) => Vec::new(),
            Item::Store(a, x, v) => vec![*a, *x, *v],
            Item::Select(a, x) => vec![*a, *x],
            Item::Call(_, s, k, _) => self.args[*s..*s + *k].to_vec(),
        }
    }

    /// The sub-DAG the `roots` reach, copied in order into a fresh arena
    /// (one visit per reached node), with the roots' handles in it. `Err`
    /// for a root of another arena or of a failed node.
    pub fn sub_dag(&self, roots: &[BoolId]) -> Result<(TermDag, Vec<BoolId>), DagError> {
        let mut ixs = Vec::with_capacity(roots.len());
        for &r in roots {
            match self.root_ix(r) {
                Some(i) => ixs.push(i),
                None => return Err(self.error.clone().unwrap_or(DagError::ForeignHandle)),
            }
        }
        let (dag, new_roots) = self
            .extract_ixs(&ixs, &mut Clock::unbounded())
            .map_err(|_| DagError::ForeignHandle)?;
        let rs = new_roots.into_iter().map(|i| dag.bool_id(i)).collect();
        Ok((dag, rs))
    }

    fn extract_ixs(
        &self,
        roots: &[usize],
        clock: &mut Clock,
    ) -> Result<(TermDag, Vec<usize>), Expired> {
        let n = self.items.len();
        let mut seen = vec![false; n];
        let mut stack: Vec<usize> = roots.to_vec();
        let mut order: Vec<usize> = Vec::new();
        while let Some(i) = stack.pop() {
            if seen[i] {
                continue;
            }
            seen[i] = true;
            order.push(i);
            clock.tick()?;
            stack.extend(self.kids(i));
        }
        order.sort_unstable();
        let mut out = TermDag::new();
        let mut map: HashMap<usize, usize> = HashMap::with_capacity(order.len());
        for &i in &order {
            let m = |a: usize| map[&a];
            let j = match &self.items[i] {
                Item::Core(DagNode::Var(w)) => {
                    let name = &self.vars[self.var_of[&i]].0;
                    out.raw_var(name, *w as u32)
                }
                Item::Core(DagNode::Const(s, w)) => {
                    out.raw_const(bits_value(&self.bits, *s, *w), *w as u32)
                }
                Item::Core(nd) => {
                    let nd = remap(nd, m);
                    out.raw_op(nd)
                }
                Item::Array(a) => out.raw_array(&self.arrays[*a]),
                Item::Store(a, x, v) => out.raw_store(m(*a), m(*x), m(*v)),
                Item::Select(a, x) => out.raw_select(m(*a), m(*x)),
                Item::Call(f, s, k, w) => {
                    let args: Vec<usize> = self.args[*s..*s + *k].iter().map(|&a| m(a)).collect();
                    out.raw_call(&self.funcs[*f].0, &args, *w)
                }
            };
            debug_assert!(j != NONE, "a well-built node copies");
            map.insert(i, j);
        }
        let rs = roots.iter().map(|r| map[r]).collect();
        Ok((out, rs))
    }

    /// Whether any node is an array construct or a call (then the query
    /// goes through the sliver).
    fn has_sliver(&self) -> bool {
        self.items.iter().any(|it| !matches!(it, Item::Core(_)))
    }

    /// The tree `root` expands to (crate tests only: it is exponentially
    /// larger than the DAG for the queries this module exists for).
    #[cfg(test)]
    pub(crate) fn to_ext_bool(&self, root: BoolId) -> ExtBoolTerm {
        self.ext_bool_at(root.ix)
    }

    #[cfg(test)]
    fn ext_bv_at(&self, i: usize) -> ExtBvTerm {
        use DagNode as N;
        let e = |a: usize| self.ext_bv_at(a);
        let op = |o: ExtOp| ExtBvTerm::Op(Box::new(o));
        match &self.items[i] {
            Item::Core(N::Var(w)) => ExtBvTerm::Core(BvTerm::Var {
                name: self.vars[self.var_of[&i]].0.clone(),
                sort: Sort::new(*w as u32),
            }),
            Item::Core(N::Const(s, w)) => ExtBvTerm::Core(BvTerm::Const {
                value: bits_value(&self.bits, *s, *w),
                sort: Sort::new(*w as u32),
            }),
            Item::Core(n) => match *n {
                N::Add(a, b) => op(ExtOp::Add(e(a), e(b))),
                N::Sub(a, b) => op(ExtOp::Sub(e(a), e(b))),
                N::Mul(a, b) => op(ExtOp::Mul(e(a), e(b))),
                N::Udiv(a, b) => op(ExtOp::Udiv(e(a), e(b))),
                N::Urem(a, b) => op(ExtOp::Urem(e(a), e(b))),
                N::Sdiv(a, b) => op(ExtOp::Sdiv(e(a), e(b))),
                N::Srem(a, b) => op(ExtOp::Srem(e(a), e(b))),
                N::And(a, b) => op(ExtOp::And(e(a), e(b))),
                N::Or(a, b) => op(ExtOp::Or(e(a), e(b))),
                N::Xor(a, b) => op(ExtOp::Xor(e(a), e(b))),
                N::Shl(a, b) => op(ExtOp::Shl(e(a), e(b))),
                N::Lshr(a, b) => op(ExtOp::Lshr(e(a), e(b))),
                N::Ashr(a, b) => op(ExtOp::Ashr(e(a), e(b))),
                N::Rotr(a, b) => op(ExtOp::Rotr(e(a), e(b))),
                N::Rotl(a, b) => op(ExtOp::Rotl(e(a), e(b))),
                N::Concat(a, b) => op(ExtOp::Concat(e(a), e(b))),
                N::BvNot(a) => op(ExtOp::Not(e(a))),
                N::Neg(a) => op(ExtOp::Neg(e(a))),
                N::Extract(hi, lo, a) => op(ExtOp::Extract {
                    hi: hi as u32,
                    lo: lo as u32,
                    arg: e(a),
                }),
                N::ZeroExt(a, by) => op(ExtOp::ZeroExt {
                    by: by as u32,
                    arg: e(a),
                }),
                N::SignExt(a, by) => op(ExtOp::SignExt {
                    by: by as u32,
                    arg: e(a),
                }),
                N::Ite(c, t, f) => op(ExtOp::Ite {
                    cond: self.ext_bool_at(c),
                    then_: e(t),
                    else_: e(f),
                }),
                _ => unreachable!("a boolean node under a bitvector"),
            },
            Item::Select(a, x) => ExtBvTerm::Select {
                array: Box::new(self.array_at(*a)),
                index: Box::new(e(*x)),
            },
            Item::Call(f, s, k, w) => ExtBvTerm::PureCall {
                name: self.funcs[*f].0.clone(),
                args: self.args[*s..*s + *k].iter().map(|&a| e(a)).collect(),
                sort: Sort::new(*w),
            },
            Item::Array(_) | Item::Store(..) => unreachable!("an array under a bitvector"),
        }
    }

    #[cfg(test)]
    fn array_at(&self, i: usize) -> ArrayTerm {
        match &self.items[i] {
            Item::Array(a) => ArrayTerm::Var {
                name: self.arrays[*a].clone(),
            },
            Item::Store(a, x, v) => ArrayTerm::Store {
                array: Box::new(self.array_at(*a)),
                index: Box::new(self.ext_bv_at(*x)),
                value: Box::new(self.ext_bv_at(*v)),
            },
            _ => unreachable!("a bitvector under an array"),
        }
    }

    #[cfg(test)]
    fn ext_bool_at(&self, i: usize) -> ExtBoolTerm {
        use DagNode as N;
        let e = |a: usize| self.ext_bv_at(a);
        let b = |a: usize| Box::new(self.ext_bool_at(a));
        match &self.items[i] {
            Item::Core(n) => match *n {
                N::Eq(x, y) => ExtBoolTerm::Eq(e(x), e(y)),
                N::Ne(x, y) => ExtBoolTerm::Ne(e(x), e(y)),
                N::Ult(x, y) => ExtBoolTerm::Ult(e(x), e(y)),
                N::Ule(x, y) => ExtBoolTerm::Ule(e(x), e(y)),
                N::Ugt(x, y) => ExtBoolTerm::Ugt(e(x), e(y)),
                N::Uge(x, y) => ExtBoolTerm::Uge(e(x), e(y)),
                N::Slt(x, y) => ExtBoolTerm::Slt(e(x), e(y)),
                N::Sle(x, y) => ExtBoolTerm::Sle(e(x), e(y)),
                N::Sgt(x, y) => ExtBoolTerm::Sgt(e(x), e(y)),
                N::Sge(x, y) => ExtBoolTerm::Sge(e(x), e(y)),
                N::Not(x) => ExtBoolTerm::Not(b(x)),
                N::BoolAnd(x, y) => ExtBoolTerm::And(b(x), b(y)),
                N::BoolOr(x, y) => ExtBoolTerm::Or(b(x), b(y)),
                _ => unreachable!("a bitvector node under a boolean"),
            },
            _ => unreachable!("a sliver construct under a boolean"),
        }
    }
}

/// The value of the constant whose bits are `bits[s..s + w]`.
fn bits_value(bits: &[bool], s: usize, w: usize) -> u128 {
    let mut v = 0u128;
    for j in 0..w.min(128) {
        if bits[s + j] {
            v |= 1u128 << j;
        }
    }
    v
}

// ── The prepared query: what the solver lowers and the gate checks ──────

/// The closed-fragment query of a DAG input — the TERM the trusted gate
/// relates to the solver's DAG (`ordeal-term/v2`): a node list in the
/// kernel's spelling, its constants, roots and variables, and each node's
/// width (0 for a boolean).
#[derive(Clone, Default)]
pub(crate) struct CoreQuery {
    pub(crate) nodes: Vec<DagNode>,
    pub(crate) bits: Vec<bool>,
    pub(crate) roots: Vec<usize>,
    pub(crate) vars: Vec<(String, u32, usize)>,
    pub(crate) widths: Vec<u32>,
}

impl std::fmt::Debug for CoreQuery {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CoreQuery")
            .field("nodes", &self.nodes.len())
            .field("roots", &self.roots.len())
            .field("vars", &self.vars.len())
            .finish()
    }
}

impl CoreQuery {
    /// The node list of a closed arena, node for node: THE TRUSTED COPY of
    /// a closed DAG input (the counterpart of `crate::mirror` for trees).
    fn of_closed(dag: &TermDag, roots: Vec<usize>) -> CoreQuery {
        let nodes = dag
            .items
            .iter()
            .map(|it| match it {
                Item::Core(n) => *n,
                _ => unreachable!("a closed arena"),
            })
            .collect();
        CoreQuery {
            nodes,
            bits: dag.bits.clone(),
            roots,
            vars: dag.vars.clone(),
            widths: dag.widths.clone(),
        }
    }

    /// The term the gate hands the trusted `check_term_dag`, mapped onto
    /// the solver's DAG (`dag::term_map`, untrusted advice).
    pub(crate) fn term(
        &self,
        query: &crate::query::QueryDag,
        query_vars: &[(String, u32, usize)],
    ) -> crate::query::QueryTerm {
        let term = Dag {
            nodes: self.nodes.clone(),
            bits: self.bits.clone(),
            roots: self.roots.clone(),
            vars: self.vars.clone(),
        };
        let map = crate::dag::term_map(&term, &query.nodes, &query.bits, &query.roots, query_vars);
        crate::query::QueryTerm {
            nodes: term.nodes,
            bits: term.bits,
            roots: term.roots,
            vars: term.vars,
            map,
            shared: true,
        }
    }

    /// Which nodes the roots reach.
    fn live(&self) -> Vec<bool> {
        let mut live = vec![false; self.nodes.len()];
        for &r in &self.roots {
            live[r] = true;
        }
        for i in (0..self.nodes.len()).rev() {
            if live[i] {
                let (ops, k) = operands(&self.nodes[i]);
                for &a in &ops[..k] {
                    live[a] = true;
                }
            }
        }
        live
    }

    /// The operations the query uses (for the op-enablement gate).
    pub(crate) fn nodes(&self) -> &[DagNode] {
        &self.nodes
    }

    /// Does every root hold under `env`? The evaluator's semantics, node
    /// by node in order (lazily through `ite` / `and` / `or`, as
    /// `eval::eval_bool` is through a tree): the untrusted self-check of a
    /// model, defence in depth under the trusted gate.
    pub(crate) fn holds(&self, env: &Env) -> bool {
        let n = self.nodes.len();
        let mut bv: Vec<Option<u128>> = vec![None; n];
        let mut bo: Vec<Option<bool>> = vec![None; n];
        let mut name: HashMap<usize, &str> = HashMap::new();
        for (nm, _, node) in &self.vars {
            name.insert(*node, nm.as_str());
        }
        let live = self.live();
        for i in 0..n {
            if !live[i] {
                continue;
            }
            match self.nodes[i] {
                DagNode::Var(w) => {
                    bv[i] = name
                        .get(&i)
                        .and_then(|nm| env.get(*nm))
                        .map(|v| eval::mask_to(*v, w as u32));
                }
                DagNode::Const(s, w) => bv[i] = Some(bits_value(&self.bits, s, w)),
                nd => match node_value(&nd, &self.widths, &bv, &bo) {
                    Value::Bv(v) => bv[i] = v,
                    Value::Bool(b) => bo[i] = b,
                },
            }
        }
        self.roots.iter().all(|&r| bo[r] == Some(true))
    }
}

/// A node's value, when known.
enum Value {
    Bv(Option<u128>),
    Bool(Option<bool>),
}

/// The value of an operator node from its operands' values (`None` where
/// unknown), with the evaluator's semantics: a one-node term over the
/// operands' constants handed to `eval::eval_bv` / `eval::eval_bool`, and
/// `ite` / `and` / `or` lazy exactly as the evaluator is (a condition, a
/// left operand that decides, then the other side).
fn node_value(n: &DagNode, widths: &[u32], bv: &[Option<u128>], bo: &[Option<bool>]) -> Value {
    use DagNode as N;
    let c = |i: usize| -> Option<Box<BvTerm>> {
        bv[i].map(|value| {
            Box::new(BvTerm::Const {
                value,
                sort: Sort::new(widths[i]),
            })
        })
    };
    let env = Env::new();
    let ev = |t: Option<BvTerm>| Value::Bv(t.and_then(|t| eval::eval_bv(&t, &env).ok()));
    let cmp = |t: Option<BoolTerm>| Value::Bool(t.and_then(|t| eval::eval_bool(&t, &env).ok()));
    let two = |a: usize, b: usize| c(a).zip(c(b));
    match *n {
        N::Var(_) | N::Const(_, _) => unreachable!("leaves are valued by the caller"),
        N::Ite(cond, t, e) => Value::Bv(match bo[cond] {
            Some(true) => bv[t],
            Some(false) => bv[e],
            None => None,
        }),
        N::Not(a) => Value::Bool(bo[a].map(|x| !x)),
        N::BoolAnd(a, b) => Value::Bool(match bo[a] {
            Some(false) => Some(false),
            Some(true) => bo[b],
            None => None,
        }),
        N::BoolOr(a, b) => Value::Bool(match bo[a] {
            Some(true) => Some(true),
            Some(false) => bo[b],
            None => None,
        }),
        N::Add(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Add(x, y))),
        N::Sub(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Sub(x, y))),
        N::Mul(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Mul(x, y))),
        N::Udiv(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Udiv(x, y))),
        N::Urem(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Urem(x, y))),
        N::And(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::And(x, y))),
        N::Or(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Or(x, y))),
        N::Xor(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Xor(x, y))),
        N::Shl(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Shl(x, y))),
        N::Lshr(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Lshr(x, y))),
        N::Ashr(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Ashr(x, y))),
        N::Rotr(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Rotr(x, y))),
        N::Rotl(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Rotl(x, y))),
        N::Sdiv(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Sdiv(x, y))),
        N::Srem(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Srem(x, y))),
        N::Concat(a, b) => ev(two(a, b).map(|(x, y)| BvTerm::Concat(x, y))),
        N::BvNot(a) => ev(c(a).map(BvTerm::Not)),
        N::Neg(a) => ev(c(a).map(BvTerm::Neg)),
        N::Extract(hi, lo, a) => ev(c(a).map(|arg| BvTerm::Extract {
            hi: hi as u32,
            lo: lo as u32,
            arg,
        })),
        N::ZeroExt(a, by) => ev(c(a).map(|arg| BvTerm::ZeroExt { by: by as u32, arg })),
        N::SignExt(a, by) => ev(c(a).map(|arg| BvTerm::SignExt { by: by as u32, arg })),
        N::Eq(a, b) => cmp(two(a, b).map(|(x, y)| BoolTerm::Eq(x, y))),
        N::Ne(a, b) => cmp(two(a, b).map(|(x, y)| BoolTerm::Ne(x, y))),
        N::Ult(a, b) => cmp(two(a, b).map(|(x, y)| BoolTerm::Ult(x, y))),
        N::Ule(a, b) => cmp(two(a, b).map(|(x, y)| BoolTerm::Ule(x, y))),
        N::Ugt(a, b) => cmp(two(a, b).map(|(x, y)| BoolTerm::Ugt(x, y))),
        N::Uge(a, b) => cmp(two(a, b).map(|(x, y)| BoolTerm::Uge(x, y))),
        N::Slt(a, b) => cmp(two(a, b).map(|(x, y)| BoolTerm::Slt(x, y))),
        N::Sle(a, b) => cmp(two(a, b).map(|(x, y)| BoolTerm::Sle(x, y))),
        N::Sgt(a, b) => cmp(two(a, b).map(|(x, y)| BoolTerm::Sgt(x, y))),
        N::Sge(a, b) => cmp(two(a, b).map(|(x, y)| BoolTerm::Sge(x, y))),
    }
}

/// Canonicalize the query node by node into the hash-consing builder
/// (`canon.rs`'s rewrites, memoized by node): an operator whose operands
/// are all constant (an `ite` through a constant condition, an `and` /
/// `or` decided by its left operand) folds to its value; the operands of
/// a commutative operator (`bvadd`, `bvmul`, `bvand`, `bvor`, `bvxor`,
/// `=`, `distinct`) are ordered by their node in the builder — a total,
/// deterministic order in which equal subterms are equal, which is all
/// the tree canonicalizer's printed-form order is for — and the four
/// "greater" comparisons are mirrored. UNTRUSTED: the trusted
/// `check_term_dag` accepts exactly these rewrites and rejects anything
/// else. One clock tick per node. `Ok(None)`: a width the builder refuses.
pub(crate) fn build_dag(
    core: &CoreQuery,
    hash_cons: bool,
    clock: &mut Clock,
) -> Result<Option<Dag>, Expired> {
    use DagNode as N;
    let n = core.nodes.len();
    let mut b = DagBuilder::new(hash_cons);
    let mut img = vec![NONE; n];
    let mut cv: Vec<Option<u128>> = vec![None; n];
    let mut bk: Vec<Option<bool>> = vec![None; n];
    let mut name: HashMap<usize, &str> = HashMap::new();
    for (nm, _, node) in &core.vars {
        name.insert(*node, nm.as_str());
    }
    let live = core.live();
    let ordered = |x: usize, y: usize| if x <= y { (x, y) } else { (y, x) };
    for i in 0..n {
        if !live[i] {
            continue;
        }
        clock.tick()?;
        let nd = core.nodes[i];
        let w = core.widths[i];
        let konst = |b: &mut DagBuilder, value: u128| {
            b.bv(&BvTerm::Const {
                value,
                sort: Sort::new(w),
            })
        };
        let image = match nd {
            N::Var(_) => {
                let Some(nm) = name.get(&i) else {
                    return Ok(None);
                };
                b.bv(&BvTerm::Var {
                    name: (*nm).to_string(),
                    sort: Sort::new(w),
                })
            }
            N::Const(s, wd) => {
                let v = bits_value(&core.bits, s, wd);
                cv[i] = Some(v);
                konst(&mut b, v)
            }
            _ => match node_value(&nd, &core.widths, &cv, &bk) {
                Value::Bv(Some(v)) => {
                    cv[i] = Some(v);
                    konst(&mut b, v)
                }
                value => {
                    if let Value::Bool(k) = value {
                        bk[i] = k;
                    }
                    let m = remap(&nd, |a| img[a]);
                    let m = match m {
                        N::Add(x, y) => {
                            let (x, y) = ordered(x, y);
                            N::Add(x, y)
                        }
                        N::Mul(x, y) => {
                            let (x, y) = ordered(x, y);
                            N::Mul(x, y)
                        }
                        N::And(x, y) => {
                            let (x, y) = ordered(x, y);
                            N::And(x, y)
                        }
                        N::Or(x, y) => {
                            let (x, y) = ordered(x, y);
                            N::Or(x, y)
                        }
                        N::Xor(x, y) => {
                            let (x, y) = ordered(x, y);
                            N::Xor(x, y)
                        }
                        N::Eq(x, y) => {
                            let (x, y) = ordered(x, y);
                            N::Eq(x, y)
                        }
                        N::Ne(x, y) => {
                            let (x, y) = ordered(x, y);
                            N::Ne(x, y)
                        }
                        N::Ugt(x, y) => N::Ult(y, x),
                        N::Uge(x, y) => N::Ule(y, x),
                        N::Sgt(x, y) => N::Slt(y, x),
                        N::Sge(x, y) => N::Sle(y, x),
                        other => other,
                    };
                    match b.intern_node(m) {
                        Some(j) => Ok(j),
                        None => return Ok(None),
                    }
                }
            },
        };
        match image {
            Ok(j) => img[i] = j,
            Err(_) => return Ok(None),
        }
    }
    for &r in &core.roots {
        b.assert_node(img[r]);
    }
    Ok(Some(b.finish()))
}

// ── Preparation: the trusted copy, and the sliver's elimination ─────────

/// A DAG query ready for the pipeline: the closed query the solver lowers
/// and the gate's term is, and — for a DAG with arrays or calls — the
/// `ext` block relating the extended query, as asked, to it.
#[derive(Clone, Debug)]
pub(crate) struct Prepared {
    pub(crate) core: CoreQuery,
    pub(crate) sliver: Option<SliverBlock>,
}

/// Why preparing a DAG query stopped: a refused query, or the deadline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum DagHalt {
    Refused(DagError),
    Expired,
}

impl From<Expired> for DagHalt {
    fn from(_: Expired) -> Self {
        DagHalt::Expired
    }
}

/// A DAG input as a [`crate::Solver`] holds it: the extracted arena (only
/// what the roots reach), the roots, and its preparation.
#[derive(Clone, Debug)]
pub(crate) struct SharedInput {
    pub(crate) dag: TermDag,
    pub(crate) roots: Vec<usize>,
    pub(crate) prepared: Prepared,
    /// Set by a later [`crate::Solver::assert`] of an ill-sorted tree:
    /// the query is refused (`Unknown`) and `validate` reports this.
    pub(crate) refused: Option<EvalError>,
}

impl SharedInput {
    /// Extract what `roots` reach from `dag` and prepare it, on `clock`
    /// (one tick per node extracted, copied and lowered, per store level a
    /// `select` lists and per congruence pair).
    pub(crate) fn new(
        dag: &TermDag,
        roots: &[BoolId],
        clock: &mut Clock,
    ) -> Result<SharedInput, DagHalt> {
        let mut ixs = Vec::with_capacity(roots.len());
        for &r in roots {
            match dag.root_ix(r) {
                Some(i) => ixs.push(i),
                None => {
                    return Err(DagHalt::Refused(
                        dag.error.clone().unwrap_or(DagError::ForeignHandle),
                    ));
                }
            }
        }
        let (dag, roots) = dag.extract_ixs(&ixs, clock)?;
        let prepared = prepare(&dag, &roots, clock)?;
        Ok(SharedInput {
            dag,
            roots,
            prepared,
            refused: None,
        })
    }

    /// Assert one more (closed) tree: imported into the arena, then the
    /// whole query prepared again.
    pub(crate) fn assert_tree(&mut self, t: &BoolTerm) -> Result<(), DagError> {
        let r = self.dag.tree_bool(t);
        if r == NONE {
            return Err(self.dag.error.clone().unwrap_or(DagError::ForeignHandle));
        }
        self.roots.push(r);
        match prepare(&self.dag, &self.roots, &mut Clock::unbounded()) {
            Ok(p) => {
                self.prepared = p;
                Ok(())
            }
            Err(DagHalt::Refused(e)) => Err(e),
            Err(DagHalt::Expired) => unreachable!("an unbounded clock never expires"),
        }
    }
}

/// Prepare an extracted arena: the trusted copy of a closed DAG, or the
/// extended copy plus the elimination for a DAG with arrays or calls.
fn prepare(dag: &TermDag, roots: &[usize], clock: &mut Clock) -> Result<Prepared, DagHalt> {
    clock.charge(dag.items.len() as u64)?;
    if !dag.has_sliver() {
        return Ok(Prepared {
            core: CoreQuery::of_closed(dag, roots.to_vec()),
            sliver: None,
        });
    }
    prepare_sliver(dag, roots, clock)
}

/// The extended query of an arena with arrays or calls, node for node in
/// the kernel's `ordeal-ext/v1` spelling — THE TRUSTED COPY of a sliver
/// DAG input (the counterpart of `crate::mirror` + `flatten_tree` for
/// trees): one extended node per bitvector or boolean node, in order
/// (array nodes have none: a store chain is a `select`'s side table), a
/// `select`'s chain listed outermost store first, a call's arguments in
/// order, variables as their nodes, constants with their bits, arrays and
/// functions numbered by first appearance. Returns the query, the
/// extended node of every arena node ([`NONE`] for an array) and the ids.
fn ext_copy(dag: &TermDag, roots: &[usize], clock: &mut Clock) -> Result<ExtCopy, Expired> {
    let n = dag.items.len();
    let mut ext = ExtQuery::default();
    let mut eid = vec![NONE; n];
    let mut aid = vec![NONE; dag.arrays.len()];
    let mut fid = vec![NONE; dag.funcs.len()];
    for i in 0..n {
        let node = match &dag.items[i] {
            Item::Core(DagNode::Var(w)) => {
                let e = ext.nodes.len();
                ext.vars
                    .push((dag.vars[dag.var_of[&i]].0.clone(), *w as u32, e));
                ExtNode::Core(DagNode::Var(*w))
            }
            Item::Core(DagNode::Const(s, w)) => {
                let s2 = ext.bits.len();
                ext.bits.extend_from_slice(&dag.bits[*s..*s + *w]);
                ExtNode::Core(DagNode::Const(s2, *w))
            }
            Item::Core(nd) => ExtNode::Core(remap(nd, |a| eid[a])),
            Item::Array(_) | Item::Store(..) => continue,
            Item::Select(a, j) => {
                let s = ext.side.len();
                let mut cur = *a;
                let mut levels = 0usize;
                while let Item::Store(below, x, v) = dag.items[cur] {
                    clock.tick()?;
                    ext.side.push(eid[x]);
                    ext.side.push(eid[v]);
                    levels += 1;
                    cur = below;
                }
                let Item::Array(name) = dag.items[cur] else {
                    unreachable!("a store chain ends at its base array")
                };
                if aid[name] == NONE {
                    aid[name] = ext.arrays.len();
                    ext.arrays.push(dag.arrays[name].clone());
                }
                ExtNode::Select(aid[name], eid[*j], s, levels)
            }
            Item::Call(f, s0, k, w) => {
                if fid[*f] == NONE {
                    fid[*f] = ext.funcs.len();
                    ext.funcs.push((dag.funcs[*f].0.clone(), *w));
                }
                let s = ext.side.len();
                for &a in &dag.args[*s0..*s0 + *k] {
                    ext.side.push(eid[a]);
                }
                ExtNode::Call(fid[*f], *w as usize, s, *k)
            }
        };
        eid[i] = ext.nodes.len();
        ext.nodes.push(node);
    }
    ext.roots = roots.iter().map(|&r| eid[r]).collect();
    Ok(ExtCopy { ext, eid, aid, fid })
}

/// What [`ext_copy`] returns: the extended query, and the extended node
/// of every arena node, the extended id of every arena array and of every
/// arena function ([`NONE`] where there is none).
struct ExtCopy {
    ext: ExtQuery,
    eid: Vec<usize>,
    aid: Vec<usize>,
    fid: Vec<usize>,
}

/// One read of a base array, for congruence: `(read var, ext array id,
/// index)` in core nodes.
struct Read {
    var: usize,
    array: usize,
    index: usize,
}

/// One distinct call site, for congruence.
struct Site {
    var: usize,
    func: usize,
    args: Vec<usize>,
}

/// The extended copy, then the elimination of a sliver DAG into a
/// hash-consed core arena (UNTRUSTED, verified by the trusted
/// `check_sliver_lowering`): every node lowered once, a `select` resolved
/// read-over-write with the image of `select(store, index)` memoized on
/// the two nodes (a shared store chain under one index is lowered once),
/// a base read memoized on `(array, index node)`, a call on `(function,
/// argument nodes)`; then the congruence roots, in table order.
fn prepare_sliver(dag: &TermDag, roots: &[usize], clock: &mut Clock) -> Result<Prepared, DagHalt> {
    let ExtCopy { ext, eid, aid, fid } = ext_copy(dag, roots, clock)?;
    let n = dag.items.len();
    let mut core = TermDag::new();
    // Fresh names never take a query variable's (#247).
    let mut taken: BTreeSet<String> = dag.vars.iter().map(|(nm, _, _)| nm.clone()).collect();
    let mut fresh = |base: String| -> String {
        let mut name = base;
        while taken.contains(&name) {
            name.push('\'');
        }
        taken.insert(name.clone());
        name
    };
    let mut next_id = 0usize;
    let mut img = vec![NONE; n];
    let mut chain_memo: HashMap<(usize, usize), usize> = HashMap::new();
    let mut read_memo: HashMap<(usize, usize), usize> = HashMap::new();
    let mut call_memo: HashMap<(usize, Vec<usize>), usize> = HashMap::new();
    let mut reads: Vec<Read> = Vec::new();
    let mut sites: Vec<Site> = Vec::new();
    let mut cargs: Vec<usize> = Vec::new();
    let mut calls: Vec<usize> = Vec::new();
    let core_const = |core: &TermDag, i: usize| -> Option<u128> {
        match core.items[i] {
            Item::Core(DagNode::Const(s, w)) => Some(bits_value(&core.bits, s, w)),
            _ => None,
        }
    };
    for i in 0..n {
        clock.tick()?;
        let image = match &dag.items[i] {
            Item::Core(DagNode::Var(w)) => core.raw_var(&dag.vars[dag.var_of[&i]].0, *w as u32),
            Item::Core(DagNode::Const(s, w)) => {
                core.raw_const(bits_value(&dag.bits, *s, *w), *w as u32)
            }
            Item::Core(nd) => core.raw_op(remap(nd, |a| img[a])),
            Item::Array(_) | Item::Store(..) => continue,
            Item::Select(a, j) => {
                let j = img[*j];
                // Down the chain to a memoized level, a hit or the base.
                let mut pending: Vec<(usize, Option<(usize, usize)>)> = Vec::new();
                let mut cur = *a;
                let bottom = loop {
                    if let Some(&r) = chain_memo.get(&(cur, j)) {
                        break r;
                    }
                    clock.tick()?;
                    match dag.items[cur] {
                        Item::Store(below, x, v) => {
                            let (x, v) = (img[x], img[v]);
                            match (core_const(&core, x), core_const(&core, j)) {
                                (Some(p), Some(q)) if p == q => {
                                    chain_memo.insert((cur, j), v);
                                    break v;
                                }
                                (Some(_), Some(_)) => pending.push((cur, None)),
                                _ => pending.push((cur, Some((x, v)))),
                            }
                            cur = below;
                        }
                        Item::Array(name) => {
                            let a_ext = aid[name];
                            let r = match read_memo.get(&(a_ext, j)) {
                                Some(&r) => r,
                                None => {
                                    let array = &dag.arrays[name];
                                    let nm = match core_const(&core, j) {
                                        Some(c) => fresh(format!("$sel:{array}:{c}")),
                                        None => {
                                            let nm = fresh(format!("$sel:{array}:#{next_id}"));
                                            next_id += 1;
                                            nm
                                        }
                                    };
                                    let r = core.raw_var(&nm, 8);
                                    read_memo.insert((a_ext, j), r);
                                    reads.push(Read {
                                        var: r,
                                        array: a_ext,
                                        index: j,
                                    });
                                    r
                                }
                            };
                            chain_memo.insert((cur, j), r);
                            break r;
                        }
                        _ => unreachable!("a select reads an array"),
                    }
                };
                let mut r = bottom;
                for (store, level) in pending.into_iter().rev() {
                    if let Some((x, v)) = level {
                        let c = core.raw_op(DagNode::Eq(x, j));
                        r = core.raw_op(DagNode::Ite(c, v, r));
                    }
                    chain_memo.insert((store, j), r);
                }
                r
            }
            Item::Call(f, s0, k, w) => {
                let args: Vec<usize> = dag.args[*s0..*s0 + *k].iter().map(|&a| img[a]).collect();
                let f_ext = fid[*f];
                match call_memo.get(&(f_ext, args.clone())) {
                    Some(&r) => r,
                    None => {
                        let nm = fresh(format!("$uf:{}:{next_id}", dag.funcs[*f].0));
                        next_id += 1;
                        let r = core.raw_var(&nm, *w);
                        call_memo.insert((f_ext, args.clone()), r);
                        calls.extend([r, f_ext, cargs.len(), args.len()]);
                        cargs.extend_from_slice(&args);
                        sites.push(Site {
                            var: r,
                            func: f_ext,
                            args,
                        });
                        r
                    }
                }
            }
        };
        if image == NONE {
            return Err(DagHalt::Refused(
                core.error.clone().unwrap_or(DagError::ForeignHandle),
            ));
        }
        img[i] = image;
    }
    // The roots: the extended roots' images, then array congruence, then
    // call congruence — each pair `p < q` in table order, as the trusted
    // check enumerates them.
    let mut core_roots: Vec<usize> = roots.iter().map(|&r| img[r]).collect();
    for p in 0..reads.len() {
        for q in (p + 1)..reads.len() {
            clock.tick()?;
            let (a, b) = (&reads[p], &reads[q]);
            if a.array != b.array {
                continue;
            }
            if core_const(&core, a.index).is_some() && core_const(&core, b.index).is_some() {
                continue; // two distinct constants never alias
            }
            let ante = core.raw_op(DagNode::Eq(a.index, b.index));
            let not = core.raw_op(DagNode::Not(ante));
            let concl = core.raw_op(DagNode::Eq(a.var, b.var));
            core_roots.push(core.raw_op(DagNode::BoolOr(not, concl)));
        }
    }
    for p in 0..sites.len() {
        for q in (p + 1)..sites.len() {
            clock.tick()?;
            let (a, b) = (&sites[p], &sites[q]);
            if a.func != b.func || a.args.len() != b.args.len() {
                continue;
            }
            let mut ante: Option<usize> = None;
            for (&x, &y) in a.args.iter().zip(&b.args) {
                let eq = core.raw_op(DagNode::Eq(x, y));
                ante = Some(match ante {
                    None => eq,
                    Some(pre) => core.raw_op(DagNode::BoolAnd(pre, eq)),
                });
            }
            let concl = core.raw_op(DagNode::Eq(a.var, b.var));
            core_roots.push(match ante {
                Some(pre) => {
                    let not = core.raw_op(DagNode::Not(pre));
                    core.raw_op(DagNode::BoolOr(not, concl))
                }
                None => concl,
            });
        }
    }
    if core_roots.contains(&NONE) {
        return Err(DagHalt::Refused(
            core.error.clone().unwrap_or(DagError::ForeignHandle),
        ));
    }
    let map: Vec<usize> = (0..n).filter(|&i| eid[i] != NONE).map(|i| img[i]).collect();
    debug_assert_eq!(map.len(), ext.nodes.len());
    let mut read_table = Vec::with_capacity(3 * reads.len());
    for r in &reads {
        read_table.extend([r.var, r.array, r.index]);
    }
    let block = SliverBlock {
        ext,
        map,
        reads: read_table,
        calls,
        cargs,
    };
    debug_assert!(block.map.iter().all(|&m| m != NO_IMAGE));
    Ok(Prepared {
        core: CoreQuery::of_closed(&core, core_roots),
        sliver: Some(block),
    })
}

/// The sizes of a prepared DAG query, pass by pass (for the #374 tests and
/// measurements).
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Sizes {
    /// Extended nodes (0 for a closed query).
    pub(crate) ext_nodes: usize,
    /// Side-table entries: two per store level under each `select`, one
    /// per call argument.
    pub(crate) side: usize,
    /// Nodes of the closed query (the gate's term).
    pub(crate) term_nodes: usize,
    /// Roots of the closed query (asserted roots plus congruence).
    pub(crate) roots: usize,
}

#[cfg(test)]
impl Prepared {
    pub(crate) fn sizes(&self) -> Sizes {
        Sizes {
            ext_nodes: self.sliver.as_ref().map_or(0, |b| b.ext.nodes.len()),
            side: self.sliver.as_ref().map_or(0, |b| b.ext.side.len()),
            term_nodes: self.core.nodes.len(),
            roots: self.core.roots.len(),
        }
    }
}

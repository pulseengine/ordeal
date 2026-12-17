//! Semantics-preserving canonicalization above the AIG (issue #35 / TR-009).
//!
//! Untrusted preprocessing that runs once per query, before bit-blasting. It
//! (1) constant-folds all-constant subterms to literals and (2) canonicalizes
//! commutative operands (`add`/`mul`/`and`/`or`/`xor`, `eq`/`ne`) and mirrors
//! the "greater" comparisons to their "less" form, so structurally-different but
//! semantically-equal terms — e.g. `mul(a, b)` and `mul(b, a)` — reduce to the
//! SAME term and thus the same AIG node (via structural hashing). That collapses
//! `Ne(Mul(a,b), Mul(b,a))` to `Ne(t, t)`, which the AIG folds to `false`
//! instead of handing the SAT core two multiplier circuits to prove equal the
//! hard way (synth's A5 cliff: did not finish in 590 s → instant).
//!
//! **Soundness is unaffected — these rewrites are on the UNTRUSTED side.** Every
//! `Unsat` is still validated by the `ordeal-lrat` checker, and every `Sat`
//! model is re-evaluated against the ORIGINAL assertions, so a wrong rewrite can
//! only make the solver slower or `Unknown`, never unsound. Each rule is
//! semantics-preserving under `eval` (the reference); the `canon.rs` tests
//! assert `eval(canonicalize(t)) == eval(t)` over random assignments.

use crate::deadline::{Clock, Expired};
use crate::eval::{self, Env};
use crate::term::{BoolTerm, BvTerm};
use std::cmp::Ordering;

// ── Cost accounting under a deadline (issue #387, TR-102) ────────────────
//
// The pass is bottom-up and every call returns the canonical term with its
// SIZE (term nodes, boolean nodes included), so the work a step is about to
// do is known before it starts and is charged to the clock first:
//
// - one unit per node built (the clone / box of the node itself);
// - the operand order of a commutative node formats both operands, which
//   costs their sizes;
// - a constant fold evaluates the node, which costs at most its size (see
//   `fold_bv`: the evaluator is only run where the node can fold, and there
//   every operand is already a literal, or for `Ite` the evaluator walks
//   only the node's own sorts, a condition over literals and one literal
//   branch).
//
// The charge never changes the output: the unclocked entry points run on
// `Clock::unbounded()`, which never expires, and the clocked ones either
// return the same term or `Err(Expired)`.

/// The canonical form of a subterm and its size in nodes.
type Sized<T> = (T, u64);

fn bx(t: BvTerm) -> Box<BvTerm> {
    Box::new(t)
}

/// Any deterministic total order works; the canonical `Debug` form is total,
/// stable across runs, and handles every variant (including `Ite`'s `BoolTerm`)
/// uniformly. Correctness needs only determinism: equal terms compare equal,
/// so the choice of order never affects the verdict, only whether two equal
/// subterms share a node. Formatting costs the operands' sizes (`sa`, `sb`),
/// charged before it starts (#387): on a deep chain this is the quadratic
/// part of the pass. The order itself is pinned by the #283 CNF-size gate.
fn cmp_bv(
    a: &BvTerm,
    sa: u64,
    b: &BvTerm,
    sb: u64,
    clock: &mut Clock,
) -> Result<Ordering, Expired> {
    clock.charge(sa.saturating_add(sb))?;
    Ok(format!("{a:?}").cmp(&format!("{b:?}")))
}

/// Whether evaluating `node` (whose operands are canonical) can succeed —
/// `false` only where `eval_bv(node)` is certainly an error, so skipping the
/// evaluator there changes no fold (#387).
///
/// The invariant it rests on, by induction over the bottom-up pass: a
/// canonical term that is not a `Const` evaluates to an error under the
/// empty environment. (`fold_bv` keeps a non-literal node only when its
/// evaluation fails — `eval_bv` sort-checks the node first, so an `Ok`
/// evaluation implies an `Ok` sort — or when this function says it must
/// fail.) Then:
///
/// - every operator but `Ite` is strict in its bitvector operands: its
///   `eval_bv` arm evaluates each one with `?` (`Concat` and `SignExt` also
///   sort-check an operand first, which fails no less often). One
///   non-literal operand makes the whole evaluation fail;
/// - `Ite` evaluates its condition, then one branch. A condition that
///   cannot evaluate (`cond_value` is `None`) or a chosen branch that is
///   not a literal makes it fail.
///
/// Where this returns `true` the evaluator runs as before and decides.
/// The evaluator is then cheap: on literal operands every `bv_sort` it does
/// is one step, and for `Ite` it walks the node's branch sorts once plus a
/// condition over literal operands, so its cost is within the node's size.
fn may_fold(node: &BvTerm) -> bool {
    use BvTerm::*;
    let lit = |t: &BvTerm| matches!(t, Const { .. });
    match node {
        Const { .. } => true,
        Var { .. } => false,
        Add(a, b)
        | Sub(a, b)
        | Mul(a, b)
        | Udiv(a, b)
        | Urem(a, b)
        | And(a, b)
        | Or(a, b)
        | Xor(a, b)
        | Shl(a, b)
        | Lshr(a, b)
        | Ashr(a, b)
        | Rotr(a, b)
        | Rotl(a, b)
        | Sdiv(a, b)
        | Srem(a, b)
        | Concat(a, b) => lit(a) && lit(b),
        Not(a) | Neg(a) => lit(a),
        Extract { arg, .. } | ZeroExt { arg, .. } | SignExt { arg, .. } => lit(arg),
        Ite { cond, then_, else_ } => match cond_value(cond) {
            Some(true) => lit(then_),
            Some(false) => lit(else_),
            None => false,
        },
    }
}

/// `eval_bool(t)` under the empty environment where it can succeed, `None`
/// where it certainly fails — without evaluating a non-literal operand
/// (which would fail, and on a deep operand costs more than its size). It
/// follows `eval_bool` exactly: `Not` negates, `And` / `Or` short-circuit
/// on their left operand as `&&` / `||` do, and a comparison evaluates both
/// operands, so it fails unless both are literals (canonical operands, by
/// the invariant in `may_fold`), and over literals it is `eval_bool`
/// itself, one step.
fn cond_value(t: &BoolTerm) -> Option<bool> {
    use BoolTerm::*;
    let lit = |t: &BvTerm| matches!(t, BvTerm::Const { .. });
    match t {
        Not(x) => cond_value(x).map(|v| !v),
        And(a, b) => {
            if cond_value(a)? {
                cond_value(b)
            } else {
                Some(false)
            }
        }
        Or(a, b) => {
            if cond_value(a)? {
                Some(true)
            } else {
                cond_value(b)
            }
        }
        Eq(a, b)
        | Ne(a, b)
        | Ult(a, b)
        | Ule(a, b)
        | Ugt(a, b)
        | Uge(a, b)
        | Slt(a, b)
        | Sle(a, b)
        | Sgt(a, b)
        | Sge(a, b) => {
            if lit(a) && lit(b) {
                eval::eval_bool(t, &Env::new()).ok()
            } else {
                None
            }
        }
    }
}

/// Fold an all-constant term to a literal. `eval_bv` returns the width-masked
/// value and errors on any free variable, so only fully-constant nodes fold.
/// The evaluator runs only where [`may_fold`] allows (the same folds, in
/// linear rather than cubic time on a deep chain: #387), and costs the
/// node's size `size`, charged first.
fn fold_bv(node: BvTerm, size: u64, clock: &mut Clock) -> Result<Sized<BvTerm>, Expired> {
    if matches!(node, BvTerm::Const { .. }) || !may_fold(&node) {
        return Ok((node, size));
    }
    clock.charge(size)?;
    Ok(
        match (eval::eval_bv(&node, &Env::new()), eval::bv_sort(&node)) {
            (Ok(value), Ok(sort)) => (BvTerm::Const { value, sort }, 1),
            _ => (node, size),
        },
    )
}

/// Build a commutative binary node with operands in canonical order.
fn comm(
    f: fn(Box<BvTerm>, Box<BvTerm>) -> BvTerm,
    (a, sa): Sized<BvTerm>,
    (b, sb): Sized<BvTerm>,
    clock: &mut Clock,
) -> Result<Sized<BvTerm>, Expired> {
    let size = 1 + sa + sb;
    Ok(if cmp_bv(&a, sa, &b, sb, clock)? == Ordering::Greater {
        (f(bx(b), bx(a)), size)
    } else {
        (f(bx(a), bx(b)), size)
    })
}

/// Build a non-commutative binary node, operand order kept.
fn bin(
    f: fn(Box<BvTerm>, Box<BvTerm>) -> BvTerm,
    (a, sa): Sized<BvTerm>,
    (b, sb): Sized<BvTerm>,
) -> Sized<BvTerm> {
    (f(bx(a), bx(b)), 1 + sa + sb)
}

/// Canonicalize a bitvector term (bottom-up): canonicalize children, order
/// commutative operands, then constant-fold.
pub fn canonicalize_bv(t: &BvTerm) -> BvTerm {
    match canonicalize_bv_until(t, &mut Clock::unbounded()) {
        Ok(t) => t,
        Err(Expired) => unreachable!("an unbounded clock never expires"),
    }
}

/// [`canonicalize_bv`] on the clock of a bounded call (#387): the same
/// term, or `Err(Expired)` once the deadline passes part-way.
pub(crate) fn canonicalize_bv_until(t: &BvTerm, clock: &mut Clock) -> Result<BvTerm, Expired> {
    canon_bv(t, clock).map(|(t, _)| t)
}

fn canon_bv(t: &BvTerm, clock: &mut Clock) -> Result<Sized<BvTerm>, Expired> {
    use BvTerm::*;
    clock.tick()?;
    let (node, size) = match t {
        Const { .. } | Var { .. } => (t.clone(), 1),
        // Commutative: order operands so a⊕b and b⊕a share a node.
        Add(a, b) => comm(Add, canon_bv(a, clock)?, canon_bv(b, clock)?, clock)?,
        Mul(a, b) => comm(Mul, canon_bv(a, clock)?, canon_bv(b, clock)?, clock)?,
        And(a, b) => comm(And, canon_bv(a, clock)?, canon_bv(b, clock)?, clock)?,
        Or(a, b) => comm(Or, canon_bv(a, clock)?, canon_bv(b, clock)?, clock)?,
        Xor(a, b) => comm(Xor, canon_bv(a, clock)?, canon_bv(b, clock)?, clock)?,
        // Non-commutative: canonicalize children, preserve operand order.
        Sub(a, b) => bin(Sub, canon_bv(a, clock)?, canon_bv(b, clock)?),
        Udiv(a, b) => bin(Udiv, canon_bv(a, clock)?, canon_bv(b, clock)?),
        Urem(a, b) => bin(Urem, canon_bv(a, clock)?, canon_bv(b, clock)?),
        Shl(a, b) => bin(Shl, canon_bv(a, clock)?, canon_bv(b, clock)?),
        Lshr(a, b) => bin(Lshr, canon_bv(a, clock)?, canon_bv(b, clock)?),
        Ashr(a, b) => bin(Ashr, canon_bv(a, clock)?, canon_bv(b, clock)?),
        Rotr(a, b) => bin(Rotr, canon_bv(a, clock)?, canon_bv(b, clock)?),
        // The formerly derived ops (#192 phase 5): unary / non-commutative,
        // so only the operands are canonicalized (and the node folds below
        // when they are constant, through the evaluator's own definitions).
        Not(a) => {
            let (a, sa) = canon_bv(a, clock)?;
            (Not(bx(a)), 1 + sa)
        }
        Neg(a) => {
            let (a, sa) = canon_bv(a, clock)?;
            (Neg(bx(a)), 1 + sa)
        }
        Rotl(a, b) => bin(Rotl, canon_bv(a, clock)?, canon_bv(b, clock)?),
        Sdiv(a, b) => bin(Sdiv, canon_bv(a, clock)?, canon_bv(b, clock)?),
        Srem(a, b) => bin(Srem, canon_bv(a, clock)?, canon_bv(b, clock)?),
        Extract { hi, lo, arg } => {
            let (arg, sa) = canon_bv(arg, clock)?;
            (
                Extract {
                    hi: *hi,
                    lo: *lo,
                    arg: bx(arg),
                },
                1 + sa,
            )
        }
        Concat(a, b) => bin(Concat, canon_bv(a, clock)?, canon_bv(b, clock)?),
        ZeroExt { by, arg } => {
            let (arg, sa) = canon_bv(arg, clock)?;
            (
                ZeroExt {
                    by: *by,
                    arg: bx(arg),
                },
                1 + sa,
            )
        }
        SignExt { by, arg } => {
            let (arg, sa) = canon_bv(arg, clock)?;
            (
                SignExt {
                    by: *by,
                    arg: bx(arg),
                },
                1 + sa,
            )
        }
        Ite { cond, then_, else_ } => {
            let (cond, sc) = canon_bool(cond, clock)?;
            let (then_, st) = canon_bv(then_, clock)?;
            let (else_, se) = canon_bv(else_, clock)?;
            (
                Ite {
                    cond: Box::new(cond),
                    then_: bx(then_),
                    else_: bx(else_),
                },
                1 + sc + st + se,
            )
        }
    };
    fold_bv(node, size, clock)
}

/// Build a commutative boolean comparison (`eq`/`ne`) with operands in
/// canonical order.
fn comm_cmp(
    f: fn(Box<BvTerm>, Box<BvTerm>) -> BoolTerm,
    (a, sa): Sized<BvTerm>,
    (b, sb): Sized<BvTerm>,
    clock: &mut Clock,
) -> Result<Sized<BoolTerm>, Expired> {
    let size = 1 + sa + sb;
    Ok(if cmp_bv(&a, sa, &b, sb, clock)? == Ordering::Greater {
        (f(bx(b), bx(a)), size)
    } else {
        (f(bx(a), bx(b)), size)
    })
}

/// A comparison with its operands in the given order.
fn cmp_node(
    f: fn(Box<BvTerm>, Box<BvTerm>) -> BoolTerm,
    (a, sa): Sized<BvTerm>,
    (b, sb): Sized<BvTerm>,
) -> Sized<BoolTerm> {
    (f(bx(a), bx(b)), 1 + sa + sb)
}

/// Canonicalize a boolean term — the entry point the solve pipeline calls on
/// each assertion before blasting.
pub fn canonicalize_bool(t: &BoolTerm) -> BoolTerm {
    match canonicalize_bool_until(t, &mut Clock::unbounded()) {
        Ok(t) => t,
        Err(Expired) => unreachable!("an unbounded clock never expires"),
    }
}

/// [`canonicalize_bool`] on the clock of a bounded call (#387): the same
/// term, or `Err(Expired)` once the deadline passes part-way. The clock is
/// charged with the pass's actual work (see the cost notes at the top of
/// this module), so one large assertion cannot overrun the deadline.
pub(crate) fn canonicalize_bool_until(
    t: &BoolTerm,
    clock: &mut Clock,
) -> Result<BoolTerm, Expired> {
    canon_bool(t, clock).map(|(t, _)| t)
}

fn canon_bool(t: &BoolTerm, clock: &mut Clock) -> Result<Sized<BoolTerm>, Expired> {
    use BoolTerm::*;
    clock.tick()?;
    let mut cb = |x: &BvTerm| canon_bv(x, clock);
    Ok(match t {
        // Commutative equality/disequality: order operands.
        Eq(a, b) => {
            let (a, b) = (cb(a)?, cb(b)?);
            comm_cmp(Eq, a, b, clock)?
        }
        Ne(a, b) => {
            let (a, b) = (cb(a)?, cb(b)?);
            comm_cmp(Ne, a, b, clock)?
        }
        // Ordered comparisons: canonicalize operands; mirror the "greater"
        // forms to their "less" twins (a > b ≡ b < a, a ≥ b ≡ b ≤ a — same for
        // signed) so mirrored queries share structure. Operands are
        // canonicalized left to right in the order the old pass built them.
        Ult(a, b) => cmp_node(Ult, cb(a)?, cb(b)?),
        Ule(a, b) => cmp_node(Ule, cb(a)?, cb(b)?),
        Ugt(a, b) => {
            let (b, a) = (cb(b)?, cb(a)?);
            cmp_node(Ult, b, a)
        }
        Uge(a, b) => {
            let (b, a) = (cb(b)?, cb(a)?);
            cmp_node(Ule, b, a)
        }
        Slt(a, b) => cmp_node(Slt, cb(a)?, cb(b)?),
        Sle(a, b) => cmp_node(Sle, cb(a)?, cb(b)?),
        Sgt(a, b) => {
            let (b, a) = (cb(b)?, cb(a)?);
            cmp_node(Slt, b, a)
        }
        Sge(a, b) => {
            let (b, a) = (cb(b)?, cb(a)?);
            cmp_node(Sle, b, a)
        }
        // Connectives: recurse.
        Not(x) => {
            let (x, sx) = canon_bool(x, clock)?;
            (Not(Box::new(x)), 1 + sx)
        }
        And(a, b) => {
            let (a, sa) = canon_bool(a, clock)?;
            let (b, sb) = canon_bool(b, clock)?;
            (And(Box::new(a), Box::new(b)), 1 + sa + sb)
        }
        Or(a, b) => {
            let (a, sa) = canon_bool(a, clock)?;
            let (b, sb) = canon_bool(b, clock)?;
            (Or(Box::new(a), Box::new(b)), 1 + sa + sb)
        }
    })
}

/// The canonicalization as it was before #387, kept verbatim as the oracle
/// the clocked pass is held to: byte-identical output (the #283 gate pins
/// the CNF sizes this order and these folds produce).
#[cfg(test)]
pub(crate) mod reference {
    use crate::eval::{self, Env};
    use crate::term::{BoolTerm, BvTerm};
    use std::cmp::Ordering;

    fn bx(t: BvTerm) -> Box<BvTerm> {
        Box::new(t)
    }

    fn cmp_bv(a: &BvTerm, b: &BvTerm) -> Ordering {
        format!("{a:?}").cmp(&format!("{b:?}"))
    }

    fn fold_bv(node: BvTerm) -> BvTerm {
        if matches!(node, BvTerm::Const { .. }) {
            return node;
        }
        match (eval::eval_bv(&node, &Env::new()), eval::bv_sort(&node)) {
            (Ok(value), Ok(sort)) => BvTerm::Const { value, sort },
            _ => node,
        }
    }

    fn comm(f: fn(Box<BvTerm>, Box<BvTerm>) -> BvTerm, a: BvTerm, b: BvTerm) -> BvTerm {
        if cmp_bv(&a, &b) == Ordering::Greater {
            f(bx(b), bx(a))
        } else {
            f(bx(a), bx(b))
        }
    }

    pub(crate) fn canonicalize_bv(t: &BvTerm) -> BvTerm {
        use BvTerm::*;
        let node = match t {
            Const { .. } | Var { .. } => t.clone(),
            Add(a, b) => comm(Add, canonicalize_bv(a), canonicalize_bv(b)),
            Mul(a, b) => comm(Mul, canonicalize_bv(a), canonicalize_bv(b)),
            And(a, b) => comm(And, canonicalize_bv(a), canonicalize_bv(b)),
            Or(a, b) => comm(Or, canonicalize_bv(a), canonicalize_bv(b)),
            Xor(a, b) => comm(Xor, canonicalize_bv(a), canonicalize_bv(b)),
            Sub(a, b) => Sub(bx(canonicalize_bv(a)), bx(canonicalize_bv(b))),
            Udiv(a, b) => Udiv(bx(canonicalize_bv(a)), bx(canonicalize_bv(b))),
            Urem(a, b) => Urem(bx(canonicalize_bv(a)), bx(canonicalize_bv(b))),
            Shl(a, b) => Shl(bx(canonicalize_bv(a)), bx(canonicalize_bv(b))),
            Lshr(a, b) => Lshr(bx(canonicalize_bv(a)), bx(canonicalize_bv(b))),
            Ashr(a, b) => Ashr(bx(canonicalize_bv(a)), bx(canonicalize_bv(b))),
            Rotr(a, b) => Rotr(bx(canonicalize_bv(a)), bx(canonicalize_bv(b))),
            Not(a) => Not(bx(canonicalize_bv(a))),
            Neg(a) => Neg(bx(canonicalize_bv(a))),
            Rotl(a, b) => Rotl(bx(canonicalize_bv(a)), bx(canonicalize_bv(b))),
            Sdiv(a, b) => Sdiv(bx(canonicalize_bv(a)), bx(canonicalize_bv(b))),
            Srem(a, b) => Srem(bx(canonicalize_bv(a)), bx(canonicalize_bv(b))),
            Extract { hi, lo, arg } => Extract {
                hi: *hi,
                lo: *lo,
                arg: bx(canonicalize_bv(arg)),
            },
            Concat(a, b) => Concat(bx(canonicalize_bv(a)), bx(canonicalize_bv(b))),
            ZeroExt { by, arg } => ZeroExt {
                by: *by,
                arg: bx(canonicalize_bv(arg)),
            },
            SignExt { by, arg } => SignExt {
                by: *by,
                arg: bx(canonicalize_bv(arg)),
            },
            Ite { cond, then_, else_ } => Ite {
                cond: Box::new(canonicalize_bool(cond)),
                then_: bx(canonicalize_bv(then_)),
                else_: bx(canonicalize_bv(else_)),
            },
        };
        fold_bv(node)
    }

    fn comm_cmp(f: fn(Box<BvTerm>, Box<BvTerm>) -> BoolTerm, a: BvTerm, b: BvTerm) -> BoolTerm {
        if cmp_bv(&a, &b) == Ordering::Greater {
            f(bx(b), bx(a))
        } else {
            f(bx(a), bx(b))
        }
    }

    pub(crate) fn canonicalize_bool(t: &BoolTerm) -> BoolTerm {
        use BoolTerm::*;
        let cb = canonicalize_bv;
        match t {
            Eq(a, b) => comm_cmp(Eq, cb(a), cb(b)),
            Ne(a, b) => comm_cmp(Ne, cb(a), cb(b)),
            Ult(a, b) => Ult(bx(cb(a)), bx(cb(b))),
            Ule(a, b) => Ule(bx(cb(a)), bx(cb(b))),
            Ugt(a, b) => Ult(bx(cb(b)), bx(cb(a))),
            Uge(a, b) => Ule(bx(cb(b)), bx(cb(a))),
            Slt(a, b) => Slt(bx(cb(a)), bx(cb(b))),
            Sle(a, b) => Sle(bx(cb(a)), bx(cb(b))),
            Sgt(a, b) => Slt(bx(cb(b)), bx(cb(a))),
            Sge(a, b) => Sle(bx(cb(b)), bx(cb(a))),
            Not(x) => Not(Box::new(canonicalize_bool(x))),
            And(a, b) => And(
                Box::new(canonicalize_bool(a)),
                Box::new(canonicalize_bool(b)),
            ),
            Or(a, b) => Or(
                Box::new(canonicalize_bool(a)),
                Box::new(canonicalize_bool(b)),
            ),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::Sort;

    fn v(name: &str, w: u32) -> BvTerm {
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

    #[test]
    fn commuted_products_canonicalize_identically() {
        // The A5 crux: mul(a,b) and mul(b,a) must reduce to the SAME term.
        let ab = BvTerm::Mul(Box::new(v("a", 32)), Box::new(v("b", 32)));
        let ba = BvTerm::Mul(Box::new(v("b", 32)), Box::new(v("a", 32)));
        assert_eq!(
            format!("{:?}", canonicalize_bv(&ab)),
            format!("{:?}", canonicalize_bv(&ba)),
            "commutative operands must canonicalize to one form"
        );
    }

    #[test]
    fn constants_fold() {
        // mul(2, 3) over 8 bits folds to the literal 6.
        let folded = canonicalize_bv(&BvTerm::Mul(Box::new(c(2, 8)), Box::new(c(3, 8))));
        assert!(
            matches!(folded, BvTerm::Const { value: 6, .. }),
            "mul(2,3) must fold to Const 6, got {folded:?}"
        );
        // Modular fold: 200 + 100 over 8 bits wraps to 44.
        let wrap = canonicalize_bv(&BvTerm::Add(Box::new(c(200, 8)), Box::new(c(100, 8))));
        assert!(matches!(wrap, BvTerm::Const { value: 44, .. }));
    }

    #[test]
    fn greater_comparisons_mirror_to_less() {
        // a > b canonicalizes to b < a (structurally an Ult with swapped args).
        let gt = BoolTerm::Ugt(Box::new(v("a", 32)), Box::new(v("b", 32)));
        match canonicalize_bool(&gt) {
            BoolTerm::Ult(l, r) => {
                assert_eq!(format!("{l:?}"), format!("{:?}", v("b", 32)));
                assert_eq!(format!("{r:?}"), format!("{:?}", v("a", 32)));
            }
            other => panic!("Ugt must mirror to Ult, got {other:?}"),
        }
    }

    #[test]
    fn canonicalization_preserves_bv_semantics() {
        // The soundness-relevant property: canonicalize(t) evaluates identically
        // to t on every assignment. Exercise a mix of commutative, const, and
        // structural shapes over an exhaustive 4-bit-ish sweep of two vars.
        let terms = [
            BvTerm::Mul(Box::new(v("a", 8)), Box::new(v("b", 8))),
            BvTerm::Add(Box::new(v("a", 8)), Box::new(c(3, 8))),
            BvTerm::Xor(
                Box::new(BvTerm::And(Box::new(v("a", 8)), Box::new(v("b", 8)))),
                Box::new(v("a", 8)),
            ),
            BvTerm::Sub(Box::new(v("b", 8)), Box::new(v("a", 8))),
            BvTerm::Or(Box::new(c(0xF0, 8)), Box::new(v("a", 8))),
        ];
        for t in &terms {
            let ct = canonicalize_bv(t);
            for a in (0u128..256).step_by(17) {
                for b in (0u128..256).step_by(13) {
                    let mut env = Env::new();
                    env.insert("a".into(), a);
                    env.insert("b".into(), b);
                    assert_eq!(
                        eval::eval_bv(t, &env),
                        eval::eval_bv(&ct, &env),
                        "canonicalization changed semantics of {t:?} at a={a},b={b}"
                    );
                }
            }
        }
    }

    #[test]
    fn canonicalization_preserves_bool_semantics() {
        let goals = [
            BoolTerm::Ne(
                Box::new(BvTerm::Mul(Box::new(v("a", 8)), Box::new(v("b", 8)))),
                Box::new(BvTerm::Mul(Box::new(v("b", 8)), Box::new(v("a", 8)))),
            ),
            BoolTerm::Ugt(Box::new(v("a", 8)), Box::new(v("b", 8))),
            BoolTerm::Sge(Box::new(v("a", 8)), Box::new(v("b", 8))),
        ];
        for g in &goals {
            let cg = canonicalize_bool(g);
            for a in (0u128..256).step_by(11) {
                for b in (0u128..256).step_by(7) {
                    let mut env = Env::new();
                    env.insert("a".into(), a);
                    env.insert("b".into(), b);
                    assert_eq!(
                        eval::eval_bool(g, &env),
                        eval::eval_bool(&cg, &env),
                        "canonicalization changed semantics of {g:?} at a={a},b={b}"
                    );
                }
            }
        }
    }

    /// A small deterministic generator (xorshift) of random terms over
    /// every operator, few variables, many constants and mixed widths —
    /// well-sorted and ill-sorted, constant and not, `Ite` conditions with
    /// short-circuit connectives — so folds, partial folds and failed folds
    /// all occur.
    struct Gen(u64);

    impl Gen {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn pick(&mut self, n: u64) -> u64 {
            self.next() % n
        }
        fn width(&mut self) -> u32 {
            [1, 2, 3, 4, 8, 8, 8, 0, 129][self.pick(9) as usize]
        }
        fn bv(&mut self, depth: u32) -> BvTerm {
            use BvTerm::*;
            let b = |t: BvTerm| Box::new(t);
            if depth == 0 || self.pick(5) == 0 {
                let w = if self.pick(10) == 0 { self.width() } else { 4 };
                return if self.pick(3) == 0 {
                    v(["a", "b", "c"][self.pick(3) as usize], w)
                } else {
                    c(u128::from(self.pick(20)), w)
                };
            }
            let d = depth - 1;
            match self.pick(24) {
                0 => Add(b(self.bv(d)), b(self.bv(d))),
                1 => Mul(b(self.bv(d)), b(self.bv(d))),
                2 => And(b(self.bv(d)), b(self.bv(d))),
                3 => Or(b(self.bv(d)), b(self.bv(d))),
                4 => Xor(b(self.bv(d)), b(self.bv(d))),
                5 => Sub(b(self.bv(d)), b(self.bv(d))),
                6 => Udiv(b(self.bv(d)), b(self.bv(d))),
                7 => Urem(b(self.bv(d)), b(self.bv(d))),
                8 => Shl(b(self.bv(d)), b(self.bv(d))),
                9 => Lshr(b(self.bv(d)), b(self.bv(d))),
                10 => Ashr(b(self.bv(d)), b(self.bv(d))),
                11 => Rotr(b(self.bv(d)), b(self.bv(d))),
                12 => Rotl(b(self.bv(d)), b(self.bv(d))),
                13 => Sdiv(b(self.bv(d)), b(self.bv(d))),
                14 => Srem(b(self.bv(d)), b(self.bv(d))),
                15 => Not(b(self.bv(d))),
                16 => Neg(b(self.bv(d))),
                17 => {
                    let (lo, hi) = (self.pick(4) as u32, self.pick(5) as u32);
                    Extract {
                        hi,
                        lo,
                        arg: b(self.bv(d)),
                    }
                }
                18 => Concat(b(self.bv(d)), b(self.bv(d))),
                19 => ZeroExt {
                    by: self.pick(3) as u32,
                    arg: b(self.bv(d)),
                },
                20 => SignExt {
                    by: self.pick(3) as u32,
                    arg: b(self.bv(d)),
                },
                _ => Ite {
                    cond: Box::new(self.boolean(d)),
                    then_: b(self.bv(d)),
                    else_: b(self.bv(d)),
                },
            }
        }
        fn boolean(&mut self, depth: u32) -> BoolTerm {
            use BoolTerm::*;
            let b = |t: BvTerm| Box::new(t);
            let d = depth.saturating_sub(1);
            match self.pick(if depth == 0 { 10 } else { 13 }) {
                0 => Eq(b(self.bv(d)), b(self.bv(d))),
                1 => Ne(b(self.bv(d)), b(self.bv(d))),
                2 => Ult(b(self.bv(d)), b(self.bv(d))),
                3 => Ule(b(self.bv(d)), b(self.bv(d))),
                4 => Ugt(b(self.bv(d)), b(self.bv(d))),
                5 => Uge(b(self.bv(d)), b(self.bv(d))),
                6 => Slt(b(self.bv(d)), b(self.bv(d))),
                7 => Sle(b(self.bv(d)), b(self.bv(d))),
                8 => Sgt(b(self.bv(d)), b(self.bv(d))),
                9 => Sge(b(self.bv(d)), b(self.bv(d))),
                10 => Not(Box::new(self.boolean(d))),
                11 => And(Box::new(self.boolean(d)), Box::new(self.boolean(d))),
                _ => Or(Box::new(self.boolean(d)), Box::new(self.boolean(d))),
            }
        }
    }

    /// #387: the clocked pass (linear folding, charged formatting) gives
    /// byte-identical output to the pre-#387 pass on random terms, and
    /// folds as often (the count is printed and must be non-trivial, so
    /// the comparison is not vacuous).
    // rivet: verifies VER-102
    #[test]
    fn clocked_canonicalization_is_byte_identical_to_the_reference() {
        let mut g = Gen(0x9E37_79B9_7F4A_7C15);
        let (mut folded, mut kept, mut ites) = (0u32, 0u32, 0u32);
        for i in 0..20_000 {
            let depth = 1 + (i % 6);
            let t = g.boolean(depth);
            let got = format!("{:?}", canonicalize_bool(&t));
            let want = format!("{:?}", reference::canonicalize_bool(&t));
            assert_eq!(got, want, "canonical form differs on {t:?}");
            let bv = g.bv(depth);
            let got = canonicalize_bv(&bv);
            let want = reference::canonicalize_bv(&bv);
            assert_eq!(format!("{got:?}"), format!("{want:?}"), "on {bv:?}");
            if matches!(bv, BvTerm::Ite { .. }) {
                ites += 1;
            }
            if matches!(got, BvTerm::Const { .. }) && !matches!(bv, BvTerm::Const { .. }) {
                folded += 1;
            } else {
                kept += 1;
            }
        }
        assert!(
            folded > 1_000 && kept > 1_000 && ites > 500,
            "{folded} {kept} {ites}"
        );
    }

    /// The clocked pass under a live deadline gives the same output as the
    /// unclocked one, and under a passed deadline on a large term it stops.
    // rivet: verifies VER-102
    #[test]
    fn clocked_canonicalization_stops_or_agrees() {
        use std::time::{Duration, Instant};
        let mut g = Gen(42);
        let mut far = Clock::until(Instant::now() + Duration::from_secs(3600));
        for _ in 0..2_000 {
            let t = g.boolean(5);
            let got = canonicalize_bool_until(&t, &mut far).expect("far deadline");
            assert_eq!(format!("{got:?}"), format!("{:?}", canonicalize_bool(&t)));
        }
        // A deep chain: recursion wants a larger stack than a test thread's.
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(|| {
                let mut a = v("x0", 1);
                for k in 1..2_000 {
                    a = BvTerm::Add(Box::new(a), Box::new(v(&format!("x{k}"), 1)));
                }
                let q = BoolTerm::Ne(Box::new(a.clone()), Box::new(a));
                let mut past = Clock::until(Instant::now() - Duration::from_millis(1));
                assert!(matches!(
                    canonicalize_bool_until(&q, &mut past),
                    Err(Expired)
                ));
            })
            .expect("spawn")
            .join()
            .expect("the passed deadline must stop canonicalization");
    }
}

//! Issue #375 (TR-102): a deadline bounds the WHOLE bounded call — array
//! elimination, lowering, bit-blasting, loading and search — not only the
//! SAT search.
//!
//! The queries are sized so that their lowering ALONE (no search) takes
//! clearly longer than the deadline: the tests measure that lowering on the
//! machine they run on and derive the deadline from it (a quarter of it),
//! so they make the same claim in a debug and a release build. Before
//! #375 the bounded call ran the whole lowering and the load before it
//! first looked at the clock: measured on the 50 × 50 store-chain query in
//! a debug build, 1.63 s for a 100 ms deadline.

use crate::deadline::{Clock, STRIDE, reads};
use crate::sliver::{ArrayTerm, ExtBoolTerm, ExtBvTerm, ExtOp};
use crate::solver::{CheckResult, Solver};
use crate::term::{BoolTerm, BvTerm, Sort};
use std::time::{Duration, Instant};

fn ext_var(name: &str, width: u32) -> ExtBvTerm {
    ExtBvTerm::Core(BvTerm::Var {
        name: name.into(),
        sort: Sort::new(width),
    })
}

/// `stores` writes at symbolic indices, then `reads` symbolic reads of the
/// result: elimination re-lowers the whole store chain under every read
/// (reads × stores `ite` levels) and relates every pair of base reads (the
/// reads² / 2 congruence), so the core it hands to the blaster is large.
fn store_chain(stores: usize) -> ArrayTerm {
    let mut mem = ArrayTerm::Var { name: "mem".into() };
    for k in 0..stores {
        mem = ArrayTerm::Store {
            array: Box::new(mem),
            index: Box::new(ext_var(&format!("s{k}"), 32)),
            value: Box::new(ext_var(&format!("w{k}"), 8)),
        };
    }
    mem
}

fn store_chain_query(stores: usize, reads: usize) -> Vec<ExtBoolTerm> {
    let mem = store_chain(stores);
    (0..reads)
        .map(|r| {
            let read = ExtBvTerm::Select {
                array: Box::new(mem.clone()),
                index: Box::new(ext_var(&format!("r{r}"), 32)),
            };
            let other = ExtBvTerm::Op(Box::new(ExtOp::Add(
                ext_var(&format!("w{r}"), 8),
                ext_var("c", 8),
            )));
            ExtBoolTerm::Ne(read, other)
        })
        .collect()
}

/// `x0 * x1 * … * x(n-1)` against the product in the reverse order: one
/// core assertion, `n - 1` 32-bit multipliers on each side. Canonicalized
/// to the same product, it is root-decided `Unsat` — but only after both
/// multiplier chains are blasted, which is the long part.
fn mul_chain(n: usize) -> Solver {
    let var = |s: String| BvTerm::Var {
        name: s,
        sort: Sort::new(32),
    };
    let mut a = var("x0".into());
    let mut b = var("x0".into());
    for k in 1..n {
        a = BvTerm::Mul(Box::new(a), Box::new(var(format!("x{k}"))));
        b = BvTerm::Mul(Box::new(var(format!("x{k}"))), Box::new(b));
    }
    let mut s = Solver::new();
    s.assert(BoolTerm::Ne(Box::new(a), Box::new(b)));
    s
}

/// The shortest of three timed runs of `f`, for the reference a test derives
/// its deadline from and for the bounded run. Noise only ever adds time: a
/// reference stretched by a preempted run gives a deadline the bounded call
/// can meet, whose `Unsat` is then right and the test wrong (#393).
pub(crate) fn quietest(mut f: impl FnMut()) -> Duration {
    (0..3)
        .map(|_| {
            let start = Instant::now();
            f();
            start.elapsed()
        })
        .min()
        .expect("three runs")
}

/// The deadline (a quarter of the measured lowering) and the stated slack
/// (half of it, at least 100 ms against scheduler noise). The measured
/// overrun is far below: see the CHANGELOG entry of #375.
fn deadline_and_slack(lowering: Duration) -> (u64, Duration) {
    let t = (lowering.as_millis() as u64 / 4).max(1);
    let slack = (lowering / 2).max(Duration::from_millis(100));
    (t, slack)
}

/// Run `call` under the deadline derived from `lowering`; it must answer
/// `Unknown` within `t + slack` — and `lowering` (the lowering alone)
/// exceeds `t`, so before #375 this could not hold.
fn assert_bounded(what: &str, lowering: Duration, mut call: impl FnMut(u64) -> CheckResult) {
    let (t, slack) = deadline_and_slack(lowering);
    assert!(
        lowering > Duration::from_millis(t),
        "{what}: the lowering alone ({lowering:?}) must exceed the deadline ({t} ms)"
    );
    // The shortest of three runs: one preempted run says nothing about the
    // clock (#393). Every run must be Unknown unless it was decided within
    // the deadline, which is then the right answer.
    let took = quietest(|| {
        let start = Instant::now();
        let result = call(t);
        let took = start.elapsed();
        assert!(
            matches!(result, CheckResult::Unknown) || took <= Duration::from_millis(t),
            "{what}: decided {took:?} into a {t} ms deadline, must be Unknown: {result:?} \
             (lowering alone {lowering:?})"
        );
    });
    let bound = Duration::from_millis(t) + slack;
    assert!(
        took <= bound,
        "{what}: the call took {took:?} under a {t} ms deadline (bound {bound:?}; \
         lowering alone {lowering:?})"
    );
}

/// The issue's acceptance test, sliver leg: a store-chain query whose
/// elimination and lowering alone take far longer than the deadline is
/// `Unknown` within the deadline plus the stated slack.
// rivet: verifies VER-102
#[test]
fn deadline_bounds_sliver_elimination_and_lowering() {
    let q = store_chain_query(50, 50);
    let lowering = quietest(|| {
        let solver = Solver::from_sliver(&q).expect("in the sliver");
        assert!(
            solver.lower_clauses() > 1_000_000,
            "the query must be large"
        );
    });
    assert_bounded("sliver 50x50", lowering, |t| {
        Solver::check_sliver_with_deadline(&q, t)
    });
}

/// The core leg: one assertion whose bit-blasting alone takes far longer
/// than the deadline. Before #375 this was root-decided `Unsat` after the
/// full lowering, however short the deadline.
// rivet: verifies VER-102
#[test]
fn deadline_bounds_core_lowering() {
    let s = mul_chain(40);
    let lowering = quietest(|| assert!(s.lower_clauses() > 100_000, "the query must be large"));
    assert_bounded("mul chain 40", lowering, |t| s.check_with_deadline(t));
}

/// A generous deadline changes no verdict: the bounded call reads the
/// clock throughout (checked, so this is not the unbounded path in
/// disguise) and returns the verdict the unbounded call returns — a
/// certificate the consumer re-checks for `Unsat`, a model for `Sat`.
// rivet: verifies VER-102
#[test]
fn generous_deadline_keeps_every_verdict() {
    const GENEROUS: u64 = 600_000;

    // Core, certified Unsat after a large lowering.
    let s = mul_chain(10);
    let before = reads::count();
    match s.check_with_deadline(GENEROUS) {
        CheckResult::Unsat(cert) => cert.recheck().expect("certificate must check"),
        other => panic!("mul chain: a generous deadline must decide Unsat, got {other:?}"),
    }
    assert!(
        reads::count() > before,
        "the bounded call must read the clock"
    );
    assert!(matches!(s.check(), CheckResult::Unsat(_)));

    // Sliver, certified Unsat: read-over-write at the index last written,
    // under a long store chain.
    let i = ext_var("i", 32);
    let v = ext_var("v", 8);
    let top = ArrayTerm::Store {
        array: Box::new(store_chain(40)),
        index: Box::new(i.clone()),
        value: Box::new(v.clone()),
    };
    let reads_at = |j: usize| ExtBvTerm::Select {
        array: Box::new(top.clone()),
        index: Box::new(ext_var(&format!("r{j}"), 32)),
    };
    let mut unsat: Vec<ExtBoolTerm> = (0..20)
        .map(|j| ExtBoolTerm::Eq(reads_at(j), reads_at(j)))
        .collect();
    unsat.push(ExtBoolTerm::Ne(
        ExtBvTerm::Select {
            array: Box::new(top.clone()),
            index: Box::new(i),
        },
        v,
    ));
    let before = reads::count();
    match Solver::check_sliver_with_deadline(&unsat, GENEROUS) {
        CheckResult::Unsat(cert) => cert.recheck().expect("certificate must check"),
        other => panic!("sliver unsat: a generous deadline must decide Unsat, got {other:?}"),
    }
    assert!(
        reads::count() > before,
        "the bounded call must read the clock"
    );
    assert!(matches!(
        Solver::check_sliver(&unsat),
        CheckResult::Unsat(_)
    ));

    // Sliver, Sat: the store-chain query, small enough to decide quickly.
    let sat = store_chain_query(15, 15);
    let before = reads::count();
    match Solver::check_sliver_with_deadline(&sat, GENEROUS) {
        CheckResult::Sat(_) => {}
        other => panic!("sliver sat: a generous deadline must decide Sat, got {other:?}"),
    }
    assert!(
        reads::count() > before,
        "the bounded call must read the clock"
    );
    assert!(matches!(Solver::check_sliver(&sat), CheckResult::Sat(_)));
}

/// An expired deadline is `Unknown` in every phase it can land in — never
/// a verdict the trusted gate has not accepted. Sweeping the deadline
/// across the bounded call lands it in elimination, lowering, the hint
/// pass, loading, the descent and the gate; whatever is returned must be
/// `Unknown` or a verdict whose certificate re-checks.
// rivet: verifies VER-102
#[test]
fn every_expiry_point_is_unknown_or_a_checked_verdict() {
    let q = store_chain_query(15, 15);
    let start = Instant::now();
    let decided = Solver::check_sliver(&q);
    let full = start.elapsed().as_millis() as u64;
    assert!(matches!(decided, CheckResult::Sat(_)));
    let steps = 12u64;
    for k in 0..=steps {
        match Solver::check_sliver_with_deadline(&q, full * k / steps) {
            CheckResult::Unknown | CheckResult::Sat(_) => {}
            CheckResult::Unsat(cert) => panic!("a Sat query must never be Unsat: {cert:?}"),
        }
    }
    let s = mul_chain(10);
    let start = Instant::now();
    assert!(matches!(s.check(), CheckResult::Unsat(_)));
    let full = start.elapsed().as_millis() as u64;
    for k in 0..=steps {
        match s.check_with_deadline(full * k / steps) {
            CheckResult::Unknown => {}
            CheckResult::Unsat(cert) => cert.recheck().expect("certificate must check"),
            CheckResult::Sat(m) => panic!("an Unsat query must never be Sat: {m:?}"),
        }
    }
}

// ── #387: a deadline bounds the work inside ONE assertion, and every
// clocked phase on its own ──────────────────────────────────────────────
//
// The tests above size a whole call. The ones below each make ONE phase
// dominate its run — canonicalization of one large assertion, the term-DAG
// walk, the derived-op rewrite, the sliver elimination's boolean walk, its
// bitvector walk, its two congruence loops, the SAT solver's clause scan
// and its clause load — so removing that phase's charge is seen: the run
// then overshoots the bound. Run with a large stack: the terms are deep.

/// Run `f` on a thread with a stack large enough for the deep terms here.
fn deep<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(f)
        .expect("spawn")
        .join()
        .unwrap_or_else(|e| std::panic::resume_unwind(e))
}

/// The smallest of the sizes `n0, 2·n0, 4·n0, …` whose unbounded run of a
/// phase takes at least `floor`, with that time — so a test stays a
/// measurement of the phase in a debug and a release build alike.
fn sized<I>(
    what: &str,
    n0: usize,
    floor: Duration,
    mut make: impl FnMut(usize) -> I,
    mut unbounded: impl FnMut(&I),
) -> (I, Duration) {
    let mut n = n0;
    for _ in 0..12 {
        let input = make(n);
        let took = quietest(|| unbounded(&input));
        if took >= floor {
            return (input, took);
        }
        n *= 2;
    }
    panic!("{what}: no size up to {n} took {floor:?}");
}

/// A phase run on the clock of a deadline at a quarter of its measured
/// unbounded time must stop (`expired`) within 60 % of it: a phase stops
/// within one clock stride of the deadline (the rest of the margin absorbs
/// scheduler noise under a parallel test run), and without its charge it
/// runs to the end.
fn assert_phase_bounded(what: &str, unbounded: Duration, mut run: impl FnMut(Clock) -> bool) {
    let deadline = unbounded / 4;
    let bound = unbounded * 3 / 5;
    // Every run must stop; the shortest of three is compared, since one
    // preempted run says nothing about the clock (#393). A missing charge
    // is caught by the `*_is_charged` tests, which time nothing.
    let took = quietest(|| {
        assert!(
            run(Clock::until(Instant::now() + deadline)),
            "{what}: a deadline at {deadline:?} (unbounded {unbounded:?}) must stop the phase"
        );
    });
    assert!(
        took <= bound,
        "{what}: the phase took {took:?} under a {deadline:?} deadline (bound {bound:?}; \
         unbounded {unbounded:?})"
    );
}

const PHASE_FLOOR: Duration = Duration::from_millis(300);

fn var1(name: String) -> BvTerm {
    BvTerm::Var {
        name,
        sort: Sort::new(1),
    }
}

/// The probe of #387 at loom's term cap: `Ne(a, extract(a))` with `a` a
/// left-nested chain of width-1 variables built by `op`, exactly `nodes`
/// term nodes in the one assertion (the `extract` pads the count).
fn one_assertion(nodes: usize, op: fn(Box<BvTerm>, Box<BvTerm>) -> BvTerm) -> BoolTerm {
    let side = (nodes - 1) / 2;
    let side = if side.is_multiple_of(2) {
        side - 1
    } else {
        side
    };
    let mut a = var1("x0".into());
    for k in 1..side.div_ceil(2) {
        a = op(Box::new(a), Box::new(var1(format!("x{k}"))));
    }
    let mut b = a.clone();
    for _ in 0..(nodes - 1 - 2 * side) {
        b = BvTerm::Extract {
            hi: 0,
            lo: 0,
            arg: Box::new(b),
        };
    }
    BoolTerm::Ne(Box::new(a), Box::new(b))
}

fn size_bool(t: &BoolTerm) -> usize {
    match t {
        BoolTerm::Not(x) => 1 + size_bool(x),
        BoolTerm::And(a, b) | BoolTerm::Or(a, b) => 1 + size_bool(a) + size_bool(b),
        BoolTerm::Eq(a, b)
        | BoolTerm::Ne(a, b)
        | BoolTerm::Ult(a, b)
        | BoolTerm::Ule(a, b)
        | BoolTerm::Ugt(a, b)
        | BoolTerm::Uge(a, b)
        | BoolTerm::Slt(a, b)
        | BoolTerm::Sle(a, b)
        | BoolTerm::Sgt(a, b)
        | BoolTerm::Sge(a, b) => 1 + size_bv(a) + size_bv(b),
    }
}

fn size_bv(t: &BvTerm) -> usize {
    use BvTerm::*;
    match t {
        Const { .. } | Var { .. } => 1,
        Extract { arg, .. } | ZeroExt { arg, .. } | SignExt { arg, .. } | Not(arg) | Neg(arg) => {
            1 + size_bv(arg)
        }
        Ite { cond, then_, else_ } => 1 + size_bool(cond) + size_bv(then_) + size_bv(else_),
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
        | Concat(a, b) => 1 + size_bv(a) + size_bv(b),
    }
}

/// The probe of #387 through the public bounded call: one assertion of
/// `nodes` nodes whose canonicalization alone takes longer than the
/// deadline answers `Unknown` within the deadline plus the stated slack.
fn probe_387(what: &str, nodes: usize, op: fn(Box<BvTerm>, Box<BvTerm>) -> BvTerm) {
    let q = one_assertion(nodes, op);
    assert_eq!(size_bool(&q), nodes, "{what}: the probe's node count");
    let canonicalization = quietest(|| drop(crate::canon::canonicalize_bool(&q)));
    let mut s = Solver::new();
    s.assert(q);
    assert_bounded(what, canonicalization, |t| s.check_with_deadline(t));
}

/// The acceptance test of #387 at loom's cap (`MAX_TERM_NODES = 4096`):
/// before #387 canonicalization never read the clock, and this one
/// assertion overran a 50 ms deadline by 84x at 2 000 nodes and by 90 s
/// at 4 096.
// rivet: verifies VER-102
#[test]
fn deadline_bounds_canonicalization_of_one_add_chain() {
    deep(|| probe_387("add chain, 4096 nodes", 4096, BvTerm::Add));
}

/// The same at the cap for a non-commutative deep shape (`concat` keeps
/// operand order, so its canonicalization is the fold, not the ordering):
/// `extract(concat(…))` levels keep the width at 1. Before #387 the fold
/// alone took 9.4 s (release) on this assertion.
// rivet: verifies VER-102
#[test]
fn deadline_bounds_canonicalization_of_one_concat_chain() {
    fn level(a: Box<BvTerm>, b: Box<BvTerm>) -> BvTerm {
        BvTerm::Extract {
            hi: 0,
            lo: 0,
            arg: Box::new(BvTerm::Concat(a, b)),
        }
    }
    deep(|| {
        // `level` adds 3 nodes per variable; pad with `extract` as above.
        let mut a = var1("x0".into());
        let mut k = 1;
        while 2 * (size_bv(&a) + 3) < 4096 {
            a = level(Box::new(a), Box::new(var1(format!("x{k}"))));
            k += 1;
        }
        let mut b = a.clone();
        while 1 + size_bv(&a) + size_bv(&b) < 4096 {
            b = BvTerm::Extract {
                hi: 0,
                lo: 0,
                arg: Box::new(b),
            };
        }
        let q = BoolTerm::Ne(Box::new(a), Box::new(b));
        assert_eq!(size_bool(&q), 4096);
        // Since #387 this shape's canonicalization is linear (the fold no
        // longer re-evaluates every subtree), so the deadline is a quarter
        // of the whole lowering, which the term-DAG walk now dominates.
        let mut s = Solver::new();
        s.assert(q);
        let lowering = quietest(|| assert!(s.lower_clauses() > 0, "the query lowers"));
        assert_bounded("concat chain, 4096 nodes", lowering, |t| {
            s.check_with_deadline(t)
        });
    });
}

/// Canonicalization on its own clock: the probe's assertion, grown until
/// the pass takes `PHASE_FLOOR`, stops near a deadline at a quarter of it.
// rivet: verifies VER-102
#[test]
fn deadline_bounds_the_canonicalization_phase() {
    deep(|| {
        let (q, unbounded) = sized(
            "canonicalization",
            2048,
            PHASE_FLOOR,
            |n| one_assertion(n, BvTerm::Add),
            |q| drop(crate::canon::canonicalize_bool(q)),
        );
        assert_phase_bounded("canonicalization", unbounded, |mut c| {
            crate::canon::canonicalize_bool_until(&q, &mut c).is_err()
        });
    });
}

/// The term-DAG walk sort-checks every subterm it enters, quadratic on a
/// chain; each check is charged its subterm's size (#387).
// rivet: verifies VER-102
#[test]
fn deadline_bounds_the_dag_walk() {
    deep(|| {
        let canon = |n: usize| crate::canon::canonicalize_bool(&one_assertion(n, BvTerm::Add));
        let (q, unbounded) = sized("dag walk", 4096, PHASE_FLOOR, canon, |q| {
            let mut b = crate::dag::DagBuilder::new(true);
            b.assert_root(q).expect("sorted");
            drop(b);
        });
        assert_phase_bounded("dag walk", unbounded, |mut c| {
            let mut b = crate::dag::DagBuilder::new(true);
            let r = b.assert_root_until(&q, &mut c);
            drop(b);
            matches!(r, Err(Ok(_)))
        });
    });
}

/// The derived-op rewrite sort-checks the operand of every derived op,
/// so `n` `bvneg` levels over a wide operand of `m` nodes cost `n · m`
/// while the walk ticks only `m + n` times — fewer than one clock stride
/// for the levels: each rewrite is charged its operand's and its result's
/// size (#387).
// rivet: verifies VER-102
#[test]
fn deadline_bounds_the_derived_op_rewrite() {
    deep(|| {
        let wide = {
            let mut level: Vec<BvTerm> = (0..1 << 14)
                .map(|i| BvTerm::Var {
                    name: format!("x{}", i % 64),
                    sort: Sort::new(8),
                })
                .collect();
            while level.len() > 1 {
                level = level
                    .chunks(2)
                    .map(|p| BvTerm::Add(Box::new(p[0].clone()), Box::new(p[1].clone())))
                    .collect();
            }
            level.pop().expect("one root")
        };
        let neg_levels = move |n: usize| {
            let mut a = wide.clone();
            for _ in 0..n {
                a = BvTerm::Neg(Box::new(a));
            }
            BoolTerm::Ult(
                Box::new(a),
                Box::new(BvTerm::Var {
                    name: "y".into(),
                    sort: Sort::new(8),
                }),
            )
        };
        let (q, unbounded) = sized("rewrite", 16, PHASE_FLOOR, neg_levels, |q| {
            drop(crate::lowering::expand_bool(q).expect("sorted"))
        });
        assert_phase_bounded("rewrite", unbounded, |mut c| {
            matches!(
                crate::lowering::expand_bool_until(&q, &mut c),
                Err(crate::lowering::ExpandStop::Expired)
            )
        });
    });
}

/// Elimination on its own clock, as [`Solver::check_sliver_with_deadline`]
/// runs it.
fn eliminate(q: &[ExtBoolTerm], c: &mut Clock) -> bool {
    matches!(
        crate::sliver::lower_ext_until(q, c),
        Err(crate::sliver::Halt::Expired)
    )
}

fn eliminate_unbounded(q: &[ExtBoolTerm]) {
    drop(crate::sliver::lower_ext(q).expect("in the sliver"));
}

/// The elimination's boolean walk (one tick per boolean node): many
/// assertions of deep `not` chains over one comparison each, so boolean
/// nodes outnumber bitvector nodes a thousand to one.
// rivet: verifies VER-102
#[test]
fn deadline_bounds_the_sliver_boolean_walk() {
    deep(|| {
        let make = |k: usize| -> Vec<ExtBoolTerm> {
            (0..k)
                .map(|i| {
                    let mut t =
                        ExtBoolTerm::Eq(ext_var(&format!("a{i}"), 8), ext_var(&format!("b{i}"), 8));
                    for _ in 0..1000 {
                        t = ExtBoolTerm::Not(Box::new(t));
                    }
                    t
                })
                .collect()
        };
        let (q, unbounded) = sized("sliver boolean walk", 64, PHASE_FLOOR, make, |q| {
            eliminate_unbounded(q)
        });
        assert_phase_bounded("sliver boolean walk", unbounded, |mut c| {
            eliminate(&q, &mut c)
        });
    });
}

/// The elimination's bitvector walk (one tick per bitvector node): deep
/// lifted `bvnot` chains, one comparison per assertion.
// rivet: verifies VER-102
#[test]
fn deadline_bounds_the_sliver_bitvector_walk() {
    deep(|| {
        let make = |k: usize| -> Vec<ExtBoolTerm> {
            (0..k)
                .map(|i| {
                    let mut t = ext_var(&format!("a{i}"), 8);
                    for _ in 0..1000 {
                        t = ExtBvTerm::Op(Box::new(ExtOp::Not(t)));
                    }
                    ExtBoolTerm::Eq(t, ext_var(&format!("b{i}"), 8))
                })
                .collect()
        };
        let (q, unbounded) = sized("sliver bitvector walk", 64, PHASE_FLOOR, make, |q| {
            eliminate_unbounded(q)
        });
        assert_phase_bounded("sliver bitvector walk", unbounded, |mut c| {
            eliminate(&q, &mut c)
        });
    });
}

/// The array-congruence loop (one tick per pair of reads): `k` reads of
/// `k` distinct arrays, so the reads² / 2 pair scan is the work and each
/// pair is skipped (different arrays) after its tick. At 8 192 reads the
/// pair scan is about 90 % of the elimination (debug build); at 4 096 the
/// walk before it is large enough to hold the deadline.
// rivet: verifies VER-102
#[test]
fn deadline_bounds_the_array_congruence_loop() {
    deep(|| {
        let make = |k: usize| -> Vec<ExtBoolTerm> {
            (0..k)
                .map(|i| {
                    let read = ExtBvTerm::Select {
                        array: Box::new(ArrayTerm::Var {
                            name: format!("m{i}"),
                        }),
                        index: Box::new(ext_var(&format!("r{i}"), 32)),
                    };
                    ExtBoolTerm::Eq(read, ext_var(&format!("v{i}"), 8))
                })
                .collect()
        };
        let (q, unbounded) = sized("array congruence", 8192, PHASE_FLOOR, make, |q| {
            eliminate_unbounded(q)
        });
        assert_phase_bounded("array congruence", unbounded, |mut c| eliminate(&q, &mut c));
    });
}

/// The call-congruence loop (one tick per pair of call sites): `k` calls
/// of `k` distinct pure functions, skipped pairwise after the tick.
// rivet: verifies VER-102
#[test]
fn deadline_bounds_the_call_congruence_loop() {
    deep(|| {
        let make = |k: usize| -> Vec<ExtBoolTerm> {
            (0..k)
                .map(|i| {
                    let call = ExtBvTerm::PureCall {
                        name: format!("f{i}"),
                        args: vec![ext_var(&format!("p{i}"), 8)],
                        sort: Sort::new(8),
                    };
                    ExtBoolTerm::Eq(call, ext_var(&format!("v{i}"), 8))
                })
                .collect()
        };
        let (q, unbounded) = sized("call congruence", 8192, PHASE_FLOOR, make, |q| {
            eliminate_unbounded(q)
        });
        assert_phase_bounded("call congruence", unbounded, |mut c| eliminate(&q, &mut c));
    });
}

/// `k` clauses of 64 negative literals over 8 variables: loading sorts and
/// de-duplicates every clause, the dominant work of a solve that then
/// decides every variable false without a conflict.
fn wide_negative_cnf(k: usize) -> crate::cnf::CnfFormula {
    let mut x = 0x2545_F491_4F6C_DD1Du64;
    let clauses = (0..k)
        .map(|_| {
            (0..64)
                .map(|_| {
                    x ^= x << 13;
                    x ^= x >> 7;
                    x ^= x << 17;
                    -(1 + (x % 8) as i32)
                })
                .collect()
        })
        .collect();
    crate::cnf::CnfFormula {
        num_vars: 8,
        clauses,
    }
}

/// The SAT solver's clause load (one tick per clause): the deadline lands
/// in the load, which is most of the solve.
// rivet: verifies VER-102
#[test]
fn deadline_bounds_the_sat_clause_load() {
    use crate::sat::SatSolver;
    let far = || Instant::now() + Duration::from_secs(3600);
    let (f, unbounded) = sized("sat load", 16_384, PHASE_FLOOR, wide_negative_cnf, |f| {
        assert!(SatSolver::new().solve_with_deadline(f, far()).is_some());
    });
    let deadline = unbounded / 4;
    let bound = unbounded * 3 / 5;
    let took = quietest(|| {
        let r = SatSolver::new().solve_with_deadline(&f, Instant::now() + deadline);
        assert!(r.is_none(), "sat load: the deadline must stop the solve");
    });
    assert!(
        took <= bound,
        "sat load: took {took:?} under a {deadline:?} deadline (bound {bound:?}; unbounded {unbounded:?})"
    );
}

/// The SAT solver's first clause scan (one tick per clause): under a
/// deadline already passed the solve stops within the first stride of
/// clauses, long before the scan of the whole formula would end.
// rivet: verifies VER-102
#[test]
fn deadline_bounds_the_sat_clause_scan() {
    use crate::sat::SatSolver;
    let scan = |f: &crate::cnf::CnfFormula| {
        let mut m = 0u32;
        for c in &f.clauses {
            for l in c {
                m = m.max(l.unsigned_abs());
            }
        }
        std::hint::black_box(m);
    };
    let (f, scanning) = sized(
        "sat scan",
        16_384,
        Duration::from_millis(60),
        wide_negative_cnf,
        scan,
    );
    let mut took = Duration::MAX;
    for _ in 0..3 {
        let start = Instant::now();
        let r = SatSolver::new().solve_with_deadline(&f, start);
        took = took.min(start.elapsed());
        assert!(
            r.is_none(),
            "sat scan: a passed deadline must stop the solve"
        );
    }
    assert!(
        took <= scanning / 4,
        "sat scan: a passed deadline took {took:?}; the scan alone takes {scanning:?}"
    );
}

// ── #393: the same charges, checked without timing ─────────────────────
//
// The tests above compare wall-clock times, so a busy machine can fail them
// and a generous bound can hide a missing charge. These count clock reads:
// a phase must charge at least the work its input is known to cost, and a
// deadline passed at any read must stop it at that read.

/// `run` must charge at least `work` units, and must stop at exactly the
/// read at which the deadline has passed. `largest` is the largest single
/// charge: a read forgets what was charged beyond [`STRIDE`], so one read
/// can stand for up to that much more.
fn assert_charged(what: &str, work: u64, largest: u64, run: impl Fn(Clock) -> bool) {
    let far = || Clock::until(Instant::now() + Duration::from_secs(3600));
    let before = reads::count();
    assert!(!run(far()), "{what}: an hour must be enough");
    let total = reads::count() - before;
    assert!(
        work >= 8 * STRIDE,
        "{what}: {work} units are too few to tell"
    );
    let covered = (total + 1) * (STRIDE + largest);
    assert!(
        covered >= work,
        "{what}: {total} clock reads cover at most {covered} units, the work is {work}"
    );
    for k in [1, total / 2, total] {
        let before = reads::count();
        assert!(
            reads::expiring_at(k, || run(far())),
            "{what}: a deadline passed at read {k} of {total} must stop it"
        );
        assert_eq!(reads::count() - before, k, "{what}: it stops at read {k}");
    }
}

/// The sizes of all bitvector subterms of `t`, summed: what sort-checking
/// each of them costs.
fn sum_sizes(t: &BoolTerm) -> u64 {
    fn bv(t: &BvTerm) -> (u64, u64) {
        match t {
            BvTerm::Add(a, b) => {
                let ((na, sa), (nb, sb)) = (bv(a), bv(b));
                (na + nb + 1, sa + sb + na + nb + 1)
            }
            BvTerm::Extract { arg, .. } => {
                let (n, s) = bv(arg);
                (n + 1, s + n + 1)
            }
            _ => (1, 1),
        }
    }
    match t {
        BoolTerm::Ne(a, b) => bv(a).1 + bv(b).1,
        _ => unreachable!("the probe is a disequality"),
    }
}

/// Ordering the operands of an add chain formats every prefix of it, so the
/// pass costs about the sum of the prefix sizes: `n^2 / 8` for `n` nodes.
// rivet: verifies VER-102
#[test]
fn canonicalization_is_charged() {
    deep(|| {
        let n = 2048;
        let q = one_assertion(n, BvTerm::Add);
        assert_charged("canonicalization", (n * n / 16) as u64, 1, |mut c| {
            crate::canon::canonicalize_bool_until(&q, &mut c).is_err()
        });
    });
}

// rivet: verifies VER-102
#[test]
fn the_dag_walk_is_charged() {
    deep(|| {
        let q = one_assertion(2048, BvTerm::Add);
        assert_charged("dag walk", sum_sizes(&q), 1024, |mut c| {
            let mut b = crate::dag::DagBuilder::new(true);
            matches!(b.assert_root_until(&q, &mut c), Err(Ok(_)))
        });
    });
}

/// Each level is charged its operand's sort check and the term it builds,
/// each at least the operand's size: without either charge the reads cover
/// half the work. One chain per arm of the rewrite (unary, binary).
// rivet: verifies VER-102
#[test]
fn the_derived_op_rewrite_is_charged() {
    deep(|| {
        let var = |i: usize| BvTerm::Var {
            name: format!("x{i}"),
            sort: Sort::new(8),
        };
        let (levels, wide) = (64, 1024);
        type Arm = fn(Box<BvTerm>, Box<BvTerm>) -> BvTerm;
        let arms: [(&str, Arm); 2] = [
            ("unary rewrite", |a, _| BvTerm::Neg(a)),
            ("binary rewrite", BvTerm::Rotl),
        ];
        for (what, op) in arms {
            let mut a = (1..wide).fold(var(0), |a, i| BvTerm::Add(Box::new(a), Box::new(var(i))));
            let size = 2 * wide - 1;
            for _ in 0..levels {
                a = op(Box::new(a), Box::new(var(0)));
            }
            let q = BoolTerm::Ult(Box::new(a), Box::new(var(0)));
            // The largest single charge is the last level's term.
            let largest = (size + 8 * levels) as u64;
            let before = reads::count();
            let mut clock = Clock::until(Instant::now() + Duration::from_secs(3600));
            assert!(crate::lowering::expand_bool_until(&q, &mut clock).is_ok());
            let total = reads::count() - before;
            // A read stands for at most STRIDE + largest units; both charges
            // together are 2 * size a level, one alone (with the growth of
            // the chain) stays below 1.25 * size.
            assert!(
                total * (STRIDE + largest) >= (levels * size * 2) as u64
                    && total * STRIDE >= (levels * size * 5 / 4) as u64,
                "{what}: {total} reads for {levels} levels of {size} nodes"
            );
            assert_charged(what, (levels * size * 2) as u64, largest, |mut c| {
                matches!(
                    crate::lowering::expand_bool_until(&q, &mut c),
                    Err(crate::lowering::ExpandStop::Expired)
                )
            });
        }
    });
}

/// The elimination's four loops: deep boolean nodes, deep bitvector nodes,
/// pairs of reads of distinct arrays, pairs of calls of distinct functions.
// rivet: verifies VER-102
#[test]
fn the_sliver_elimination_is_charged() {
    deep(|| {
        let v = |n: &str, i: usize| ext_var(&format!("{n}{i}"), 8);
        let bools: Vec<_> = (0..64)
            .map(|i| {
                (0..1000).fold(ExtBoolTerm::Eq(v("a", i), v("b", i)), |t, _| {
                    ExtBoolTerm::Not(Box::new(t))
                })
            })
            .collect();
        assert_charged("sliver boolean walk", 64_000, 1, |mut c| {
            eliminate(&bools, &mut c)
        });
        let bvs: Vec<_> = (0..64)
            .map(|i| {
                let t = (0..1000).fold(v("a", i), |t, _| ExtBvTerm::Op(Box::new(ExtOp::Not(t))));
                ExtBoolTerm::Eq(t, v("b", i))
            })
            .collect();
        assert_charged("sliver bitvector walk", 64_000, 1, |mut c| {
            eliminate(&bvs, &mut c)
        });
        let k = 1024;
        let pairs = (k * (k - 1) / 2) as u64;
        let selects: Vec<_> = (0..k)
            .map(|i| {
                let read = ExtBvTerm::Select {
                    array: Box::new(ArrayTerm::Var {
                        name: format!("m{i}"),
                    }),
                    index: Box::new(ext_var(&format!("r{i}"), 32)),
                };
                ExtBoolTerm::Eq(read, v("v", i))
            })
            .collect();
        assert_charged("array congruence", pairs, 1, |mut c| {
            eliminate(&selects, &mut c)
        });
        let calls: Vec<_> = (0..k)
            .map(|i| {
                let call = ExtBvTerm::PureCall {
                    name: format!("f{i}"),
                    args: vec![v("p", i)],
                    sort: Sort::new(8),
                };
                ExtBoolTerm::Eq(call, v("v", i))
            })
            .collect();
        assert_charged("call congruence", pairs, 1, |mut c| {
            eliminate(&calls, &mut c)
        });
    });
}

/// The SAT solver scans every clause for its variables, then loads every
/// clause: one unit each, so `2k` for `k` clauses.
// rivet: verifies VER-102
#[test]
fn the_sat_clause_scan_and_load_are_charged() {
    let k = 65_536;
    let f = wide_negative_cnf(k);
    assert_charged("sat scan and load", 2 * k as u64, 1, |mut c| {
        crate::sat::SatSolver::new()
            .solve_with_clock(&f, &mut c)
            .is_none()
    });
}

/// Through the public call: wherever the deadline passes, the answer is
/// `Unknown`, and no clock read follows.
// rivet: verifies VER-102
#[test]
fn a_deadline_passed_at_any_read_is_unknown() {
    deep(|| {
        let mut add = Solver::new();
        add.assert(one_assertion(1024, BvTerm::Add));
        let mut concat = Solver::new();
        // `extract` keeps every level at width 1.
        concat.assert(one_assertion(1024, |a, b| BvTerm::Extract {
            hi: 0,
            lo: 0,
            arg: Box::new(BvTerm::Concat(a, b)),
        }));
        let queries = [
            ("add chain", add),
            ("concat chain", concat),
            ("mul chain", mul_chain(10)),
        ];
        for (what, s) in queries {
            let before = reads::count();
            assert!(matches!(
                s.check_with_deadline(3_600_000),
                CheckResult::Unsat(_)
            ));
            let total = reads::count() - before;
            assert!(total >= 8, "{what}: {total} reads are too few to tell");
            for k in (1..=total)
                .step_by((total as usize / 16).max(1))
                .chain([total])
            {
                let before = reads::count();
                let r = reads::expiring_at(k, || s.check_with_deadline(3_600_000));
                assert!(
                    matches!(r, CheckResult::Unknown),
                    "{what}: a deadline passed at read {k} of {total} must be Unknown"
                );
                assert_eq!(reads::count() - before, k, "{what}: stops at read {k}");
            }
        }
    });
}

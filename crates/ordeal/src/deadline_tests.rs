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

use crate::deadline::reads;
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
fn assert_bounded(what: &str, lowering: Duration, call: impl FnOnce(u64) -> CheckResult) {
    let (t, slack) = deadline_and_slack(lowering);
    assert!(
        lowering > Duration::from_millis(t),
        "{what}: the lowering alone ({lowering:?}) must exceed the deadline ({t} ms)"
    );
    let start = Instant::now();
    let result = call(t);
    let took = start.elapsed();
    assert!(
        matches!(result, CheckResult::Unknown),
        "{what}: an expired deadline must be Unknown, got {result:?}"
    );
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
    let start = Instant::now();
    let solver = Solver::from_sliver(&q).expect("in the sliver");
    assert!(
        solver.lower_clauses() > 1_000_000,
        "the query must be large"
    );
    let lowering = start.elapsed();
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
    let start = Instant::now();
    assert!(s.lower_clauses() > 100_000, "the query must be large");
    let lowering = start.elapsed();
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

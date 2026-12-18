//! Issue #374 (TR-103): shared-term (DAG) input for the core and the
//! sliver.
//!
//! The acceptance test of the issue: a term whose TREE expansion is
//! exponential in its DAG size is decided — certified `Unsat`, gated
//! `Sat` — with an input size and a lowering time that follow the DAG.
//! Sizes are asserted exactly or by ratio between the smallest and the
//! largest `n` (deterministic); times by the time per unit of size, with
//! a generous factor (6) between the smallest and the largest `n`, so a
//! slow machine cannot fail the test but a quadratic pass (a factor of 16
//! over the range) or a tree walk (astronomical) does.

use crate::deadline::reads;
use crate::deadline_tests::quietest;
use crate::query::{SliverCheckResult, TermCheckResult};
use crate::shared::{ArrayId, BoolId, BvId, DagError, TermDag};
use crate::sliver::{ArrayTerm, ExtBoolTerm, ExtBvTerm, ExtOp};
use crate::solver::{CheckResult, Solver};
use crate::term::{BoolTerm, BvTerm, Sort};
use std::time::{Duration, Instant};

/// The fastest of three runs of `f` (and its last result).
fn fastest<T>(mut f: impl FnMut() -> T) -> (Duration, T) {
    let mut best = Duration::MAX;
    let mut out = None;
    for _ in 0..3 {
        let start = Instant::now();
        let r = f();
        best = best.min(start.elapsed());
        out = Some(r);
    }
    (best, out.expect("three runs"))
}

/// Per-unit cost must not grow by more than `factor` from the smallest to
/// the largest point: linear growth keeps it flat (it usually falls, as
/// the fixed overhead amortizes), quadratic growth multiplies it by the
/// size ratio.
fn assert_linear_time(what: &str, points: &[(usize, Duration)], factor: f64) {
    let per = |(size, t): &(usize, Duration)| t.as_secs_f64() / *size as f64;
    let (first, last) = (points.first().unwrap(), points.last().unwrap());
    let growth = per(last) / per(first);
    assert!(
        growth <= factor,
        "{what}: time per unit grew {growth:.2}x from size {} to {} (bound {factor}x): {points:?}",
        first.0,
        last.0
    );
}

// ── The core: x_{i+1} = x_i * x_i + x_i ─────────────────────────────────

/// `x_{i+1} = x_i * x_i + x_i` for `n` levels at width `w`, each level
/// referencing the one below three times: a DAG of 2n + 1 nodes whose tree
/// has 2 * 3^n - 1.
fn poly_chain(dag: &mut TermDag, n: usize, w: u32) -> (BvId, BvId) {
    let x0 = dag.var("x0", w);
    let mut x = x0;
    for _ in 0..n {
        let sq = dag.bvmul(x, x);
        x = dag.bvadd(sq, x);
    }
    (x0, x)
}

/// The chain's value at `x0`.
fn poly_value(x0: u128, n: usize, w: u32) -> u128 {
    let m = (1u128 << w) - 1;
    let mut x = x0 & m;
    for _ in 0..n {
        x = (x.wrapping_mul(x).wrapping_add(x)) & m;
    }
    x
}

/// `x(x + 1)` is even, so bit 0 of `x_n` is 0 for every `x0` and `n >= 1`:
/// asserting it is 1 is unsatisfiable.
fn poly_unsat(n: usize, w: u32) -> (TermDag, BoolId) {
    let mut dag = TermDag::new();
    let (_, xn) = poly_chain(&mut dag, n, w);
    let bit = dag.extract(0, 0, xn);
    let one = dag.constant(1, 1);
    let root = dag.eq(bit, one);
    (dag, root)
}

/// `x_n = value(3)`: satisfiable (by `x0 = 3`, among others).
fn poly_sat(n: usize, w: u32) -> (TermDag, BoolId) {
    let mut dag = TermDag::new();
    let (_, xn) = poly_chain(&mut dag, n, w);
    let c = dag.constant(poly_value(3, n, w), w);
    let root = dag.eq(xn, c);
    (dag, root)
}

/// The Box tree the same chain is on main.
fn poly_tree(n: usize, w: u32) -> BvTerm {
    let mut x = BvTerm::Var {
        name: "x0".into(),
        sort: Sort::new(w),
    };
    for _ in 0..n {
        let sq = BvTerm::Mul(Box::new(x.clone()), Box::new(x.clone()));
        x = BvTerm::Add(Box::new(sq), Box::new(x));
    }
    x
}

/// The core acceptance leg: the chain is decided — certified `Unsat`, a
/// `Sat` model the gate confirmed — with the input, the gate's term and
/// the CNF exactly linear in `n` and the lowering time linear too, while
/// the tree it means has 3^n nodes.
// rivet: verifies VER-104
#[test]
fn core_dag_is_decided_in_linear_size_and_time() {
    const W: u32 = 8;
    let ns = [16usize, 32, 64, 128, 256];
    let mut times = Vec::new();
    let mut checks = Vec::new();
    let mut rows = Vec::new();
    for &n in &ns {
        let (dag, root) = poly_unsat(n, W);
        // The input: 2n + 4 nodes (x0, n products, n sums, the extract, the
        // constant, the equation); the tree: 2 * 3^n + 2.
        assert_eq!(dag.len(), 2 * n + 4, "n = {n}: the DAG is 2n + 4 nodes");
        let tree = dag.tree_size(root);
        assert!(
            tree > 3u128.saturating_pow(n.min(80) as u32),
            "n = {n}: the tree must be exponential, got {tree}"
        );
        let (t, (solver, clauses)) = fastest(|| {
            let s = Solver::from_dag(&dag, &[root]).expect("a valid DAG");
            let c = s.lower_clauses();
            (s, c)
        });
        let sizes = solver.shared_sizes().expect("a DAG solver");
        assert_eq!(
            sizes.term_nodes,
            dag.len(),
            "the gate's term is the DAG, node for node"
        );
        // The whole call, the trusted gate included (certified Unsat).
        let (tc, r) = fastest(|| Solver::check_dag(&dag, &[root]));
        assert!(matches!(r, CheckResult::Unsat(_)), "n = {n}: Unsat");
        times.push((dag.len(), t));
        checks.push((dag.len(), tc));
        rows.push((n, dag.len(), tree, clauses, t, tc));
    }
    // The CNF: linear in n (an 8-bit multiplier and adder per level).
    let (first, last) = (rows.first().unwrap(), rows.last().unwrap());
    let ratio = last.3 as f64 / first.3 as f64;
    let n_ratio = last.0 as f64 / first.0 as f64;
    assert!(
        ratio <= n_ratio * 1.25,
        "the CNF grew {ratio:.1}x for {n_ratio}x levels: {rows:?}"
    );
    assert_linear_time("core DAG from_dag + lowering", &times, 6.0);
    assert_linear_time("core DAG check (gate included)", &checks, 6.0);
    eprintln!("| n | DAG nodes | tree nodes | CNF clauses | from_dag + lower | check |");
    for (n, d, tree, c, t, tc) in &rows {
        eprintln!("| {n} | {d} | {tree} | {c} | {t:?} | {tc:?} |");
    }

    // The verdicts, at n = 64 (a tree of ~1.7e30 nodes): certified Unsat
    // through the term gate, and Sat with the gate's model.
    let (dag, root) = poly_unsat(64, W);
    let solver = Solver::from_dag(&dag, &[root]).expect("a valid DAG");
    match solver.check_with_term() {
        TermCheckResult::Unsat(cert) => {
            assert!(cert.term.shared, "a DAG term is tagged ordeal-term/v2");
            assert_eq!(cert.term.nodes.len(), dag.len());
            cert.recheck().expect("the certificate re-checks");
        }
        other => panic!("bit 0 of x(x+1) is never 1: expected Unsat, got {other:?}"),
    }
    let (dag, root) = poly_sat(64, W);
    match Solver::check_dag(&dag, &[root]) {
        CheckResult::Sat(model) => {
            let x0 = model
                .assignments
                .iter()
                .find(|(n, _)| n == "x0")
                .map(|(_, v)| *v)
                .expect("x0 is bound");
            assert_eq!(
                poly_value(x0, 64, W),
                poly_value(3, 64, W),
                "the model must satisfy the query"
            );
        }
        other => panic!("x_64 = value(3) is satisfiable, got {other:?}"),
    }
}

/// On main the same query is a Box tree of 2 * 3^n + 2 nodes (39 368 at
/// n = 9), and the tree path's cost grows by ~3x per level — the DAG path
/// decides the same question, with the same verdict.
// rivet: verifies VER-104
#[test]
fn core_tree_input_matches_the_dag_and_is_exponential() {
    const W: u32 = 8;
    let n = 9;
    let (dag, root) = poly_unsat(n, W);
    assert_eq!(dag.tree_size(root), 2 * 3u128.pow(n as u32) + 2);
    let tree = BoolTerm::Eq(
        Box::new(BvTerm::Extract {
            hi: 0,
            lo: 0,
            arg: Box::new(poly_tree(n, W)),
        }),
        Box::new(BvTerm::Const {
            value: 1,
            sort: Sort::new(1),
        }),
    );
    let mut s = Solver::new();
    s.assert(tree);
    match (s.check(), Solver::check_dag(&dag, &[root])) {
        (CheckResult::Unsat(a), CheckResult::Unsat(b)) => {
            a.recheck().expect("tree certificate");
            b.recheck().expect("DAG certificate");
        }
        other => panic!("both inputs must be certified Unsat: {other:?}"),
    }
}

// ── The sliver: a chain of n stores, each read back ─────────────────────

/// The issue's shape: a chain of `n` stores whose every value is read
/// back from the memory below it, so each level references the one below
/// twice (as the chain and inside the stored value) — a DAG of 4n + 4
/// nodes (4n + 7 with the assertion) whose tree has more than 2^n:
///
///   v_0 = mem[B];  m_{k+1} = store(m_k, k, v_k + 1);  v_{k+1} = m_{k+1}[k]
///
/// so `v_n = mem[B] + n`. Returns `(dag, v_n, v_0)`.
fn read_back_chain(n: usize) -> (TermDag, BvId, BvId) {
    let mut dag = TermDag::new();
    let mut mem: ArrayId = dag.array("mem");
    let base = dag.constant(0x1000_0000, 32);
    let v0 = dag.select(mem, base);
    let one = dag.constant(1, 8);
    let mut v = v0;
    for k in 0..n {
        let addr = dag.constant(k as u128, 32);
        let next = dag.bvadd(v, one);
        mem = dag.store(mem, addr, next);
        v = dag.select(mem, addr);
    }
    (dag, v, v0)
}

/// `v_n != v_0 + n`: unsatisfiable.
fn read_back_unsat(n: usize) -> (TermDag, BoolId) {
    let (mut dag, vn, v0) = read_back_chain(n);
    let k = dag.constant(n as u128, 8);
    let expect = dag.bvadd(v0, k);
    let root = dag.ne(vn, expect);
    (dag, root)
}

/// `v_n = 7`: satisfiable, by `mem[B] = 7 - n`.
fn read_back_sat(n: usize) -> (TermDag, BoolId) {
    let (mut dag, vn, _) = read_back_chain(n);
    let seven = dag.constant(7, 8);
    let root = dag.eq(vn, seven);
    (dag, root)
}

/// The sliver acceptance leg: the read-back chain is decided — certified
/// `Unsat` through the trusted sliver check, `Sat` with the pulled-back
/// array model — while its tree is exponential. The input, the gate's
/// core term and the CNF are linear in n; the kernel's extended format
/// lists each `select`'s store chain in its side table, which here is
/// n(n + 1) entries (the selects read memories of 1 … n levels), and the
/// time is linear in the DAG plus that table.
// rivet: verifies VER-104
#[test]
fn sliver_dag_is_decided_without_the_tree() {
    let ns = [8usize, 16, 32, 64, 128];
    let mut times = Vec::new();
    let mut checks = Vec::new();
    let mut rows = Vec::new();
    for &n in &ns {
        let (dag, root) = read_back_unsat(n);
        assert_eq!(dag.len(), 4 * n + 7, "n = {n}: the DAG is 4n + 7 nodes");
        let tree = dag.tree_size(root);
        assert!(
            tree >= 2u128.saturating_pow(n.min(100) as u32),
            "n = {n}: the tree must be exponential, got {tree}"
        );
        let (t, (solver, clauses)) = fastest(|| {
            let s = Solver::from_dag(&dag, &[root]).expect("a valid DAG");
            let c = s.lower_clauses();
            (s, c)
        });
        assert!(solver.is_sliver());
        let sizes = solver.shared_sizes().expect("a DAG solver");
        // One extended node per bitvector / boolean node (the n + 1 array
        // nodes have none), and the side table: two entries per store
        // level under each of the n + 1 selects.
        assert_eq!(sizes.ext_nodes, dag.len() - (n + 1));
        assert_eq!(sizes.side, n * (n + 1), "the kernel's chain format");
        // The whole call, the trusted sliver check included.
        let (tc, r) = fastest(|| Solver::check_dag(&dag, &[root]));
        assert!(matches!(r, CheckResult::Unsat(_)), "n = {n}: Unsat");
        times.push((dag.len(), t));
        checks.push((dag.len() + sizes.side, tc));
        rows.push((n, dag.len(), tree, sizes, clauses, t, tc));
    }
    let (first, last) = (rows.first().unwrap(), rows.last().unwrap());
    let n_ratio = (last.0 / first.0) as f64;
    for (what, a, b) in [
        ("the core term", first.3.term_nodes, last.3.term_nodes),
        ("the CNF", first.4, last.4),
    ] {
        let ratio = b as f64 / a as f64;
        assert!(
            ratio <= n_ratio * 1.25,
            "{what} grew {ratio:.1}x for {n_ratio}x levels: {rows:?}"
        );
    }
    // The lowering is linear in the DAG; the whole call, whose trusted
    // sliver check walks every select's listed chain, in the DAG plus the
    // side table.
    assert_linear_time("sliver DAG from_dag + lowering", &times, 6.0);
    assert_linear_time("sliver DAG check (gate included)", &checks, 6.0);
    eprintln!(
        "| n | DAG nodes | tree nodes | ext side | core term | CNF clauses | from_dag + lower | check |"
    );
    for (n, d, tree, s, c, t, tc) in &rows {
        eprintln!(
            "| {n} | {d} | {tree} | {} | {} | {c} | {t:?} | {tc:?} |",
            s.side, s.term_nodes
        );
    }

    // The verdicts at n = 64 (a tree of more than 2^64 nodes).
    let (dag, root) = read_back_unsat(64);
    let solver = Solver::from_dag(&dag, &[root]).expect("a valid DAG");
    match solver.check_sliver_with_term() {
        SliverCheckResult::Unsat(cert) => cert.recheck().expect("the certificate re-checks"),
        other => panic!("v_n = v_0 + n always: expected Unsat, got {other:?}"),
    }
    let (dag, root) = read_back_sat(64);
    let solver = Solver::from_dag(&dag, &[root]).expect("a valid DAG");
    match solver.check_sliver_with_term() {
        SliverCheckResult::Sat(cert) => {
            cert.recheck().expect("the model re-checks");
            let byte = cert.model.arrays["mem"][&0x1000_0000];
            assert_eq!(byte, 7u8.wrapping_sub(64), "mem[B] = 7 - n");
        }
        other => panic!("v_n = 7 is satisfiable, got {other:?}"),
    }
}

/// `Box::new`, short.
fn bx<T>(t: T) -> Box<T> {
    Box::new(t)
}

/// The read-back chain `v_n != v_0 + n` built directly as `sliver.rs`
/// trees, without a `TermDag`: what the same query is on main, and an
/// oracle independent of the DAG builder.
fn read_back_tree(n: usize) -> ExtBoolTerm {
    let c = |v: u128, w: u32| {
        ExtBvTerm::Core(BvTerm::Const {
            value: v,
            sort: Sort::new(w),
        })
    };
    let mut mem = ArrayTerm::Var { name: "mem".into() };
    let v0 = ExtBvTerm::Select {
        array: bx(mem.clone()),
        index: bx(c(0x1000_0000, 32)),
    };
    let mut v = v0.clone();
    for k in 0..n {
        let next = ExtBvTerm::Op(bx(ExtOp::Add(v, c(1, 8))));
        mem = ArrayTerm::Store {
            array: bx(mem),
            index: bx(c(k as u128, 32)),
            value: bx(next),
        };
        v = ExtBvTerm::Select {
            array: bx(mem.clone()),
            index: bx(c(k as u128, 32)),
        };
    }
    ExtBoolTerm::Ne(v, ExtBvTerm::Op(bx(ExtOp::Add(v0, c(n as u128, 8)))))
}

/// On main the read-back chain is an `ArrayTerm` tree: building it alone
/// doubles per level. At a small n both inputs decide the same verdict
/// (the tree built independently of the DAG builder).
// rivet: verifies VER-104
#[test]
fn sliver_tree_input_matches_the_dag() {
    let n = 8;
    let (dag, root) = read_back_unsat(n);
    let tree = read_back_tree(n);
    match (
        Solver::check_sliver(&[tree]),
        Solver::check_dag(&dag, &[root]),
    ) {
        (CheckResult::Unsat(a), CheckResult::Unsat(b)) => {
            a.recheck().expect("tree certificate");
            b.recheck().expect("DAG certificate");
        }
        other => panic!("both inputs must be certified Unsat: {other:?}"),
    }
}

/// The numbers the CHANGELOG records: the Box-tree path on main against
/// the DAG path, per n, for both acceptance queries.
///
///   cargo test -p ordeal --release --lib shared_tests::tree_vs_dag_measurement -- --ignored --nocapture
#[test]
#[ignore = "measurement, not a check: prints the #374 tree-vs-DAG table"]
fn tree_vs_dag_measurement() {
    eprintln!("core x_(i+1) = x_i * x_i + x_i, width 8, bit 0 = 1 (Unsat)");
    eprintln!("| n | DAG nodes | tree nodes | tree check | DAG check |");
    for n in [4usize, 6, 8, 10, 11, 12, 16, 32, 64, 128] {
        let (dag, root) = poly_unsat(n, 8);
        let (td, rd) = fastest(|| Solver::check_dag(&dag, &[root]));
        assert!(matches!(rd, CheckResult::Unsat(_)));
        let tree_t = if n <= 12 {
            let tree = BoolTerm::Eq(
                Box::new(BvTerm::Extract {
                    hi: 0,
                    lo: 0,
                    arg: Box::new(poly_tree(n, 8)),
                }),
                Box::new(BvTerm::Const {
                    value: 1,
                    sort: Sort::new(1),
                }),
            );
            let start = Instant::now();
            let mut s = Solver::new();
            s.assert(tree);
            assert!(matches!(s.check(), CheckResult::Unsat(_)));
            format!("{:?}", start.elapsed())
        } else {
            "infeasible".into()
        };
        eprintln!(
            "| {n} | {} | {} | {tree_t} | {td:?} |",
            dag.len(),
            dag.tree_size(root)
        );
    }
    eprintln!("sliver read-back chain, v_n != v_0 + n (Unsat)");
    eprintln!("| n | DAG nodes | tree nodes | tree check | DAG check |");
    for n in [4usize, 8, 10, 12, 14, 16, 18, 32, 64, 128, 256] {
        let (dag, root) = read_back_unsat(n);
        let (td, rd) = fastest(|| Solver::check_dag(&dag, &[root]));
        assert!(matches!(rd, CheckResult::Unsat(_)));
        let tree_t = if n <= 18 {
            let tree = read_back_tree(n);
            let start = Instant::now();
            assert!(matches!(
                Solver::check_sliver(&[tree]),
                CheckResult::Unsat(_)
            ));
            format!("{:?}", start.elapsed())
        } else {
            "infeasible".into()
        };
        eprintln!(
            "| {n} | {} | {} | {tree_t} | {td:?} |",
            dag.len(),
            dag.tree_size(root)
        );
    }
}

// ── Equivalence: a DAG means its tree expansion ─────────────────────────
//
// The oracle is INDEPENDENT of the DAG builder: one random recipe is
// interpreted twice, once through the public `TermDag` constructors and
// once straight into `term.rs` / `sliver.rs` trees (`Box` constructors, no
// `shared.rs` code). A builder bug — operands swapped, a store dropped —
// is then on one side only. (Before review it was circular: the trees came
// from the DAG itself, so a swapped-operand builder passed.)

/// A tiny xorshift, seeded: the cases are the same on every run.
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
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// A bitvector of the recipe, built both ways.
type Twin = (BvId, BvTerm);

fn tvar(name: &str, w: u32) -> BvTerm {
    BvTerm::Var {
        name: name.into(),
        sort: Sort::new(w),
    }
}

fn tconst(value: u128, w: u32) -> BvTerm {
    BvTerm::Const {
        value,
        sort: Sort::new(w),
    }
}

/// A random closed recipe over three 4-bit variables: each step an
/// operator over EARLIER values (reused at random, so the DAG shares
/// subterms), then two roots. Returns the DAG, its roots and the trees.
fn random_core(rng: &mut Rng) -> (TermDag, Vec<BoolId>, Vec<BoolTerm>) {
    let mut dag = TermDag::new();
    let k0 = rng.next() as u128 & 0xf;
    let mut bvs: Vec<Twin> = vec![
        (dag.var("x", 4), tvar("x", 4)),
        (dag.var("y", 4), tvar("y", 4)),
        (dag.var("z", 4), tvar("z", 4)),
        (dag.constant(k0, 4), tconst(k0, 4)),
    ];
    let mut bools: Vec<(BoolId, BoolTerm)> = Vec::new();
    for _ in 0..10 {
        let (a, ta) = bvs[rng.below(bvs.len())].clone();
        let (b, tb) = bvs[rng.below(bvs.len())].clone();
        let (ta, tb) = (bx(ta), bx(tb));
        let t: Twin = match rng.below(22) {
            0 => (dag.bvadd(a, b), BvTerm::Add(ta, tb)),
            1 => (dag.bvsub(a, b), BvTerm::Sub(ta, tb)),
            2 => (dag.bvmul(a, b), BvTerm::Mul(ta, tb)),
            3 => (dag.bvudiv(a, b), BvTerm::Udiv(ta, tb)),
            4 => (dag.bvurem(a, b), BvTerm::Urem(ta, tb)),
            5 => (dag.bvand(a, b), BvTerm::And(ta, tb)),
            6 => (dag.bvor(a, b), BvTerm::Or(ta, tb)),
            7 => (dag.bvxor(a, b), BvTerm::Xor(ta, tb)),
            8 => (dag.bvshl(a, b), BvTerm::Shl(ta, tb)),
            9 => (dag.bvashr(a, b), BvTerm::Ashr(ta, tb)),
            10 => (dag.bvneg(a), BvTerm::Neg(ta)),
            11 => {
                let lo = dag.extract(1, 0, a);
                let hi = dag.extract(3, 2, b);
                let t = BvTerm::Concat(
                    bx(BvTerm::Extract {
                        hi: 3,
                        lo: 2,
                        arg: tb,
                    }),
                    bx(BvTerm::Extract {
                        hi: 1,
                        lo: 0,
                        arg: ta,
                    }),
                );
                (dag.concat(hi, lo), t)
            }
            12 => {
                let c = dag.bvult(a, b);
                let tc = BoolTerm::Ult(ta.clone(), tb.clone());
                bools.push((c, tc.clone()));
                let t = BvTerm::Ite {
                    cond: bx(tc),
                    then_: ta,
                    else_: tb,
                };
                (dag.ite(c, a, b), t)
            }
            13 => (dag.bvlshr(a, b), BvTerm::Lshr(ta, tb)),
            14 => (dag.bvrotr(a, b), BvTerm::Rotr(ta, tb)),
            15 => (dag.bvrotl(a, b), BvTerm::Rotl(ta, tb)),
            16 => (dag.bvsdiv(a, b), BvTerm::Sdiv(ta, tb)),
            17 => (dag.bvsrem(a, b), BvTerm::Srem(ta, tb)),
            18 => (dag.bvnot(a), BvTerm::Not(ta)),
            19 => {
                let s = dag.extract(2, 1, a);
                let t = BvTerm::ZeroExt {
                    by: 2,
                    arg: bx(BvTerm::Extract {
                        hi: 2,
                        lo: 1,
                        arg: ta,
                    }),
                };
                (dag.zero_ext(2, s), t)
            }
            20 => {
                // A constant-only subterm: canonicalization folds it.
                let k = rng.next() as u128 & 0xf;
                let kd = dag.constant(k, 4);
                let (c, tc) = bvs[3].clone();
                (dag.bvmul(kd, c), BvTerm::Mul(bx(tconst(k, 4)), bx(tc)))
            }
            _ => {
                let s = dag.extract(2, 0, a);
                let t = BvTerm::SignExt {
                    by: 1,
                    arg: bx(BvTerm::Extract {
                        hi: 2,
                        lo: 0,
                        arg: ta,
                    }),
                };
                (dag.sign_ext(1, s), t)
            }
        };
        bvs.push(t);
    }
    let (mut roots, mut trees) = (Vec::new(), Vec::new());
    for _ in 0..2 {
        let (a, ta) = bvs[bvs.len() - 1 - rng.below(4)].clone();
        let (b, tb) = bvs[rng.below(bvs.len())].clone();
        let (ta, tb) = (bx(ta), bx(tb));
        let (r, t) = match rng.below(7) {
            0 => (dag.eq(a, b), BoolTerm::Eq(ta, tb)),
            1 => (dag.ne(a, b), BoolTerm::Ne(ta, tb)),
            2 => (dag.bvule(a, b), BoolTerm::Ule(ta, tb)),
            3 => (dag.bvsgt(a, b), BoolTerm::Sgt(ta, tb)),
            4 => {
                let c = dag.bvslt(a, b);
                let tc = BoolTerm::Slt(ta, tb);
                match bools.last().cloned() {
                    Some((d, td)) => (dag.or(c, d), BoolTerm::Or(bx(tc), bx(td))),
                    None => (dag.not(c), BoolTerm::Not(bx(tc))),
                }
            }
            5 => {
                let c = dag.bvuge(a, b);
                let d = dag.ne(b, a);
                let t = BoolTerm::And(
                    bx(BoolTerm::Uge(ta.clone(), tb.clone())),
                    bx(BoolTerm::Ne(tb, ta)),
                );
                (dag.and(c, d), t)
            }
            _ => (dag.bvsge(a, b), BoolTerm::Sge(ta, tb)),
        };
        roots.push(r);
        trees.push(t);
    }
    (dag, roots, trees)
}

/// A random sliver recipe: stores at constant and symbolic BV32 indices
/// over one base array, values that are earlier reads, calls or sums (so
/// chains nest and calls take reads), and roots comparing reads; built
/// through `TermDag` and, separately, as `ArrayTerm` / `ExtBvTerm` trees.
fn random_sliver(rng: &mut Rng) -> (TermDag, Vec<BoolId>, Vec<ExtBoolTerm>) {
    let core = ExtBvTerm::Core;
    let mut dag = TermDag::new();
    let idx: Vec<(BvId, ExtBvTerm)> = vec![
        (dag.constant(0, 32), core(tconst(0, 32))),
        (dag.constant(1, 32), core(tconst(1, 32))),
        (dag.var("i", 32), core(tvar("i", 32))),
        (dag.var("j", 32), core(tvar("j", 32))),
    ];
    let mut vals: Vec<(BvId, ExtBvTerm)> = vec![
        (dag.var("a", 8), core(tvar("a", 8))),
        (dag.var("b", 8), core(tvar("b", 8))),
        (dag.constant(5, 8), core(tconst(5, 8))),
    ];
    let mut mems: Vec<(ArrayId, ArrayTerm)> =
        vec![(dag.array("m"), ArrayTerm::Var { name: "m".into() })];
    for _ in 0..6 {
        let (m, tm) = mems[rng.below(mems.len())].clone();
        let (i, ti) = idx[rng.below(idx.len())].clone();
        let (x, tx) = vals[rng.below(vals.len())].clone();
        let (y, ty) = vals[rng.below(vals.len())].clone();
        match rng.below(6) {
            0 => {
                let t = ArrayTerm::Store {
                    array: bx(tm),
                    index: bx(ti),
                    value: bx(tx),
                };
                mems.push((dag.store(m, i, x), t));
            }
            1 => {
                let t = ExtBvTerm::Select {
                    array: bx(tm),
                    index: bx(ti),
                };
                vals.push((dag.select(m, i), t));
            }
            // Uninterpreted calls: `f` of one byte, `g` of a byte and an
            // index (shared arguments make congruent pairs).
            2 => {
                let t = ExtBvTerm::PureCall {
                    name: "f".into(),
                    args: vec![tx],
                    sort: Sort::new(8),
                };
                vals.push((dag.pure_call("f", &[x], 8), t));
            }
            3 => {
                let r = dag.pure_call("g", &[x, i], 16);
                let t = ExtBvTerm::Op(bx(ExtOp::Extract {
                    hi: 7,
                    lo: 0,
                    arg: ExtBvTerm::PureCall {
                        name: "g".into(),
                        args: vec![tx, ti],
                        sort: Sort::new(16),
                    },
                }));
                vals.push((dag.extract(7, 0, r), t));
            }
            4 => vals.push((dag.bvsub(x, y), ExtBvTerm::Op(bx(ExtOp::Sub(tx, ty))))),
            _ => vals.push((dag.bvadd(x, y), ExtBvTerm::Op(bx(ExtOp::Add(tx, ty))))),
        }
    }
    let (mut roots, mut trees) = (Vec::new(), Vec::new());
    for _ in 0..2 {
        let (m, tm) = mems[rng.below(mems.len())].clone();
        let (i, ti) = idx[rng.below(idx.len())].clone();
        let (o, to) = vals[rng.below(vals.len())].clone();
        let r = dag.select(m, i);
        let tr = ExtBvTerm::Select {
            array: bx(tm),
            index: bx(ti),
        };
        if rng.below(2) == 0 {
            roots.push(dag.eq(r, o));
            trees.push(ExtBoolTerm::Eq(tr, to));
        } else {
            roots.push(dag.ne(r, o));
            trees.push(ExtBoolTerm::Ne(tr, to));
        }
    }
    (dag, roots, trees)
}

fn kind(r: &CheckResult) -> &'static str {
    match r {
        CheckResult::Unsat(_) => "unsat",
        CheckResult::Sat(_) => "sat",
        CheckResult::Unknown => "unknown",
    }
}

/// How many times the default case count to run (`ORDEAL_DAG_CASES`).
fn case_factor() -> usize {
    std::env::var("ORDEAL_DAG_CASES")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1)
}

/// For seeded random closed recipes, the DAG built through `TermDag` and
/// the tree built independently from `term.rs` get the same verdict,
/// neither is `Unknown`, every `Unsat` certificate re-checks, and the DAG
/// model satisfies the independent tree.
// rivet: verifies VER-104
#[test]
fn a_core_dag_and_its_independent_tree_get_the_same_verdict() {
    let mut rng = Rng(0x374_0374_0374);
    let mut tally = [0usize; 2];
    for case in 0..150 * case_factor() {
        let (dag, roots, trees) = random_core(&mut rng);
        let mut s = Solver::new();
        for t in &trees {
            s.assert(t.clone());
        }
        let (a, b) = (s.check(), Solver::check_dag(&dag, &roots));
        assert_eq!(
            kind(&a),
            kind(&b),
            "core case {case}: tree {a:?} vs DAG {b:?}"
        );
        match b {
            CheckResult::Unsat(cert) => {
                cert.recheck().expect("certificate");
                tally[0] += 1;
            }
            CheckResult::Sat(model) => {
                // A variable the model does not bind is one the query does
                // not depend on (folded away): any value will do.
                let mut env: crate::eval::Env = model.assignments.into_iter().collect();
                for v in ["x", "y", "z"] {
                    env.entry(v.into()).or_insert(0);
                }
                for t in &trees {
                    assert_eq!(
                        crate::eval::eval_bool(t, &env),
                        Ok(true),
                        "core case {case}: the DAG model must satisfy the tree"
                    );
                }
                tally[1] += 1;
            }
            CheckResult::Unknown => panic!("core case {case}: Unknown"),
        }
    }
    assert!(
        tally[0] > 10 && tally[1] > 10,
        "both verdicts exercised: {tally:?}"
    );
}

/// The sliver twin: random recipes over stores, selects and calls, the
/// trees built as `ArrayTerm` / `ExtBvTerm` directly; same verdict, every
/// `Unsat` re-checks, and the pulled-back DAG model satisfies the trees.
// rivet: verifies VER-104
#[test]
fn a_sliver_dag_and_its_independent_tree_get_the_same_verdict() {
    let mut rng = Rng(0x0374_5117_e400);
    let mut tally = [0usize; 2];
    for case in 0..150 * case_factor() {
        let (dag, roots, trees) = random_sliver(&mut rng);
        let (a, b) = (
            Solver::check_sliver(&trees),
            Solver::check_dag(&dag, &roots),
        );
        assert_eq!(
            kind(&a),
            kind(&b),
            "sliver case {case}: tree {a:?} vs DAG {b:?}"
        );
        let solver = Solver::from_dag(&dag, &roots).expect("valid");
        match solver.check_sliver_with_term() {
            SliverCheckResult::Unsat(cert) => {
                cert.recheck().expect("certificate");
                tally[0] += 1;
            }
            SliverCheckResult::Sat(cert) => {
                cert.recheck().expect("model");
                let mut model = cert.model.clone();
                for v in ["i", "j", "a", "b"] {
                    model.env.entry(v.into()).or_insert(0);
                }
                for t in &trees {
                    assert_eq!(
                        crate::sliver::eval_ext_bool(t, &model),
                        Ok(true),
                        "sliver case {case}: the pulled-back model must satisfy the tree"
                    );
                }
                tally[1] += 1;
            }
            SliverCheckResult::Unknown => panic!("sliver case {case}: Unknown"),
        }
    }
    assert!(
        tally[0] > 5 && tally[1] > 5,
        "both verdicts exercised: {tally:?}"
    );
}

// ── The deadline bounds the DAG path ────────────────────────────────────

/// Run `call` under a deadline of a quarter of `lowering` (the unbounded
/// extraction + lowering, measured here): it must answer `Unknown` within
/// the deadline plus max(lowering / 2, 100 ms), having read the clock —
/// the #375 bound, on the DAG path.
fn assert_bounded(what: &str, lowering: Duration, mut call: impl FnMut(u64) -> CheckResult) {
    let t = (lowering.as_millis() as u64 / 4).max(1);
    let slack = (lowering / 2).max(Duration::from_millis(100));
    assert!(
        lowering > Duration::from_millis(t),
        "{what}: the lowering alone ({lowering:?}) must exceed the deadline ({t} ms)"
    );
    // As `deadline_tests::assert_bounded`: the shortest of three runs, each
    // Unknown unless it was decided within the deadline (#393).
    let took = quietest(|| {
        let before = reads::count();
        let start = Instant::now();
        let result = call(t);
        let took = start.elapsed();
        assert!(
            matches!(result, CheckResult::Unknown) || took <= Duration::from_millis(t),
            "{what}: decided {took:?} into a {t} ms deadline, must be Unknown: {}",
            kind(&result)
        );
        assert!(reads::count() > before, "{what}: the clock must be read");
    });
    let bound = Duration::from_millis(t) + slack;
    assert!(
        took <= bound,
        "{what}: the call took {took:?} under a {t} ms deadline (bound {bound:?}; \
         lowering alone {lowering:?})"
    );
}

/// A bounded DAG call whose tree is astronomically large and whose
/// lowering alone takes longer than the deadline answers `Unknown` within
/// the deadline plus the stated slack: the clock is charged per DAG node
/// (extraction, the copy, the sliver elimination, canonicalization) and
/// then per gate and clause as on every path, so the call never walks the
/// tree. A generous deadline and a conflict budget decide as the
/// unbounded call does.
// rivet: verifies VER-104
#[test]
fn a_short_deadline_bounds_a_dag_query() {
    // Core: 150 levels of 32-bit x * x + x — a tree of ~2 * 3^150 nodes.
    let mut dag = TermDag::new();
    let (_, xn) = poly_chain(&mut dag, 150, 32);
    let zero = dag.constant(0, 32);
    let root = dag.ne(xn, zero);
    let lowering = quietest(|| {
        let s = Solver::from_dag(&dag, &[root]).expect("valid");
        assert!(s.lower_clauses() > 500_000, "the query must be large");
    });
    assert_bounded("core DAG", lowering, |t| {
        Solver::check_dag_with_deadline(&dag, &[root], t)
    });
    // Sliver: the read-back chain at n = 800 (a side table of 640 800).
    let (dag, root) = read_back_unsat(800);
    let lowering = quietest(|| {
        let s = Solver::from_dag(&dag, &[root]).expect("valid");
        s.lower_clauses();
    });
    assert_bounded("sliver DAG", lowering, |t| {
        Solver::check_dag_with_deadline(&dag, &[root], t)
    });
    // A generous deadline decides, as the unbounded call does.
    let (dag, root) = read_back_unsat(32);
    match Solver::check_dag_with_deadline(&dag, &[root], 600_000) {
        CheckResult::Unsat(cert) => cert.recheck().expect("certificate"),
        other => panic!("a generous deadline must decide, got {}", kind(&other)),
    }
    let (dag, root) = poly_sat(16, 8);
    assert!(matches!(
        Solver::check_dag_with_limit(&dag, &[root], 1_000_000),
        CheckResult::Sat(_)
    ));
}

// ── The input cannot mean anything but its expansion ────────────────────

/// A handle of another arena, an ill-sorted node, a name at two widths,
/// a bad array sort and an inconsistent call are refused — at
/// construction, and again when asserted — never silently aliased.
// rivet: verifies VER-104
#[test]
fn foreign_and_ill_sorted_handles_are_refused() {
    let mut a = TermDag::new();
    let mut b = TermDag::new();
    let xa = a.var("x", 8);
    let xb = b.var("x", 8);
    // Same index in both arenas: the arena id tells them apart.
    let mixed = a.eq(xa, xb);
    assert_eq!(a.error(), Some(&DagError::ForeignHandle));
    assert!(Solver::from_dag(&a, &[mixed]).is_err());
    let rb = b.eq(xb, xb);
    assert!(
        Solver::from_dag(&a, &[rb]).is_err(),
        "a root of another arena"
    );

    let mut d = TermDag::new();
    let x = d.var("x", 8);
    let y = d.var("y", 32);
    let bad = d.bvadd(x, y);
    assert!(matches!(d.error(), Some(DagError::Sort { op: "add", .. })));
    let above = d.bvnot(bad);
    let root = d.eq(above, above);
    assert!(
        Solver::from_dag(&d, &[root]).is_err(),
        "a failed node poisons its users"
    );
    // An unrelated root of the same arena is still fine.
    let ok = d.ne(x, x);
    assert!(matches!(
        Solver::check_dag(&d, &[ok]),
        CheckResult::Unsat(_)
    ));

    let mut d = TermDag::new();
    d.var("x", 8);
    d.var("x", 16);
    assert!(matches!(d.error(), Some(DagError::NameWidth { .. })));

    let mut d = TermDag::new();
    let m = d.array("m");
    let i8_ = d.var("i", 8);
    d.select(m, i8_);
    assert_eq!(d.error(), Some(&DagError::BadArraySort));

    let mut d = TermDag::new();
    let x = d.var("x", 8);
    let y = d.var("y", 16);
    d.pure_call("f", &[x], 8);
    d.pure_call("f", &[y], 8);
    assert!(matches!(d.error(), Some(DagError::InconsistentCall { .. })));

    // `assert` of an ill-sorted tree on a DAG solver: refused, diagnosed.
    let mut d = TermDag::new();
    let x = d.var("x", 8);
    let root = d.eq(x, x);
    let mut s = Solver::from_dag(&d, &[root]).expect("valid");
    s.assert(BoolTerm::Eq(
        Box::new(BvTerm::Var {
            name: "x".into(),
            sort: Sort::new(16),
        }),
        Box::new(BvTerm::Const {
            value: 0,
            sort: Sort::new(16),
        }),
    ));
    assert!(s.validate().is_err());
    assert!(matches!(s.check(), CheckResult::Unknown));
}

/// The gate is enforced on the DAG path: a corrupted term map (core) or
/// `ext` map (sliver) handed to the trusted crate turns a certified
/// verdict into `Unknown`.
// rivet: verifies VER-104
#[test]
fn the_trusted_gate_rejects_a_tampered_dag_certificate() {
    use crate::solver::tamper::{Tamper, arm};
    let (dag, root) = poly_unsat(8, 8);
    assert!(matches!(
        Solver::check_dag(&dag, &[root]),
        CheckResult::Unsat(_)
    ));
    {
        let _g = arm(Tamper::MapEntry);
        assert!(matches!(
            Solver::check_dag(&dag, &[root]),
            CheckResult::Unknown
        ));
    }
    let (dag, root) = read_back_unsat(6);
    assert!(matches!(
        Solver::check_dag(&dag, &[root]),
        CheckResult::Unsat(_)
    ));
    {
        let _g = arm(Tamper::ExtMap);
        assert!(matches!(
            Solver::check_dag(&dag, &[root]),
            CheckResult::Unknown
        ));
    }
}

/// A later `assert` on a DAG solver joins the DAG: the tree is imported
/// and the query prepared again.
// rivet: verifies VER-104
#[test]
fn assert_extends_a_dag_query() {
    let mut d = TermDag::new();
    let x = d.var("x", 8);
    let five = d.constant(5, 8);
    let root = d.bvugt(x, five);
    let mut s = Solver::from_dag(&d, &[root]).expect("valid");
    assert!(matches!(s.check(), CheckResult::Sat(_)));
    s.assert(BoolTerm::Ult(
        Box::new(BvTerm::Var {
            name: "x".into(),
            sort: Sort::new(8),
        }),
        Box::new(BvTerm::Const {
            value: 3,
            sort: Sort::new(8),
        }),
    ));
    assert_eq!(s.num_assertions(), 2);
    match s.check() {
        CheckResult::Unsat(cert) => cert.recheck().expect("certificate"),
        other => panic!("x > 5 and x < 3 is Unsat, got {}", kind(&other)),
    }
}

/// Review finding (#374): a refused `assert` on a DAG solver must make
/// every check `Unknown` — before the empty-query shortcut, which once
/// answered `Sat` for `from_dag(&dag, &[])` plus an ill-sorted assert.
// rivet: verifies VER-104
#[test]
fn a_refused_assert_on_a_dag_solver_is_unknown_everywhere() {
    let ill = || {
        BoolTerm::Eq(
            Box::new(BvTerm::Add(Box::new(tvar("p", 8)), Box::new(tvar("q", 16)))),
            Box::new(tconst(0, 8)),
        )
    };
    let all = |s: &Solver, what: &str| {
        assert!(s.validate().is_err(), "{what}: validate reports it");
        assert!(s.num_assertions() > 0, "{what}: the query is not empty");
        for (entry, r) in [
            ("check", s.check()),
            ("check_with_limit", s.check_with_limit(1_000_000)),
            ("check_with_deadline", s.check_with_deadline(600_000)),
        ] {
            assert!(
                matches!(r, CheckResult::Unknown),
                "{what}: {entry} must be Unknown, got {}",
                kind(&r)
            );
        }
        assert!(matches!(s.check_with_term(), TermCheckResult::Unknown));
        assert!(matches!(
            s.check_sliver_with_term(),
            SliverCheckResult::Unknown
        ));
        assert!(matches!(
            s.check_with_query(),
            crate::query::QueryCheckResult::Unknown
        ));
        assert!(matches!(
            s.check_with_witness(),
            crate::witness::WitnessCheckResult::Unknown
        ));
    };
    // (a) no roots, then an ill-sorted assert.
    let dag = TermDag::new();
    let mut s = Solver::from_dag(&dag, &[]).expect("valid");
    assert!(matches!(s.check(), CheckResult::Sat(_)), "empty is Sat");
    s.assert(ill());
    all(&s, "no roots");
    // (b) a satisfiable root, then an ill-sorted assert.
    let mut d = TermDag::new();
    let x = d.var("x", 8);
    let five = d.constant(5, 8);
    let root = d.bvugt(x, five);
    let mut s = Solver::from_dag(&d, &[root]).expect("valid");
    s.assert(ill());
    all(&s, "a root");
    // A refused assert followed by a well-sorted one stays refused.
    s.assert(BoolTerm::Eq(bx(tvar("x", 8)), bx(tconst(9, 8))));
    all(&s, "a root, refused then sorted");
    // (b') a sliver root, then an ill-sorted assert.
    let mut d = TermDag::new();
    let m = d.array("m");
    let i = d.var("i", 32);
    let r = d.select(m, i);
    let z = d.constant(0, 8);
    let root = d.eq(r, z);
    let mut s = Solver::from_dag(&d, &[root]).expect("valid");
    s.assert(ill());
    all(&s, "a sliver root");
    // A name at a second width is refused the same way.
    let mut s = Solver::from_dag(&TermDag::new(), &[]).expect("valid");
    s.assert(BoolTerm::Eq(bx(tvar("w", 8)), bx(tconst(0, 8))));
    s.assert(BoolTerm::Eq(bx(tvar("w", 16)), bx(tconst(0, 16))));
    all(&s, "a name at two widths");
    // The tree solvers keep their behaviour: an empty tree or sliver
    // solver plus an ill-sorted assert is Unknown too (audit).
    let mut s = Solver::new();
    s.assert(ill());
    assert!(matches!(s.check(), CheckResult::Unknown));
    let mut s = Solver::from_sliver(&[]).expect("empty sliver");
    s.assert(ill());
    assert!(matches!(s.check(), CheckResult::Unknown));
    assert!(matches!(
        s.check_with_deadline(600_000),
        CheckResult::Unknown
    ));
}

/// Review finding (#374): a clone is a new arena. After both copies grow,
/// a handle of one is refused by the other (`ForeignHandle`), never
/// aliased onto a different node; handles from before the clone belong to
/// the original only.
// rivet: verifies VER-104
#[test]
fn a_cloned_arena_refuses_the_other_copys_handles() {
    let mut a = TermDag::new();
    let x = a.var("x", 8);
    let mut b = a.clone();
    // Diverge: the same index now names different nodes in each copy.
    let ka = a.constant(1, 8);
    let kb = b.var("y", 8);
    assert_eq!(a.len(), b.len());
    let in_b = b.bvadd(ka, kb);
    assert_eq!(b.error(), Some(&DagError::ForeignHandle));
    let rb = b.eq(in_b, in_b);
    assert!(Solver::from_dag(&b, &[rb]).is_err());
    let mut a2 = a.clone();
    let _ = a2.bvadd(x, x);
    assert_eq!(
        a2.error(),
        Some(&DagError::ForeignHandle),
        "a pre-clone handle belongs to the original only"
    );
    let r = a.eq(kb, ka);
    assert_eq!(a.error(), Some(&DagError::ForeignHandle));
    assert!(Solver::from_dag(&a, &[r]).is_err());
    // A root of one copy is refused by the other.
    let mut c = TermDag::new();
    let cx = c.var("x", 8);
    let root = c.ne(cx, cx);
    let mut d = c.clone();
    assert!(Solver::from_dag(&d, &[root]).is_err());
    assert!(matches!(
        Solver::check_dag(&c, &[root]),
        CheckResult::Unsat(_)
    ));
    let dx = d.var("x", 8);
    let droot = d.ne(dx, dx);
    assert!(matches!(
        Solver::check_dag(&d, &[droot]),
        CheckResult::Unsat(_)
    ));
}

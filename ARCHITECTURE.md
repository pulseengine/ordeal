# Ordeal Architecture

How ordeal decides a QF_BV query — and, more importantly, why you should
believe the answer.

## Table of Contents

1. [Overview](#overview)
2. [The trust boundary](#the-trust-boundary)
3. [The pipeline](#the-pipeline)
4. [SAT backend choice](#sat-backend-choice)
5. [The array / UF sliver](#the-array--uf-sliver)
6. [The differential oracle safety net](#the-differential-oracle-safety-net)
7. [Crate layout](#crate-layout)

## Overview

Ordeal answers one question, one shot at a time: **is this conjunction of
QF_BV assertions satisfiable?** For loom and synth the assertion is almost
always the *negation of an equivalence* (`optimized != original`), so an
**UNSAT** verdict means "the transformation preserves semantics" and a **SAT**
verdict hands back a concrete **counterexample**.

The design constraint that shapes everything below is inherited from the rest
of PulseEngine: **we do not accept an answer we cannot check.** A general SMT
solver asks you to trust its entire (large, fast, evolving) implementation.
Ordeal does not.

## The trust boundary

Ordeal is a **certifying algorithm** (CompCert-style; the concrete blueprint is
Lean 4's `bv_decide`, OOPSLA 2025). The system splits cleanly in two:

```
  ┌───────────────────────────────────────────────┐
  │  UNTRUSTED                                      │
  │  term graph → bit-blast → AIG → CNF → SAT       │  ← big, fast, may have bugs
  │                                    │            │
  │                                    ▼            │
  │                              LRAT certificate   │
  └───────────────────────────────────┬────────────┘
                                       │
  ┌────────────────────────────────────▼───────────┐
  │  TRUSTED: ordeal-lrat                           │
  │  LRAT checker + proven lowering + query, term,  │  ← small; soundness proven
  │  sliver and tree checks  ──▶  verdict is sound  │    in Lean 4 (Aeneas model)
  └─────────────────────────────────────────────────┘
```

- The **SAT search is untrusted.** A bug in the CDCL search or the proof
  emitter can, at worst, cause ordeal to *fail to produce a valid
  certificate*. It cannot make the checker accept a wrong verdict *for the CNF
  it was given*.
- The **checker is proven, and so is everything the trusted crate stacks on
  it** (the lowering and the query, term, sliver and tree checks, next
  bullet). The checker replays the LRAT proof against the CNF and confirms
  the empty clause is derivable. Its soundness theorem is discharged in
  Lean 4, sorry-free and CI-gated (see below).
- The **query-to-CNF translation was trusted but not proven** until #192: the
  checker certified the CNF, not the query, so a bug in the front ends,
  rewriting, bit-blasting, AIG construction or Tseitin encoding yielded a
  *certified* wrong answer — #182 was exactly that. #192 closed it stage by
  stage: the proven lowering (`blast_kernel.rs`) and `check_query` (the DAG),
  `check_term_dag` (the term), `check_sliver_lowering` (arrays / UFs) and,
  since v0.34.0, `flatten_tree` (TR-073: the trees AS THE CALLER BUILT THEM,
  variables, arrays and functions by name) all live in the trusted crate and
  run on every path; what a trusted check rejects is `Unknown`. What
  stays trusted, on every path, unless the consumer checks the echo
  (next sentence): the SMT-LIB / Verus front ends, the 1:1 copy of the
  trees into the kernel's mirror type (`crates/ordeal/src/mirror.rs`,
  one `match` arm per constructor;
  for a shared-term DAG, the node-for-node copy in
  `crates/ordeal/src/shared.rs`), and the toolchain — Lean's kernel
  with its three standard axioms, the pinned Charon/Aeneas translation
  of the Rust source, and rustc. A consumer who checks an `unsat`
  bundle's certified echo against their own script (`ordeal echo-check`,
  `ordeal-cert/v5`) trusts, instead of the front ends and the mirror
  copy, the solver and parser that decide that comparison, the script
  `echo-check` writes, and the Lean model of SMT-LIB meaning the printer
  is proven against (`lean/EchoSpec.lean`). The defence for the first
  two is tests at every
  width and the Z3 differential; for the translation, the TR-035
  dual-mechanisation differential. See
  [docs/formal-verification.md](docs/formal-verification.md) for the exact
  scope (that sentence is single-sourced there and gated by
  `claims.yaml`).

### Verifying the checker: Aeneas → Lean

The checker is written in ordinary Rust and its soundness theorem — *if the
checker accepts a certificate for a CNF, that CNF is UNSAT* — is discharged in
**Lean 4** by translating the Rust to Lean via **[Aeneas](https://github.com/AeneasVerif/aeneas)**
(the "not lots of hand-math" path: Aeneas produces a faithful functional Lean
model of the Rust, and the proof is done against that model rather than a
hand-transcribed one). This is the **chosen** checker path.

The alternative — writing the checker directly in Lean, `bv_decide`-style
(OOPSLA 2025) — remains a documented fallback should the Aeneas translation of
some construct prove awkward. Either way the trusted core is a small Lean-proved
checker with **no build or link dependency on the untrusted solver.**

The Lean side builds with `elan` + `lake` (the required *Lean model +
soundness proof* CI job regenerates the Aeneas models from the Rust sources
before every proof build — see `docs/formal-verification.md`). `rules_lean`
exists only as a commented placeholder in `MODULE.bazel` and has never been
part of the build.

For a **SAT** verdict the "certificate" is the model itself: ordeal (and its
callers) can independently evaluate the assignment against the assertions to
confirm satisfiability — checking a model is trivial and total.

The soundness argument therefore reduces to: *the trusted crate's checks are
correct* — which is what the Lean theorems establish, over the Aeneas model
of that crate — plus the trusted base named above. Not "Z3 is correct", not
"the SAT search is correct": those are untrusted and can only fail to
produce a certificate.

## The pipeline

```
  BvTerm / BoolTerm        (crates/ordeal/src/term.rs — the closed fragment)
        │
        ▼
  ── bit-blast ──          each width-w bitvector op → w boolean gates
        │
        ▼
     AIG                   And-Inverter Graph: structural sharing, cheap
        │                  simplification (const-fold, strashing)
        ▼
  ── Tseitin CNF ──        AIG → equisatisfiable clause set (linear size)
        │
        ▼
      SAT                  ordeal's own pure-Rust CDCL core (all targets)
                           CaDiCaL = optional native accelerator/benchmark
        │
        ├── SAT  ─▶  decode assignment ─▶  Model (counterexample)
        │
        └── UNSAT ─▶  LRAT proof ─▶  verified checker ─▶  Certificate
```

1. **Term graph.** The query is a DAG of `BvTerm` / `BoolTerm` nodes (see
   `term.rs`). The fragment is closed and small on purpose — every node has one
   well-defined bit-blasting rule. Since v0.34.0 (TR-073) the trees are copied
   1:1 into the trusted crate's mirror type (`mirror.rs`) and flattened THERE
   (`ordeal_lrat::flatten_tree`, proven: `lean/TreeFlatten.lean`) into the
   node list every later trusted check is stated over; the solver's own DAG
   (`dag.rs`, canonicalized and hash-consed) is untrusted advice that
   `check_term_dag` relates back to that list.
2. **Bit-blast.** Each `w`-bit operation expands to a fixed boolean-gate
   pattern (ripple-carry adder for `bvadd`, barrel shifter for `bvshl`, etc.).
   Widths are 1 to 128, so the blow-up is bounded and predictable.
3. **AIG.** Gates land in an And-Inverter Graph, which gives structural sharing
   (common subexpressions collapse) and cheap local simplification before we
   ever hit the SAT solver.
4. **Tseitin CNF.** The AIG is converted to an equisatisfiable CNF in linear
   size by introducing one fresh variable per gate.
5. **SAT.** The CNF goes to the SAT backend.
6. **Result.** SAT → decode the satisfying assignment back into a `Model`.
   UNSAT → the solver emits an **LRAT** proof, which the **verified checker**
   validates before we hand back a `Certificate`.

The full pipeline is shipped: every stage above is implemented and the
closed fragment is decided end-to-end, each op having gained a proven
bit-blasting rule before it was enabled (the op-enablement gate in
`solver.rs`). `Solver::check` still returns `Unknown` when it cannot stand
behind an answer — which is sound because callers must treat `Unknown`
conservatively (never optimize on it).

## SAT backend choice

**We own the SAT core.** The primary engine on *every* target — including
`wasm32-wasip2` — is **ordeal's own pure-Rust CDCL solver**. This is a
deliberate full-control decision, not a fallback:

- **ordeal's own pure-Rust CDCL core — primary, all targets.** Because we write
  it, it is FFI-free (so it builds into the wasip2 component with no C
  toolchain), permissively licensed by construction, and emits **LRAT** in the
  exact format our verified checker consumes. The backend survey
  (`docs/research/smt-backend-survey.md`) found **no** off-the-shelf pure-Rust
  core that is simultaneously maintained, permissively licensed, and
  LRAT-emitting — varisat is stale (2019), splr is MPL-licensed and DRAT-only,
  CreuSAT is a verified *solver* (wrong shape for the untrusted-solver /
  verified-checker split). Owning the core is therefore the *only* path that
  satisfies wasip2 **and** certificate-checking together — and it is the moat.
- **CaDiCaL (C++ via FFI) — optional native accelerator / benchmark only.**
  Never load-bearing. It is `cfg`-gated off on wasm, and even on native it is an
  opt-in fast path plus the yardstick we benchmark our own core against. Same
  LRAT format ⇒ the same verified checker validates its output too.
- **varisat — a reference to study, not a dependency.** We mine its native-LRAT
  and proof-trimming implementation for ideas; we do not link it.

The backend is an implementation detail *below* the trust boundary. Whichever
core runs, the LRAT certificate is checked by the same verified checker, so the
choice changes performance, never soundness.

The **default build carries no external backend** — it is
zero-external-deps and wasip2-clean. The split is expressed in
`crates/ordeal/Cargo.toml`: the pure-Rust CDCL core lives in-tree
(`src/sat.rs`, no dependency line at all), while the only optional extras
are native-scoped and off by default — `cadical-sys` behind the `cadical`
accelerator feature and `z3` behind the `oracle` feature, both under
`[target.'cfg(not(target_family = "wasm"))'.dependencies]`.

## The wasm32-wasip2 target

`wasm32-wasip2` is a **first-class build target**, CI-gated and required:
loom compiles *itself* to a WebAssembly component and embeds ordeal to verify
its own optimizations in-process. If ordeal could not build as a wasip2
component, loom could not self-verify in that mode.

Two consequences drive the design:

1. **No FFI on the wasm path.** Our own pure-Rust core is the engine on every
   target, so the wasm path needs no C toolchain and no FFI; CaDiCaL (the
   optional native accelerator) is simply `cfg`-gated out.
2. **The default build stays wasip2-clean and zero-dep.** The in-tree CDCL
   core is the backend, so the default build declares no external
   dependencies; the enforced CI gate is
   `cargo build --target wasm32-wasip2 --release`.

The Component Model packaging is produced by the org's `rules_wasm_component`
Bazel rules (see the build section below); the plain buildability guarantee is
the cargo command above.

## The array / UF sliver

loom emits two things that pure bit-blasting cannot express:

- **Non-extensional arrays** `Array(BV32 → BV8)` with `select` / `store`
  (modeling linear memory). Requires read-over-write reasoning, handled by
  a preprocessing pass that eliminates the accesses rather than blasting an
  unbounded array.
- **Uninterpreted `pure_call`** with **congruence** (same arguments ⇒ same
  result). Requires congruence closure layered over the boolean core.

Both are **implemented** in `crates/ordeal/src/sliver.rs`
(`Solver::check_sliver`) as a separate `Ext*` term layer that is
preprocessed away — eager read-over-write elimination (including
**symbolic** BV32 indices, a sound reduction into the closed fragment) and
Ackermannization — into plain `BoolTerm` assertions before bit-blasting.
The core `term.rs` fragment stays closed: no array/UF op ever reaches the
AIG, so the "every op has a proven bit-blasting rule" invariant is preserved
by construction.

## The differential oracle safety net

Z3 is not in the trusted computing base and is not the engine. It has exactly
two jobs, both non-production, both behind the off-by-default `oracle` feature:

1. **Differential oracle.** In development and CI, a query can be sent to both
   ordeal and Z3; any disagreement is an ordeal bug to chase. This catches
   *incompleteness* (ordeal says `Unknown`/`Sat` where Z3 proves `Unsat`), and
   encoding bugs where ordeal says a certified `Unsat` but Z3 finds a model
   (#182). The LRAT checker catches neither: it certifies the CNF, not the
   query.
2. **Benchmark rival.** We measure ordeal's amortized per-op latency against
   the Z3 integration path (the win is integration overhead, not raw SAT
   speed).

The default build pulls in **no** `z3` dependency and has **zero** external
dependencies. Phase P4 (shipped) removed Z3 from the soundness argument
entirely — the verified checker stands alone.

## Crate layout

One workspace, **four crates** — the untrusted solver, the trusted checker,
and (since TR-075) the certificate types extracted from the solver plus the
standalone re-checker built from them. The separation *is* the trust
boundary: `ordeal-lrat` declares no dependencies at all (enforced by test)
and never depends on the solver; `ordeal-cert` and `ordeal-recheck` never
depend on the solver either (`scripts/recheck_closure.sh`, in the required
Test job), so an auditor re-checks a bundle without building ordeal.

| Path | Purpose |
|------|---------|
| `crates/ordeal-lrat/` | **THE TRUSTED COMPONENT** — the dependency-free LRAT checker (`kernel.rs` is the string-free proven core; soundness discharged in Lean 4) and, since #192 phase 4, the proven lowering (`blast_kernel.rs`, a `#[path]` submodule of `kernel.rs`: one Aeneas translation unit) plus `check_query`, the query-level re-check an `ordeal-cert/v2` bundle is verified with (`lean/QueryCheck.lean`); `check_term_dag` (phase 7, `lean/TermCheck.lean`); the sliver check `sliver_kernel.rs` (TR-072, `lean/SliverCheck.lean`); and the proven flattener `term_kernel.rs` (TR-073, `lean/TreeFlatten.lean`: the kernel's own tree type, `flatten_tree`, `project_core`, the by-name model binding `check_tree_model` / `_ext`). |
| `crates/ordeal-cert/` | The certificate data types and their re-checks (TR-075, moved verbatim out of `ordeal`, which re-exports every item at its old path): `Certificate` / `Model`, the SAT witness, `QueryDag` / `QueryTerm` / `SliverBlock` and the `*Certificate::recheck` methods that call the trusted `ordeal_lrat` checks, the in-tree SHA-256, and — behind its `json` feature — the `ordeal-cert/v1`..`v4` bundle emitters and hash-verifying readers. Depends on `ordeal-lrat` only (plus serde with `json`); untrusted glue, like the solver side of the boundary. |
| `crates/ordeal-recheck/` | The standalone `ordeal-recheck` binary (TR-075): reads a bundle's declared format and verdict, decodes it with the `ordeal-cert` reader and runs that format's full recheck; exit 0 iff every bundle is accepted. Built from `ordeal-cert` (`json`) alone — no solver in its closure — natively and as a wasm32-wasip2 component. |
| `crates/ordeal/src/mirror.rs` | The one remaining trusted step of the term direction (TR-073): the 1:1 copy of a `BoolTerm` / `ExtBoolTerm` into the kernel's tree (`of_bools`, `of_ext_bools` — one `match` arm per constructor, names as bytes) and its inverse (`to_bool`, `to_ext_bool`; a bijection, tested), plus the kernel's tables read back as the bundle's `vars` / `arrays` / `funcs`. |
| `crates/ordeal/src/shared.rs` | Shared-term (DAG) input (#374, TR-103): `TermDag`, an append-only arena with typed handles; the trusted node-for-node copy of a DAG into the kernel's node lists (the DAG twin of `mirror.rs`), and the untrusted, memoized sliver elimination and canonicalization, each linear in the DAG. |
| `crates/ordeal/src/term.rs` | The closed QF_BV fragment (loom #246 op set). |
| `crates/ordeal/src/solver.rs` | One-shot `check-sat` interface; result / certificate / model types. |
| `crates/ordeal/src/blast_kernel.rs` | The solver's view of THE lowering (one implementation; #192 phases 2–4): a re-export of `ordeal_lrat::blast_kernel` — the blast rules, the term-DAG encoder (`encode`), the folding + hashing pass (`compact`) and the Tseitin encoder (`tseitin`) the solver runs, proven in Lean (`Kernel.lean` / `Blaster*.lean`) — plus the solver-side differential and gate-identity tests. |
| `crates/ordeal/src/query.rs` | The certificate-carried query (#192 phase 4): re-exports `ordeal_cert::query` (`QueryDag`, `QueryCertificate` with the trusted `recheck()` through `ordeal_lrat::check_query`, and their v3/v4 successors) and keeps the solver side — the `*CheckResult` verdict types and `QueryTermFlatten` (the constructors that flatten the caller's trees). Always compiled; the bundle JSON lives in `ordeal-cert`'s `cert_bundle.rs`. |
| `crates/ordeal/src/dag.rs` | The term DAG the proven encoder consumes (#192 phase 3): the hash-consed builder from assertions and the untrusted hints `compact` checks (`fold_hints`: structural hashing plus, since v0.38.0, the request for the kernel's mux fold, #314; `strash_hints`: the v0.37.0 lowering); `dag::flatten`, the untrusted twin of the kernel's `flatten_tree` (the differential over every corpus since TR-073). |
| `crates/ordeal/src/blast/` | The phase-2 per-rule bridge (`mod.rs`: run a rule on a reference arena, replay it into `aig::Aig` through `Aig::and`) — since phase 3 a test harness, not the production path: one-line per-op-family entry points for the evaluator differentials (`arith`, `bitwise`, `muldiv`, `shift`, `structural` — no rule bodies) + the Kani proof harnesses (`proofs.rs`). |
| `crates/ordeal/src/aig.rs` | And-Inverter Graph with structural sharing, const-folding and the mux fold (the gate-identity reference for `blast_kernel::compact`; test path since #192 phase 3). |
| `crates/ordeal/src/cnf.rs` | Tseitin CNF encoding (the clause-for-clause reference for `blast_kernel::tseitin`; test path since #192 phase 3). |
| `crates/ordeal/src/sat.rs` | The in-tree pure-Rust CDCL core (primary engine, all targets; LRAT trace). |
| `crates/ordeal/src/sat_cadical.rs` | Optional CaDiCaL accelerator (`cadical` feature; never load-bearing). |
| `crates/ordeal/src/lrat.rs` | LRAT proof formatting from the CDCL trace. |
| `crates/ordeal/src/canon.rs` | Semantics-preserving canonicalization pass. |
| `crates/ordeal/src/eval.rs` | Concrete evaluator (model self-check, reference semantics). |
| `crates/ordeal/src/sliver.rs` | The array/UF sliver (symbolic-index read-over-write + Ackermannization). |
| `crates/ordeal/src/trap.rs` | WASM trap conditions as QF_BV predicates; trap-preservation VCs. |
| `crates/ordeal/src/layout.rs` | Little-endian byte split/reassembly for layout-equivalence queries. |
| `crates/ordeal/src/lowering.rs` | The formerly derived ops (`bvnot bvneg bvrotl bvsdiv bvsrem`): constructors of the `BvTerm` variants (proven DAG nodes since #192 phase 5, lowered as nodes on every path since v0.28.0) and the core-fragment rewrite `expand_*`, kept only for the differential tests that compare the old rewrite against the proven nodes. |
| `crates/ordeal/src/smtlib.rs` | Minimal SMT-LIB2 QF_BV front end (the `check` subcommand). |
| `crates/ordeal/src/verus.rs` | Verus `by (bit_vector)` obligation extraction (the `verus` subcommand). |
| `crates/ordeal/src/cert_bundle.rs` | `ordeal-cert/v1`..`v4` bundle serialization (`cert-bundle` feature = `ordeal-cert/json`): a re-export of `ordeal_cert::cert_bundle`, plus the solver-driven bundle tests. |
| `crates/ordeal/src/bmc_corpus.rs` | BMC-shaped benchmark corpus (doc-hidden). |
| `crates/ordeal/src/oracle.rs` | Z3 differential oracle (behind the `oracle` feature). |
| `crates/ordeal/src/lib.rs` | Public API surface and re-exports. |
| `crates/ordeal/src/main.rs` | CLI entry point. |

## Build

Ordeal builds two ways, both from the same cargo workspace:

- **Cargo** — `cargo build` / `cargo test` (native), and
  `cargo build --target wasm32-wasip2 --release` for the component target. This
  is the source of truth and what the CI gates enforce.
- **Bazel** (org convention, mirrors synth) — `rules_rust` builds the crate
  and `rules_wasm_component` packages the wasip2 component. (`rules_lean`
  remains a commented placeholder in `MODULE.bazel`; the Lean proofs build
  with `elan` + `lake` in the required Lean CI job, not with Bazel.)

  | File | Purpose |
  |------|---------|
  | `MODULE.bazel` | Deps: `rules_rust`, `rules_wasm_component` (pinned to the pulseengine fork), commented `rules_lean` placeholder. Crates resolved from `Cargo.lock` via `crate_universe`. The `rules_rust` toolchain is exact Rust 1.100.0 with every archive's sha256 pinned, the same compiler the workflows name. |
  | `.bazelrc` | Native build configs. The wasm32-wasip2 component is built by cargo, not Bazel (#136, #340). |
  | `.bazelversion` | Bazel 7.4.1 (lockstep with synth). |
  | `BUILD.bazel` | Root: exported files + docs filegroup. |
  | `crates/ordeal/BUILD.bazel` | `rust_library` + `rust_binary` + `rust_test`; commented `rust_wasm_component` (activates once a WIT world exists). |

  The Bazel job in CI builds and tests with `--lockfile_mode=error` against the
  committed `MODULE.bazel.lock`; `Bazel build` is a required check (owner decision
  2026-11-21). The wasip2 component that ships is still built by the cargo
  command above.

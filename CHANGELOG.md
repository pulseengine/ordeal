# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Tests

- The deadline charges are checked by counting clock reads instead of timing
  them (#393): each phase must charge the work its input costs, and a
  deadline that has passed at any read stops the call at that read. These
  tests run in the required Test job and give the same answer on a busy
  machine. The timing tests keep their bounds and their single run, but
  measure the thread's CPU time instead of wall time, so being preempted no
  longer fails them. CPU time cannot see waiting, such as memory swapping.

### Documentation

- `Solver::check_with_deadline` states that large multiplications overrun
  the deadline by seconds (#394). v0.39.0 documented at most 230 ms.

## [0.39.3] - 2026-12-25

v0.39.2 was tagged but never released; use v0.39.3.

**`ordeal check` could give a wrong answer, `unsat` or `sat`, because it
read an SMT-LIB script differently from the standard.** A wrong `unsat`
came with a certificate. The text reader did not end a word at a quote or a
bar. In `(set-info :k")(assert (= #b0 #b1))(set-info :j")` the middle
command is part of a string; the reader ran it. The other way round, it
could take a real `assert` for part of a string and leave it out. The
certificate is for the query as the reader understood it, so re-checking it
does not find the mistake.

You are affected if you give ordeal SMT-LIB text (`ordeal check`,
`ordeal verus`, `ordeal::smtlib`) and

- you use v0.37.0 to v0.39.1, and in the text a `"` or `|` directly follows
  another word; or
- you use v0.4.1 to v0.36.1, and the text has a string with a bracket, a
  semicolon or a bar in it. These versions did not know strings at all. The
  entry for v0.37.0 below says only that such scripts were refused; that was
  incomplete.

Programs that build queries with the Rust types are not affected.

What to do: update, and run the check again for text you did not write or
print yourself. `ordeal check FILE --cert-out OUT --echo` stores the query
as ordeal read it, to compare with the file.

Falsification: this release is wrong if ordeal reads an SMT-LIB script as
a different list of commands than the standard's rules for words give.

### Fixed

- `ordeal verus` picks the obligation out of a log command by command, with
  the same rules as `ordeal check`. It went line by line, so a block inside
  a string, a quoted symbol or after `(exit)` counted as one (a wrong
  `unsat`), and an `assert` on the same line as a `set-option` was dropped (a
  wrong `sat`). A log that is not well-formed SMT-LIB is now refused.
- A word ends at the first character that cannot be part of one (SMT-LIB
  2.6, section 3.1), so also at `"` and `|`.
- An `ite` whose condition compares two different widths, and an extension
  by nearly 2^32 bits, are sort errors and the answer is `Unknown`. The
  first panicked, the second asked for gigabytes of memory. A `TermDag`
  refused both before.

### Changed

- The text reader refuses, with a parse error, characters SMT-LIB does not
  have outside strings, quoted symbols and comments (for example a
  no-break space, a form feed or an apostrophe), and a carriage return
  inside a comment that is not part of a line end. Before, some of these
  were read as white space or as part of a word.
- It also refuses words SMT-LIB does not have (`#` that does not start a
  `#x...` or `#b...` literal, `:` inside a word) and `check-sat`,
  `set-info`, `set-option`, `set-logic`, `get-info`, `get-model`,
  `get-value` and `exit` with arguments SMT-LIB does not give them. They were
  read past, and Z3 reads some of them differently: `#|` starts a comment
  there, and arguments of `check-sat` are assumptions.
- `ordeal verus` refuses a log whose prelude gives a name of the bit-vector
  block another meaning, and prints "obligation NOT proved (its bit-vector
  block has a counterexample)" instead of "does NOT hold": assertions of the
  log before the block are not used, as before.

## [0.39.1] - 2026-12-23

**Check results that came from joined Verus logs again: `ordeal verus` read
only one obligation in a log and could report success although another one
was false.** All versions from v0.12.0 to v0.39.0 are affected. Verus
0.2026.02.15 writes one file per obligation, so only logs that somebody
joined can hold more than one. The rest of this release is CI only. The
crates' API is unchanged.

Falsification: this release is wrong if `ordeal verus` exits 0 for a file
that holds a by(bit_vector) obligation that is false, or if it refuses a
log that Verus wrote with a single obligation.

### Fixed

- Check results that came from joined Verus logs again: `ordeal verus` and
  `verus::extract` read only one obligation in a log, so a false one
  next to it was not reported (since v0.12.0). A log with more than one
  obligation is now refused, with exit code 1. Verus 0.2026.02.15 writes one
  file per obligation; its logs are read as before.

### Security

- CI and the release workflow run the wasm component checks on wasmtime
  51.0.2 instead of 51.0.0, which is affected by RUSTSEC-2026-0691, -0692
  and -0693. No ordeal crate, binary or component contains wasmtime; if you
  run the components yourself, use a patched wasmtime (48.0.12, 50.0.5 or
  51.0.2).

## [0.39.0] - 2026-12-17

Two features for loom, which takes ordeal from crates.io: shared-term
(DAG) input, so a query that reuses its subterms is decided in time and
size linear in the DAG rather than its tree expansion, and a check
deadline that bounds the whole call (array elimination, canonicalization,
lowering, bit-blasting, Tseitin, clause loading and search), including
the work inside one large assertion (#387). Both are additive; existing
calls and every verdict and certificate are unchanged. The no-WASI entry
point (#357, TR-100) moved to v0.40.0.

Falsification: this release is wrong if `check_with_deadline(d)` or
`check_sliver_with_deadline(d)` returns later than `d` plus the slack
documented on those functions for any input, if it returns Sat or Unsat
where the unbounded call returns the other, or if a `TermDag` query gets
a different verdict from its tree expansion.

### Added

- **Shared-term (DAG) input for the core and the sliver (#374, TR-103,
  VER-104).** `BvTerm`, `BoolTerm` and `ArrayTerm` hold children by `Box`,
  so a subterm used twice is copied twice. A query whose levels reuse the
  level below is exponential in its depth, like loom's store chains whose
  stored values are loads from the memory below. New, additive:
  `ordeal::TermDag`, an append-only arena whose constructors take and
  return typed handles (`BvId`, `BoolId`, `ArrayId`). It offers the closed
  op set plus `array` / `store` / `select` / `pure_call` and adds no
  operation. Handles point only backwards, so there are no cycles and no
  mutation. A handle of another arena, or of a node whose construction
  failed a sort check, is refused (`DagError`). Entry points:
  `Solver::from_dag`, `check_dag`, `check_dag_with_deadline` and
  `check_dag_with_limit`. A DAG means exactly its tree expansion and is
  decided under the same gate. Every pass is memoized by node and linear
  in the DAG: extraction, the copy into the kernel's node lists, sliver
  elimination, canonicalization, bit-blasting and the term map the gate
  re-checks. The whole-call deadline (#375) is charged per DAG node.
  Measured (release, macOS arm64, certified `Unsat` including the
  trusted re-check, tree column = the same query as Box trees):

  | query | n | DAG nodes | tree nodes | tree input | DAG input |
  |---|---|---|---|---|---|
  | core `x_(i+1) = x_i*x_i + x_i`, 8-bit | 8 | 20 | 13 124 | 23.3 ms | 0.44 ms |
  | | 12 | 28 | 1 062 884 | 3.29 s | 0.61 ms |
  | | 64 | 132 | 6.9e30 | infeasible | 2.97 ms |
  | | 128 | 260 | > 2^127 | infeasible | 5.91 ms |
  | sliver read-back store chain | 8 | 39 | 1 794 | 1.37 ms | 1.02 ms |
  | | 14 | 63 | 114 690 | 19.3 ms | 3.33 ms |
  | | 64 | 263 | 1.3e20 | infeasible | 34.8 ms |
  | | 256 | 1 031 | > 2^127 | infeasible | 116 ms |

  In the debug test, the core lowering grows 2.3 ms → 36 ms and its CNF
  7 970 → 121 730 clauses for n = 16 → 256, exactly in proportion. The
  sliver lowering grows 0.35 ms → 4.6 ms for n = 8 → 128, with the core
  term at 22 → 262 nodes. Two costs are the sliver's own and do not
  shrink with sharing. The kernel's extended format lists each `select`'s
  store chain, n(n + 1) = 16 512 side entries at n = 128. Congruence
  relates every pair of reads of one array. The whole sliver call at
  n = 128 (debug, 750 ms) is two thirds SAT search and one third trusted
  re-check. **The trusted base gains one piece:** for DAG input, the
  node-for-node copy of the arena into the kernel's node lists
  (`crates/ordeal/src/shared.rs`) takes the place of the mirror copy of
  trees. Its oracle is independent of the DAG builder: 150 core and 150
  sliver seeded random recipes per run are each built twice, through
  `TermDag` and directly as `term.rs` / `sliver.rs` trees, and must get
  the same verdict with the DAG model satisfying the tree. Two planted
  builder mutants (binary operands swapped; `select` skipping the top
  store) fail it. A refused `Solver::assert` on a DAG solver makes every
  check `Unknown`, and a cloned `TermDag` is a new arena whose handles the
  original refuses. No kernel or Lean file changed.

### Changed

- **A deadline bounds the whole call, not only the search (#375, TR-102,
  VER-102).** `Solver::check_with_deadline` and
  `Solver::check_sliver_with_deadline` read the clock only in the SAT
  search, so array elimination, lowering, bit-blasting, Tseitin and loading
  the clause database ran unbounded first: on a 50 × 50 symbolic
  store-chain query (1.7 M clauses) a 100 ms deadline returned after
  1.63 s (debug build). Every phase now charges one clock, read once per
  4096 units of work (an extended node lowered, a raw AIG gate hinted, a
  clause loaded, a literal propagated, a variable popped or unassigned),
  and an expired clock is `Unknown`, as a search timeout always was. The
  same query now answers within 1 to 3 ms of a deadline that lands in
  elimination, lowering or the hint pass; measured across a sweep of
  deadlines over the whole call (debug build), the overrun is at most
  65 ms in lowering and search, the size of one trusted kernel pass
  (`compact`, `tseitin`) plus freeing the 1.7 M-clause formula, and at most
  230 ms when the deadline passes during the trusted re-check of an
  already-decided verdict, which then completes and is returned. The
  tests assert `Unknown` within `t + max(L/2, 100 ms)` where `L` is the
  lowering alone, measured in the test, and `t = L/4`. Overhead with a
  generous deadline: within 1 % of the unbounded call (50 × 50 store
  chain, median of 5: 2.525 s against 2.509 s). The unbounded entry points
  never read the clock; the hint pass now sizes its hash table up front,
  which removed tens-of-milliseconds rehash stalls and made the unbounded
  50 × 50 call faster than on v0.38.2 (2.51 s against 2.75 s, debug). Behaviour change: a deadline
  of 0 ms now decides only a query whose whole pipeline stays under one
  clock stride; canonicalized `a*b != b*a` at 32 bits, root-decided after
  blasting the multiplier, is `Unknown` at 0 ms and decided under any
  realistic deadline.

### Fixed

- **A check deadline bounds the work inside one large assertion (#387,
  TR-102, VER-102).** The clock was ticked once per assertion, but the
  passes inside one assertion are superlinear on a deep term and never
  read it: one `Ne(a, a)` over a left-nested `bvadd` chain of 1 000
  width-1 variables took 4.2 s under `check_with_deadline(50)`, and 300 s
  at 4 000. Canonicalization, the derived-op rewrite and the term-DAG
  walk now charge the clock with their actual work: one unit per node,
  the operand sizes of every commutative ordering (which formats both
  operands), the node size of every constant fold, and the subterm size
  of every sort check, each charged before it runs. The constant fold no
  longer re-evaluates a subterm that cannot fold: a node whose operand is
  not a literal is skipped (the evaluator is strict in every operand but
  an `ite` branch, which is handled exactly), so on a deep chain the fold
  is linear instead of cubic. The canonical output is byte-identical: a
  differential test holds the pass to the pre-#387 one, kept as a test
  oracle, on 20 000 random terms; with the oracle cross-checking every
  canonicalization, the whole test suite and the #283 perf and proof-size
  gate passed with no difference. Measured (release, macOS arm64,
  `check_with_deadline(50)`): 1 000 variables 4.2 s -> 50.5 ms, 4 000
  variables 300.6 s -> 50.8 ms. At loom's 4 096-node cap the unbounded
  `check` of the `bvadd` chain went 4.5 s -> 265 ms, `bvmul` 4.5 s ->
  228 ms, `extract(concat)` 9.5 s -> 24 ms. New tests make each clocked
  phase dominate its run, so removing any one charge fails one of them:
  canonicalization, the DAG walk, the rewrite, the sliver elimination's
  boolean and bitvector walks and both congruence loops, and the SAT
  clause scan and load (the last six were planted as mutants by a review
  and passed every deadline test before).

## [0.38.2] - 2026-12-09

A security patch. **The v0.38.1 lockfile holds serde_json 1.0.154, which
RUSTSEC-2026-0649, RUSTSEC-2026-0650 and RUSTSEC-2026-0659 (published
2026-12-06) cover;** 0.38.2 locks 1.0.157. serde_json reaches the shipped
binaries through ordeal-cert's `json` feature: `ordeal-recheck` and the
CLI's certificate bundles. The default library build has no dependencies
and is not affected. Verdicts, certificates and the crates' API are
unchanged. The rest is CI and tooling: a WASI 0.3 canary, the Python claim
gate retired for its Rust port, the Z3 differential on z3 0.25, and the
broken Bazel `--config=wasm` removed.

Falsification: this release is wrong if `cargo deny check advisories` on
the v0.38.2 tag's `Cargo.lock` reports any of the three advisories, or if
an 0.38.2 crate resolves serde_json below 1.0.157 under `--locked`.

### Security

- **serde_json 1.0.154 → 1.0.157 (#368)** for RUSTSEC-2026-0649, -0650 and
  -0659, in `Cargo.lock`, `fuzz/Cargo.lock` and `MODULE.bazel.lock`. A new
  test, `crates/ordeal-recheck/tests/advisory_floor.rs` (TR-101, VER-101),
  holds the workspace lockfile at or above a ledger of security floors and
  fails when a floor is raised above the locked version.
- **serde, serde_core and serde_derive 1.0.229 → 1.0.230.** 1.0.229 was
  yanked from crates.io after #368's CI run, which turns the blocking cargo-deny
  advisories step red. Moved in `Cargo.lock`, `fuzz/Cargo.lock`,
  `tools/claim-check/Cargo.lock` and `MODULE.bazel.lock`.

### Changed

- **Z3 differential on z3 0.25 (#366).** The off-by-default `oracle`
  feature reads Z3's error through `Solver::load_smtlib2`, which now returns
  it, so the direct `z3-sys` dependency is gone. The default build is
  unchanged.

### Added

- **WASI 0.3 canary (advisory).** A new CI job builds `ordeal.wasm` for
  `wasm32-wasip3` on a pinned nightly (nightly-2026-11-13, rustc
  1.102.0-nightly; the target is Tier 3), checks that every import is a
  WASI 0.3.0 interface (the wasip2 build of the same source must fail that
  check), and runs the wasm ↔ native differential under the layer's
  wasmtime 51.0.0 with the planted exit-2-to-1 runner refused. Measured
  locally on 2026-11-27: 26 of 26 invocations identical to native, exit
  codes included. Shipped builds stay on Rust 1.100.0 and WASI 0.2.

### Removed

- **`scripts/claim_check.py`.** The Rust `tools/claim-check`, which matched
  it on 944 of 944 cases (#351), is now the claim gate. The required Test job
  builds it natively and runs `--self-test` (31 cases, every predicate kind
  failing and passing) and `claims.yaml`; the wasm32-wasip2 job runs the same
  two under wasmtime. The equivalence harness `claim-check-equiv` went with
  the script, since there is no second implementation left to compare. The
  predicate reference moved to the header of `tools/claim-check/src/main.rs`.
- **Bazel `--config=wasm` and the `wasm32_wasip2` platform (#340).** The
  config could not load: it set `@rules_wasm_component//wasm:component_model`,
  which the pinned rules_wasm_component no longer declares, and no CI job
  built it. Following the #136 disposition, the wasm32-wasip2 component has a
  single source, the cargo build that the required `Build (wasm32-wasip2)` job
  and the native↔wasm differential gate. Nothing consumed a Bazel-built wasm
  artifact (rules_ordeal downloads release binaries). `bazel build
  --config=wasm` now fails with "Config value 'wasm' is not defined".

## [0.38.1] - 2026-11-27

A patch for a defect v0.38.0 shipped. **The v0.38.0 wasm components
(`ordeal.wasm`, `ordeal-recheck.wasm`) report exit code 2 as exit 1**: a
usage error, an unknown `--format`, and the refusal of a script with more
than one `check-sat` all exit 1 under wasmtime instead of the documented 2.
Verdicts, models and certificates were not affected, and neither were the
native binaries. If you run the v0.38.0 component and branch on exit 1, a
usage error was indistinguishable from "unknown verdict with
`--cert-out`"; upgrade to 0.38.1. The crates' library API is unchanged.
The rest is CI and tooling: the claim gate as a Rust wasm32-wasip2
component, kiln as an advisory third runtime for `ordeal.wasm`, the
covalent 2026.11.28 toolchain layer, and three CI fixes.

Falsification: this release is wrong if the 0.38.1 `ordeal.wasm` or
`ordeal-recheck.wasm` exits with any code other than the native binary's
for the same arguments and input, under wasmtime >= 46 or kiln 0.9.

### Added

- **kiln runs ordeal.wasm (advisory).** A new advisory CI job, "kiln runner
  (advisory, meld-fused ordeal.wasm)", fuses the component with meld 0.70.0
  (`--reproducible --memory multi`, two runs must give one sha256) and runs
  the wasm ↔ native differential with kiln 0.9.0 as the runtime: 26 of 26
  invocations byte-identical to native, exit codes included (measured
  locally on 2026-11-27). A runner that reports exit 2 as 1 must be refused.
  meld and kiln come from the pinned layer, now in the `tools` subset.

- **claim-check, the claim gate as a wasm32-wasip2 component.**
  `tools/claim-check` ports `scripts/claim_check.py` (TR-074) to Rust: same
  CLI, stdout and exit codes, YAML through rivet-yaml (rivet v0.43.3). The
  required "Build (wasm32-wasip2)" job builds it, runs it under wasmtime on
  `claims.yaml`, and runs `claim-check-equiv`, which compares it with the
  Python script on 944 cases (self-test, the real file, per-claim and
  per-predicate mutants, structural files): 944 of 944 identical. A
  reference with one planted change (`n > limit` to `n >= limit`) breaks
  equivalence (824 of 944). The Python script stays the blocking gate in the
  Test job and the oracle until the port has been green on main.

- **Comparator pilot.** `lrat_check_sound`, `check_query_sound` and
  `echo_unsat_sound` each have a trusted statement in `lean/Challenge/` and a
  config in `lean/comparator/`. The required Lean job runs leanprover/comparator
  (v4.30.0-rc2, matching ordeal's Lean) with nanoda as a second kernel. Each
  proof must match its statement exactly, use only propext / Quot.sound /
  Classical.choice, and be accepted by both kernels. Planted controls (a
  weakened statement, an extra axiom, a renamed theorem) must each be refused;
  they run on every push to main and on PRs that touch `lean/` or the
  comparator scripts.
  The theorem list is derived from the configs and every entry must be pinned in
  `AxiomCheck.lean`. The CNF semantics (`unsat`) moved out of `Sound.lean` into
  `CnfSpec.lean`, so the challenge imports the statement without the proof.
  A new `Challenge review` check flags any PR that changes a trusted statement
  until the owner adds the `challenge-reviewed` label.

### Changed

- **Layer covalent 2026.11.28** (counter 29, digest `da7f6b48…bbbce`,
  resolved from the signed line index and recorded after `varve install`
  verified it). It composes `pulseengine` 2026.11.45 (rivet 0.43.3, wsc
  0.12.2, witness 0.46.2, plus kiln 0.9.0 and meld 0.70.0 outside the tools
  subset) with `pulseengine-wasm` 2026.11.6 (wasmtime 51.0.0, unchanged).
  The `tools` subset stays rivet, wsc, witness, wasmtime.

- **varve 0.48.0.** CI, MC/DC and release install varve v0.48.0 (was
  v0.47.0), the first release whose `varve-realms.toml` asset carries the
  `covalent` realm. The committed file is byte-identical to that asset
  (sha256 `c0342808…9757d22f`, in the cosign-verified `SHA256SUMS.txt`);
  `varve.toml` now names the asset as its source. The layer pin
  (covalent 2026.11.23) is unchanged.

- Dependabot runs grouped and monthly (fleet template): github-actions as one
  group, cargo for `/` and `/fuzz` in one entry with a `z3`/`z3-sys` lockstep
  group, then minor-patch, majors ungrouped; 2 open PRs at most, 7-day cooldown.
  Every `dtolnay/rust-toolchain` step is pinned to master `df2a88e9`, where the
  `toolchain:` input is required, and each names its toolchain.
- The Bazel build uses exact Rust 1.100.0, like every workflow, instead of
  rules_rust 1.88.0 on the `stable` channel flag. `MODULE.bazel` pins the
  sha256 of each toolchain archive, since rules_rust 0.68.1 ships none for
  1.100.0; a wrong checksum fails the fetch.
- `Bazel build` is a required check on `main`, and CONTRIBUTING lists it.
- The varve pin moves from realm `pulseengine` 2026.10.23 to realm `covalent`
  2026.11.23 (digest-pinned), which composes `pulseengine` 2026.11.32 (rivet
  0.43.0, wsc 0.12.2, witness 0.46.0) with `pulseengine-wasm` 2026.11.6
  (wasmtime 51.0.0). `scripts/verify_release.sh` now runs the published wasm
  components under the layer's signed wasmtime instead of one from PATH. CI
  installs varve v0.47.0 (was v0.38.0). The MC/DC baseline for
  `term_kernel.rs` drops 3 proved conditions (68 -> 65): witness 0.45.0
  over-claimed them (witness#352), and 0.46.0 reports them as unmeasured.

### Fixed

- **The wasm components reported exit 2 as exit 1.** `ordeal.wasm` and
  `ordeal-recheck.wasm` (v0.38.0 and earlier) returned std's
  `ExitCode::from(2)` from `main`, which a Rust 1.100 wasm32-wasip2 build
  hands to the host as exit 1 (wasmtime 51.0.0). So a usage error and the
  documented `unsupported` refusal (more than one check-sat) looked like
  exit 1. Native builds were not affected. Both mains now exit through
  `std::process::exit`. The wasm/native differential, whose corpus only
  exercised exit 0, now pins every documented exit code (2 for an unknown
  command, an unknown `--format` and a second check-sat; 1 for an
  `unknown` verdict with `--cert-out`; 0 for a plain `unknown`), and the
  ordeal-recheck step pins 2 (usage) and 1 (rejected). A runner that turns
  exit 2 into 1 must make the differential red (planted, in CI). A native
  test, `cli_exit_codes`, holds the same five codes (TR-099, VER-099).

- **Challenge review false positive on stale branches.** The check diffed
  `BASE HEAD` (two-dot), so a branch that predated a base-side change to
  `lean/comparator/` was flagged for files it never touched (#347). It now
  diffs `BASE...HEAD`, what the branch changed since its merge base. Its
  self-test builds a git history where main moves a trusted file after the
  branch point: the stale branch must pass, a branch-side `lean/Challenge/`
  change must still be flagged, and the old two-dot diff must reproduce the
  false positive.

- **Nightly 10^5 parser differential timed out.** Its front leg (22-33 min)
  and echo leg (25-31+ min) shared one 60-minute job, which was cancelled on
  8 of the 10 nights from 2026-11-17 to 2026-11-26. Each leg is now its own
  matrix job with its own 60-minute limit; the exactly-one-test-passed guard
  is unchanged.

## [0.38.0] - 2026-11-22

Three strands. The certified query echo is complete (#281, E2 and E3): an
`ordeal-cert/v5` bundle carries the SMT-LIB script the trusted printer
makes of the query ordeal decided, `ordeal-recheck` re-derives it byte for
byte, and `ordeal echo-check` asks Z3 whether your input implies it. The
echo is opt-in (`--echo`); without it every bundle is v3 as before. The
second strand is the trusted mux fold (#314): `bvudiv` / `bvurem` by a
constant power of two, which ran into the search deadline, are decided in
milliseconds, proven in Lean, and the certificates of the queries the fold
fires on change. The third is consumer-facing: trap refinement for loom
(#284), `--timeout-ms`, a perf and proof-size gate on real consumer
queries (#283), and the refusal of scripts with more than one `check-sat`
(#321). No Intel macOS archives are built from this release on.

### Added

- **Trap refinement for loom** (TR-082, #284; loom#313 / loom#300).
  `ordeal::trap::trap_refinement_violation(orig, opt)` builds
  `orig.trap ≠ opt.trap ∨ (¬orig.trap ∧ opt.value ∉ orig.values)`, whose
  `Unsat` means the optimised code refines the original, and
  `prove_trap_refinement` decides it on the certificate-checked pipeline.
  `orig` is a `DefineSetOrTrap` whose `ValueSet` is `Exact(v)` or a float
  result with WASM's NaN freedom (`NanSet::Canonical`, `Arithmetic`, or
  `Propagating(operands)` for the spec's `nans_N`). New bit-pattern
  predicates `fp_is_canonical_nan` and `fp_is_arithmetic_nan`, plus
  `nan_set_member` and `value_set_member`. No floating-point value is
  computed and the closed op set is unchanged. `docs/consuming-ordeal.md`
  shows how loom's refused `select`/`store` and `pure_call` obligations go
  through `Solver::from_sliver`. Tests include loom-shaped worked examples
  with negative controls (a dropped trap, a wrong value, a signalling NaN)
  and a Z3 differential under `oracle` against an FP-theory spelling.
- **`ordeal echo-check`: compare a bundle's certified echo with your
  input** (TR-098, #281 phase E3). `ordeal echo-check INPUT.smt2
  BUNDLE.json` (features `oracle` + `cert-bundle`) re-checks an
  `ordeal-cert/v5` `unsat` bundle, then writes the comparison script of
  the query-echo design note §2 (the input up to its `check-sat`, the echo
  with its constants renamed `|n|` → `|e.n|`, a link per shared name, the
  negated echo) and asks Z3: `unsat` means the input implies the echo
  (exit 0, `implied`); `sat` means the certificate is not about the input
  (exit 1); a bundle that does not re-check is exit 1; `push` / `pop`,
  `check-sat-assuming` or an undecided comparison is exit 3,
  `cannot-compare`. `--script-out PATH` keeps the script for any solver; a
  Verus `--log-all` file is compared as it is, without ordeal's slicing.
  The trusted-base sentence now names that exception: a consumer who runs
  the check trusts the comparison's solver and parser, the script
  `echo-check` writes and the Lean model of SMT-LIB meaning
  (`lean/EchoSpec.lean`) instead of the front ends and the mirror copy.
  Limit: an unsat input implies every echo, so Z3 may decide such an input
  by itself. The blocking `SMT-LIB parser differential (Z3)` job runs the
  unit tests and the end-to-end leg (every repository script certified
  `unsat`, the gale Verus logs included).
- **`ordeal-cert/v5`: the certified query echo in the bundle** (TR-097,
  #281 phase E2). `ordeal check FILE --cert-out PATH --echo` writes the
  v3 bundle plus an `echo` block (`ordeal-echo/v1`: `logic`, `text`,
  `sha256`): the SMT-LIB script the trusted printer (`echo_term`, proven
  in v0.37.0) makes of the bundle's `term` block, that is, the query as
  ordeal read it. `ordeal verus … --cert-out DIR --echo` writes such a
  `<name>.cert.json` beside each `<name>.lrat`. `ordeal-recheck` accepts
  `ordeal-cert/v5`: it runs the full v3 (or, with an `ext` block, v4)
  recheck, then prints the block again with the trusted printer and
  requires the bytes to equal `echo.text` (`echo_ext` for an extended
  query); no SMT-LIB parser is involved. A changed echo byte is refused by
  `echo.sha256`, and with the hash recomputed by the re-derivation. In the
  API: `EchoCertificate` (`new`, `recheck`, `to_cert_v5`, `from_cert_v5`),
  `QueryTerm::echo`, `SliverBlock::echo`. A printer refusal (an empty
  name, a name with a byte outside 0x20–0x7E, a reserved name, a rotate by
  a term amount) is not a verdict: the bundle is then written as v3 and
  stderr says why. `recheck.min_version` is `0.38.0`; v1..v4 readers
  refuse v5 by `format`. The echo is opt-in in this release: without
  `--echo` the CLI writes the v3 bundle as before, and the API's
  `to_cert_v1..v4` are unchanged. Comparing the echo with your own input
  is `ordeal echo-check` (above); without it the echo is text the bundle
  commits to, not a check you have run.
- `ordeal check --timeout-ms N` bounds the solve by wall-clock time; when it
  elapses the verdict is `unknown` in every output shape, and under
  `--cert-out` no file is written and the exit code is 1 (#314, TR-093). A
  verdict reached in time is unchanged. This bounds the wait on a query the
  search does not decide; it does not decide it (#314's own query is
  decided by the mux fold, see Fixed).
- A performance and proof-size regression gate on real consumer queries
  (#283, TR-081). `crates/ordeal/tests/perf_corpus/` holds 26 real queries
  from gale (12, copied from `proofs/ordeal-bv`), synth (7, including the
  I64Popcnt expansion from #308) and loom (7), each with its commit and
  source in `manifest.json`, plus two labelled synthetic stand-ins for spar,
  which has no ordeal dependency to take queries from. Every verdict is
  re-checked by the trusted crate; the CNF clause count and the LRAT size
  must equal the budgets in `budgets.json`, and release-build time has 5x
  headroom. It runs as the advisory CI job `Perf + proof-size gate (#283)`,
  with an injected slowdown and a one-byte LRAT inflation as planted
  controls. This gates future regressions; it does not make synth's or
  loom's queries faster.

### Changed

- **No x86_64-apple-darwin (Intel macOS) archives from v0.38.0 on.** Intel Mac
  users: build from source. The release no longer builds `x86_64-apple-darwin`
  for `ordeal` or `ordeal-recheck` (fleet-wide owner decision, 2026-11-20); macOS
  ships for Apple Silicon (`aarch64-apple-darwin`) only.
  `scripts/verify_release.sh` expects five archives per binary from v0.38.0 and
  fails if an Intel macOS archive is published. rules_ordeal refuses an Intel
  Mac with the same message from its v0.38.0 pin (rules_ordeal#32).

- **The wasm components are built with Rust 1.100.0 and need wasmtime 46.0.0
  or later.** Every workflow now names the exact toolchain: Rust 1.100.0
  (`rust-toolchain.toml` and every `dtolnay/rust-toolchain` step), and
  `nightly-2026-11-20` for fuzzing (fleet-wide owner rule, 2026-11-21). Rust
  1.100.0's wasm32-wasip2 std imports `wasi:cli/exit@0.2.12`
  `exit-with-code` (#309). wasmtime 46.0.0 and later run such a component as
  is; 45.0.0 and earlier refuse to instantiate it unless given
  `-S cli-exit-with-code=y`. If you run `ordeal.wasm` or
  `ordeal-recheck.wasm` from this release, use wasmtime 46.0.0 or later. The
  v0.37.0 components (Rust 1.99.1) still run on older wasmtime. CI and the
  release now run the wasm differentials on wasmtime 51.0.0 instead of
  27.0.0.

- **The SMT-LIB reader names a quoted symbol by its content** (TR-097,
  #281 E2; owner decision 20261117T185255-a55cd4). SMT-LIB 2.6 §3.1:
  `|x|` and `x` are one symbol when `x` is a simple symbol, and a quoted
  symbol whose content is not a simple symbol is a symbol of its own.
  v0.37.0 kept such a symbol with its bars (`|a b|` was the name `|a b|`);
  it is now the name `a b`, as are `||` (the empty name), `|0v|`, `|v#0|`
  and `|let|` (the symbol `let`, still refused as a declaration, #315).
  A quoted symbol is never a literal, keyword, operator or reserved word,
  and a bare token that is not a simple symbol (`0v`, `#x01`) is not a
  name: declaring or using one is now refused (v0.37.0 accepted
  `(declare-const 0v …)`; Z3 refuses it). Also newly refused, as SMT-LIB
  excludes them: a quoted symbol holding `\` or a control character other
  than tab, newline and carriage return, and a quoted command name in
  command position (`(|assert| …)`). The printed model quotes a name that
  needs it (`((|a b| #x07))`, as before). **Bundle bytes change only for
  scripts that declare a quoted symbol whose content is not a simple
  symbol:** for those, the variable names in the `term`, `query`,
  `inputs`, `model` and `witness` blocks of every bundle format (and of
  `--format json`) are the content, so those blocks' hashes and the
  bundle differ from v0.37.0. A script whose symbols are all simple,
  bare or quoted — every tracked `.smt2` file and the Verus obligations
  in the repository (`%%location_label%%0` is simple) — keeps its bytes,
  apart from the version strings. Bundles written by v0.37.0 and earlier
  still re-check: a name is opaque to the recheck. With the content as
  the name, the echo of the 10^4 generated scripts the parser
  differential reads is refused for 0 of them (v0.37.0: 8490 refused for
  the name).
- A script with more than one `check-sat` (before `exit`) is refused with exit 2,
  `unsupported: more than one check-sat`, before anything is solved (#321,
  TR-094). Earlier releases decided every assertion once and printed one answer,
  which a consumer pairing answers with `check-sat`s would pin on the first one.
  Every answer printed before was correct for the script as a whole.
- `ordeal check` refuses an unknown option or a second file with exit 2.
  Earlier releases ignored them, so a misspelled `--timeout-ms` ran
  unbounded.
- **The certificate of a query the mux fold fires on is a different one**
  (TR-096, #314; see Fixed). Its CNF is smaller and its proof shorter than
  v0.37.0 wrote for the same query, its `query` block carries the fold
  requests in `hints` (`18446744073709551615`) and is tagged
  `ordeal-dag/v3` with `recheck.min_version` `0.38.0`. A reader older than
  v0.38.0 refuses such a block as an unsupported encoding. A query the fold
  never fires on — the latency and BMC bench corpora, every tracked
  `.smt2` file — keeps its bytes, tag and hash; on the random Z3
  differential corpora it fires on 35 % to 50 % of the queries. Bundles
  written by v0.37.0 and earlier never carry the request and are accepted
  as before: the trusted crate compacts them exactly as it did and
  re-derives the CNF they carry (two bundles written by the v0.37.0
  release binary are committed as fixtures and re-checked in the test
  suite). A consumer that pins the digest of a certificate must re-pin it
  for the affected queries. `QueryDag::encoding` gains the `v3` case,
  `QueryDag::has_mux_fold` / `min_reader_version`, `MUX_FOLD_HINT` and
  `dag::fold_hints` are new, and `AigOptions` gains the field `mux`
  (`AigOptions::V0_37` is the previous lowering). **Breaking:** `AigOptions`
  is now `#[non_exhaustive]`, so code outside ordeal that built it with a
  struct literal must start from `AigOptions::default()` or a named constant
  (`RAW`, `FOLD_ONLY`, `V0_37`) and set fields; future options will not break
  it again.
- A 32-bit reader (`ordeal-recheck` on wasm32) refuses the index
  `4294967295` in a bundle as malformed. It used to read it as the "no
  image" sentinel, which a 64-bit reader does not; no bundle ordeal writes
  contains it.

### Fixed

- **`bvudiv` / `bvurem` by a constant power of two are decided** (TR-096,
  #314). `x udiv 2^64` against the high half of a 128-bit `x` did not
  finish in 60 s; it now takes under 10 ms, certificate and trusted checks
  included (release build, measured 6.9 ms and 8.7 ms), and `urem` and
  every other width and `k` measured stay under 11 ms. The restoring divider emits the mux `ge ? r : r`
  for every remainder bit below the divisor's set bit, `k·(w−k)` of them
  (4096 at `w = 128, k = 64`), and the compaction folded one level only, so
  the SAT core was left to prove them equal. The trusted
  `blast_kernel::compact` now folds `!(g&r) & !(!g&r)` to `!r`
  (`mux_fold`). The solver asks for the fold with a compaction hint and
  the trusted crate checks the gate shape before folding, so the hint stays
  untrusted advice; `lean/BlasterCompact.lean` proves the fold
  (`mux_fold_spec`) as one more case of `compact_and_spec`, and the
  statement of `compact_sound` is unchanged. The trusted base is
  unchanged. A rewrite of the division into a shift on the solver side was
  measured and rejected: the trusted term check refuses it
  (`RootMismatch`).

## [0.37.0] - 2026-11-14

Two strands. The first phase of the certified query echo (#281, E1): a
printer in the trusted crate that writes the term DAG ordeal decided back
out as an SMT-LIB script, with a Lean proof that an accepted Unsat means no
interpretation satisfies those bytes. Nothing calls the printer yet; the
echo in the bundle (`ordeal-cert/v5`) and the third-party `echo-check` are
#281's later phases. The second strand is the front-end findings of an
external Z3 differential probe of 0.36.1 (#311, #312, #313, #315, #316),
none of which gave a wrong verdict, and three gates that could pass having
checked nothing. No existing verdict or bundle byte changes.

### Added

- **`ordeal check FILE --cert-out PATH`** (TR-092, #316). Writes the
  `ordeal-cert/v3` bundle of the verdict (`unsat` or `sat`), the highest
  format the API emits for a plain SMT-LIB query, for `ordeal-recheck`. The
  CLI spells the same JSON as `TermCertificate::to_cert_v3` /
  `TermSatCertificate::to_cert_v3` without serde, so the default build stays
  dependency-free; a test under `cert-bundle` compares the two. An `unknown`
  verdict writes no file and exits 1. The help and the README now say the
  `--format json` report is not a bundle. A test runs the real `ordeal` and
  `ordeal-recheck`: exit 0, and exit 1 after one flipped byte.
- **`distinct` and `ite` at sort Bool** (TR-089, #312). `(distinct b1 .. bn)`
  over Bool is the pairwise conjunction of `(not (= bi bj))` and
  `(ite c p q)` with Bool branches is `(or (and c p) (and (not c) q))`. Both
  desugar to the core connectives, so the closed op set is unchanged. Mixed
  sorts are still a sort error. Before, these were refused (exit 2) on
  scripts Z3 reads.
- **The echo printer and its proof** (#281, phase E1). `ordeal_lrat::echo_term`
  and `echo_ext` (`crates/ordeal-lrat/src/echo_kernel.rs`, in the trusted
  crate's one translation unit) print the `ordeal-term/v1` term or the
  `ordeal-ext/v1` extended query a certificate is about as an SMT-LIB 2.6
  script: names always quoted, constants `#b` and exactly `w` digits most
  significant first, one symbol per `DagNode` arm, indexed rotates for a
  constant amount, arrays as nested `store` chains. A refusal (`EchoError`)
  is never a verdict. `lean/EchoSpec.lean` is the explicit SMT-LIB model
  (a specification, not proven equal to the standard) and `lean/Echo.lean`
  proves the printer against it: `lex_render`, `echo_term_sound` /
  `echo_ext_sound` (the printed script is satisfied by an interpretation
  exactly when the node list's roots are) and `echo_unsat_sound` /
  `echo_ext_unsat_sound` (composed with the term and sliver capstones), and
  `echo_term_well_sorted` / `echo_ext_well_sorted` (the printed script is
  well formed under every interpretation, so the equivalence is never
  vacuous), all pinned in `AxiomCheck.lean`. A declared name may not be a
  reserved word, a theory symbol (SMT-LIB 2.7's included) or a common
  solver builtin, and may not start with `@` or `.`. Nothing calls the printer yet: bundle format
  v5, the recheck rows and the CLI flag are phase E2, and the trusted base
  is unchanged.

### Fixed

- **Three gates that could pass having checked nothing** (found by an
  external gate read). `scripts/wasm_native_differential.sh` (in the required
  wasm build job and the release) scored two binaries that failed the same way
  as agreeing: two stubs exiting 3 gave "21 invocations, byte-identical". Each
  invocation must now also exit 0 with the verdict its fixture is named for.
  `scripts/claim_check.py` passed a claim with no evidence predicate; it now
  fails one ("checked against nothing"), with self-test cases. The release
  gate `scripts/check_release_results.py` passed an empty or mistyped scope
  (0 measures checked, exit 0) and exempted a whole measure when one of its
  marker files was skip-listed; it now fails on 0 checked, and a measure is
  exempt only when every file carrying its markers is skip-listed for it, so
  VER-087 is now checked against its default-run markers.
- **String literals** (TR-088, #311). The reader read `"a ) b"` in a
  `set-info` as a stray `)` and `"a;b"` as a comment, and refused the script
  (exit 2). A `"..."` literal is now one token, `""` being an escaped quote;
  an unterminated one is a parse error.
- **Widths above 128 answer `unknown` in every form** (TR-090, #313). The
  README said a width outside 1 to 128 is answered `unknown`, but a hex or
  binary literal over 128 bits was a parse error, and `(_ bvN W)` or an
  `extend`/`concat` result over 128 bits was a solver error. Each now
  answers `unknown`, exit 0, like a declared 129-bit variable. A zero width
  and an `extract` outside the width stay parse errors. The README sentence
  is bound in `claims.yaml` to the test that covers each form.
- **Reserved words cannot be declared** (TR-091, #315). `declare-fun` or
  `declare-const` of `|let|`, `|_|` or any other reserved word, command name
  or theory symbol the reader binds, bare or quoted, is now a parse error
  (SMT-LIB 2.6 section 3.1). The list is the echo printer's, copied in. Z3
  5.1.0 accepts `|let|`: the parser differential lists that as "ordeal
  refuses / Z3 accepts", not a failure.
- The parser differential's generator (`gen_smtlib_text`) now emits `set-info`
  strings holding `)`, `(`, `;` and `""`, Bool `distinct` and `ite`, and
  reserved-word declarations.

## [0.36.1] - 2026-11-10

This release exists so that ordeal has a release signed from its own tag.
v0.36.0's tag-push run (42092397312) was cancelled because GitHub retired
the macos-14 image, and v0.36.0 was rebuilt by `workflow_dispatch` from
main, so its `SHA256SUMS.txt` is signed as `release.yml@refs/heads/main`.
varve v0.47.0 pins an upstream's cosign identity to
`release.yml@refs/tags/<tag>` and refuses that. v0.36.1 is built by the
tag-push run. It is not a pure re-release: `release.yml` only builds a tag
on main with green CI, so it carries main's changes since v0.36.0, listed
below. From now on a failed tag run is answered by fixing main and cutting
the next patch tag, never by rebuilding the old tag from main.

### Added

- **The Aeneas String probe** (TR-080, #282). `lean/probe/string_names.rs`
  and `scripts/aeneas_string_probe.sh` run term.rs's shape with `String`
  names through Aeneas and print BLOCKED or UNLOCKED. It is BLOCKED on the
  pinned Aeneas (9dd45ec) and on the latest prebuilt
  (nightly-2026.11.05-c2d2343): `as_bytes`, `PartialEq::eq` and `len` become
  axioms. A String-free control prints UNLOCKED. `mirror.rs` stays, for that
  recorded reason (docs/design/flattener-proof.md).

- **The Z3 parser differential, echo leg** (#281, phase E1;
  `crates/ordeal/src/oracle_echo.rs`, behind `oracle`, test code only).
  Z3's parser reads the certified echo of every repository `.smt2` file,
  of 10^4 generated scripts and of 1000 sliver queries, and decides
  `S[k] xor E[k]` per assertion against the script it echoes: 0 disagree,
  0 echoes refused by Z3. It runs in the blocking
  `SMT-LIB parser differential (Z3)` job with the front leg, with three
  text-mutation controls that must turn it red; the 10^5 run is nightly.
  The leg found that the reader keeps non-simple quoted symbols with
  their bars and the printer refuses such names (8490 of the 10^4
  generated scripts, none of the repository files); see
  `docs/design/query-echo.md`, "E1 as built", with the size and time
  measurement (`echo_measurement`).
- **MC/DC rows for the printer, and a gate that fails closed.** 58
  `run_row_echo_*` rows in `mcdc/ordeal-lrat/src/rows.rs`;
  `scripts/mcdc_report.py` now fails, naming the file, when a checker
  source file has zero decisions in the table and is not in
  `ZERO_DECISION_WAIVERS` (empty). `echo_kernel.rs` had been reported at
  0 decisions with the gate green.
- **The Z3 parser differential, front leg** (TR-087, #281 phase E0). The
  first test that hands SMT-LIB *text* to Z3's own parser: until now the Z3
  oracle translated ordeal's trees, so it checked the engine and never the
  reader. `oracle::front` (feature `oracle`) reads a script with
  `Solver::from_string` and with the new `smtlib::read_script`, and for each
  assertion asks Z3 whether the two readings differ (`A_Z3[k] xor A_ord[k]`,
  with each `Bool` name linked to the BV1 ordeal holds it as). Classes:
  agree, disagree (fails, with Z3's witness), ordeal refuses / Z3 accepts
  (listed), Z3 refuses / ordeal accepts (fails unless on a one-entry
  allow-list: the #139 identical redeclaration), both refuse. A tally is
  printed on every run, and a run that compared nothing fails. Sources: the
  27 repository `.smt2` files and a new seeded text generator
  (`oracle::gen_smtlib_text`) for the syntax the reader desugars. Four
  test-only reader mutations (`bvslt` as `Ult`, `rotate_left` without
  `mod w`, a chained `=` dropping its last pair, `=>` left-associated) each
  turn it red. It runs in a new **blocking** CI job, "SMT-LIB parser
  differential (Z3)", split from the `continue-on-error` oracle job; 10^5
  generated scripts run nightly. The `oracle` feature now also names
  `z3-sys` (already `z3`'s own dependency, same version) to read Z3's error
  code. The default build is unchanged and dependency-free.

### Fixed

- **SMT-LIB scripts Z3 refuses are refused** (TR-087). Found by the front
  leg; each accepted an invalid script, none could give a wrong `unsat`, and
  two dropped part of the input:
  - `bvsub` is binary. `(bvsub x)` read as `x`, `(bvsub x y z)` was folded.
  - `=>` needs two arguments. `(=> p)` read as `p`.
  - `(assert t u)` is an error. The `u` was dropped.
  - A surplus index (`((_ zero_extend 1 2) x)`) or constant part
    (`(_ bv1 8 9)`) is an error. It was ignored.
  - `extract` needs `w > hi >= lo`. A bad one was read and the solver then
    answered `unknown`.
  - A bitvector width is at least 1 (`(_ BitVec 0)`, `(_ bv0 0)`).
  - Numerals are digits only. A leading `+` (`(_ bv+5 8)`) was accepted.

- **SMT-LIB reader conformance** (TR-086, #294). Four disagreements with
  SMT-LIB 2.6 and Z3, none of which could give a wrong `unsat`:
  - `|x|` and `x` are now one symbol. Before, a script that declared `x`
    and used `|x|` was refused, and declaring both made two variables.
  - A `Bool` used as a bitvector is a sort error. Before, it was accepted
    as a BV1 and answered.
  - A nullary `declare-fun` of sort `Bool` is accepted.
  - Redeclaring a name at another sort of the same width (`Bool` vs
    `(_ BitVec 1)`) is an error.

  A quoted symbol that is not a simple symbol (`|#x01|`, `|a b|`, `|let|`)
  keeps its bars, so it is never read as a literal or a keyword. Identical
  redeclaration is still tolerated (#139). Model names are unchanged for
  every script that does not quote.

## [0.36.0] - 2026-11-05

### Added

- **`ordeal-recheck`, a standalone bundle re-checker with no solver in it**
  (TR-075, #277). `ordeal-recheck [--format text|json] <bundle.json>...`
  reads each bundle's declared `format` (`ordeal-cert/v1`..`v4`) and
  `verdict` (`unsat` / `sat`), decodes it with the matching hash-verifying
  reader and runs that format's full recheck through the trusted
  `ordeal-lrat` checks. It prints accepted or rejected (with the reason) per
  file and exits 0 iff every bundle is accepted, 1 if any is rejected or
  malformed, and 2 on a bad flag. `--version` prints `ordeal-recheck
  <semver>`. Its normal dependency tree contains no `ordeal` (nor
  `cadical-sys` / `z3`); `scripts/recheck_closure.sh` checks this in the
  required Test job, and a negative control (`ordeal` added as a
  dependency) was seen to turn it red. The release workflow builds it as a
  native binary per release target (`ordeal-recheck-vX.Y.Z-<target>.tar.gz`)
  and as a wasm32-wasip2 component. Both go into the cosign-signed
  `SHA256SUMS.txt` with SLSA provenance, are smoke-tested on committed
  real-solver bundles, and are checked by `scripts/verify_release.sh`.
- **`ordeal-cert`, the certificate crate** (TR-075). The certificate data
  types and their `recheck()` methods (`Certificate`, `Model`, the SAT
  witness, `QueryDag` / `QueryInputs` / `QueryTerm` / `SliverBlock` /
  `ExtQuery` / `SliverModel` and the v2–v4 certificate types), the encoding
  constants and node spellings, the in-tree SHA-256 and, behind its `json`
  feature, the `ordeal-cert/v1..v4` bundle codec moved verbatim out of
  `ordeal`. It depends on `ordeal-lrat` only (serde with `json`). New in it:
  `cert_bundle::bundle_header` (the declared format and verdict, for
  dispatch). Published to crates.io in the order `ordeal-lrat` →
  `ordeal-cert` → `ordeal` → `ordeal-recheck`.

- **Keyless-signed wasm components** (TR-076, #278). The release workflow
  signs `ordeal-vX.Y.Z-wasm32-wasip2.wasm` and
  `ordeal-recheck-vX.Y.Z-wasm32-wasip2.wasm` with `wsc sign --keyless`
  (sigil, Sigstore keyless with the release workflow's GitHub OIDC
  identity). It publishes each as `*.signed.wasm` next to the unsigned,
  reproducible module, which is unchanged. Before upload the workflow
  verifies each signature against the exact workflow identity and checks
  that `wsc detach` returns the published `.wasm` byte for byte. The signed
  files are listed in the cosign-signed `SHA256SUMS.txt`.
  `scripts/verify_release.sh` repeats both checks on the published assets.
  Its negative control is one flipped byte, which `wsc verify` must reject.
- **MC/DC ratchet over the trusted checker** (TR-077, #279).
  `scripts/mcdc_gate.sh` measures MC/DC over `ordeal-lrat` with witness
  0.45.0 and compares the per-file numbers with `mcdc/baseline.txt`. A drop
  in coverage fails the `mcdc.yml` job. Two negative controls were each
  seen to turn the gate red: 50 sliver reject rows removed, and an
  uncovered branch in a scratch copy of the checker.

### Changed

- `ordeal` re-exports every moved item at its old path (`ordeal::Certificate`,
  `ordeal::query::*`, `ordeal::cert_bundle::*`, `ordeal::witness::*`,
  `ordeal::sha256::*`, `ordeal::sliver::{ExtQuery, SliverModel}`, …), and
  `cert-bundle` is now `["ordeal-cert/json"]`. The default build is still
  free of third-party dependencies: `cargo tree -p ordeal -e normal` is
  `ordeal`, `ordeal-cert`, `ordeal-lrat`. The bundles `to_cert_v1..v4` emit
  are byte-identical to 0.35.0's (26 corpus bundles compared with
  `diff -r`), and every recheck calls the same `ordeal_lrat` functions in the
  same way.
- **Kani: the nightly run now reports a failed proof job** (TR-078, #280,
  #169). Effect: confidence only. Every rule was already proven at every
  width in Lean over the shipped code. From 2026-10-02 to 2026-11-05,
  `add_32`, `sub_32` and `xor_64` failed on every nightly while the run
  showed green: the tier jobs are `continue-on-error`, and the hosted runner
  shut down mid-solve. A final verdict job now fails the run when any tier
  job did not succeed, or when none ran. The 32/64 harnesses were measured:
  16 run nightly in the wide tier (0-5 min each on ubuntu-latest), and
  `add_32`, `sub_32`, `xor_64`, `ite_64` move to unscheduled with the
  measured reason. Computing the width-8 divider's reference in 8 bits is
  not the lever (`udiv_8` 3294 s, `urem_8` over 3600 s), so both stay
  unscheduled. Kani is still not a required check.
- Test harness: `cli_term` tolerates `EPIPE` when the solver exits before
  reading all of a script, as `cli_baseline` already did.
- **Portable `NO_IMAGE` spelling.** The "no image" sentinel in the term map
  and the ext block's map / read / call tables is `usize::MAX`. A 32-bit
  reader could not decode it as written by a 64-bit producer: the wasm32
  `ordeal-recheck` rejected v3/v4 bundles as malformed. The bundle and the
  canonical texts its hashes cover now spell the sentinel as `u64::MAX` on
  every target (`query::wire_usize` / `unwire_usize`). On a 64-bit host
  this is the identity, so bundles and hashes there are byte-identical to
  0.35.0's.
- **API:** `QueryTerm::flatten` and `QueryTerm::flatten_sliver` build a
  `QueryTerm` from the solver's term types, so they cannot stay inherent
  methods of a type that now lives in `ordeal-cert`. They are now the
  associated functions of the trait `ordeal::query::QueryTermFlatten`. The
  call syntax `QueryTerm::flatten(..)` is unchanged once that trait is in
  scope (`use ordeal::query::QueryTermFlatten;`).
- `ordeal-recheck` is a workspace member but not a default member, so a
  bare `cargo build` still builds exactly the shipped `ordeal` artifact.
  Building it alongside `ordeal` would unify `ordeal-cert/json` into the
  solver. Commands that pass `--workspace` / `--all` include it, and the
  Clippy job now passes `--workspace`.

## [0.35.0] - 2026-11-05

**The public claims are gated** (TR-074). The trusted base shrank four
times between 0.31.0 and 0.34.0, and the documents had not kept up. Every
load-bearing claim in README, ARCHITECTURE, AGENTS, CONTRIBUTING,
`lean/README.md`, `docs/formal-verification.md` and
`docs/consuming-ordeal.md` was checked against the code and the proofs,
and corrected where it was false, stale or an overclaim. The claims are now
bound to re-derivable evidence in `claims.yaml` and checked by
`scripts/claim_check.py` in the required Test job: a claim that drifts
from the code fails the build, and so does a removed overclaim that
reappears. No code or proof changed; CLI output and certificate bundles are
byte-identical to 0.34.0.

**The documentation claims are gated** (TR-074). Between v0.31.0 and
v0.34.0 the trusted base shrank four times, and prose written before
those releases still said the flattener, the names or the derived-op
rewrite were trusted, or flattened four techniques into "formally
verified". Every load-bearing claim in the public documents is now
marked in `claims.yaml`, bound to evidence `scripts/claim_check.py`
re-derives from the tree, and checked by the required `Test` job; the
trusted-base sentence has one home and is verbatim in every document
that carries it.

### Added
- **`claims.yaml` and `scripts/claim_check.py`** (TR-074): 63 claims over
  `README.md`, `ARCHITECTURE.md`, `AGENTS.md`, `CONTRIBUTING.md`,
  `lean/README.md`, `docs/formal-verification.md`,
  `docs/consuming-ordeal.md` and the latest `CHANGELOG` entry — theorem
  names present in their Lean files and pinned axiom-clean in
  `lean/AxiomCheck.lean` (the `kernel.spec.*` pin list in
  `docs/formal-verification.md` equals the file's, both ways), no
  `sorry` / `native_decide` / `axiom` form in the hand-written proofs,
  every stated number derived (`encode_node_spec` arms = `DagNode`
  variants), the badges, the release targets, the signing and SBOM / VEX
  steps, the dependency-free default build, the CI gates each document
  names, the required-checks list in `CONTRIBUTING.md` against the
  `ci.yml` job names, and the trusted-base sentence verbatim in five
  documents against its single source. Epochs: the Charon/Aeneas
  revisions (`lean/toolchain-pins.env`, set-equal with `lakefile.lean`),
  the Lean toolchain, the Rust edition and the workspace version each
  turn the gate red when they move, so a pin or version bump re-opens
  the claims that depend on it rather than greening silently (on a
  release bump, update the dependency line in `docs/consuming-ordeal.md`
  with it). The script is the pulseengine-claude `claim-verification`
  reference adapted (whitespace-normalised `verbatim`, an `epoch` field,
  a 28-case self-test over every predicate kind in both directions). Ten
  negative controls (VE-064), each red for the named claim and restored
  byte for byte.

### Changed
- **Prose corrected to what the tree shows** (TR-074). `README.md`,
  `docs/consuming-ordeal.md` and `ARCHITECTURE.md` said the default
  `check` path still rewrote `bvneg` / `bvsdiv` / `bvsrem` through the
  old `lowering.rs` rewrite — false since v0.28.0, every path lowers
  them as proven nodes. `README.md` said everything above the DAG was
  unproven — stale since v0.32.0–v0.34.0; the paragraph now walks the
  proven chain theorem by theorem. "Only `ordeal-lrat` is trusted",
  "the checker is the only proven component", "just the small checker"
  and "formally-verified checker" are replaced by the precise statement:
  the lowering and the query, term, sliver and tree checks are proven in
  Lean 4 over the Aeneas model, and what stays trusted is the SMT-LIB /
  Verus front ends, the 1:1 mirror copy and the toolchain. `AGENTS.md`
  said edition 2021 (it is 2024), a phase-0 CLI and a future P4;
  `lean/README.md` said `kernel.rs` is 486 lines (it is one translation
  unit of four files) and that the query encoding is not proved;
  `lean/lakefile.lean` said the `check_sat` family is conditional on an
  `unsigned_abs` axiom (it is axiom-clean, pinned); `docs/consuming-ordeal.md`
  pinned `ordeal = "0.23"`; `docs/formal-verification.md` located the
  pins in `regen.sh`, called phase 5 planned and the TR-035 differential
  future work. The Kani harnesses are named as bounded model checking in
  a non-blocking workflow, the Z3 oracle as a differential, never as
  proof. `CONTRIBUTING.md` lists the checks branch protection requires.
- The issue #53 guard on `lean/README.md` (must not describe the proof
  as open) moves from the Lean CI job into `claims.yaml`
  (`LEAN-README-STATUS-NOT-OPEN`), same pattern, now run by `Test`.

## [0.34.0] - 2026-10-21

**The proven flattener** (#192, TR-073). Every answer now rests on a
Lean theorem about the query as the caller built it: the trusted
`flatten_tree` takes the caller's trees, variables identified by name,
to the node lists the earlier proven checks are stated over.
`tree_unsat_sound` and `ext_tree_unsat_sound`: no assignment and no
array or UF interpretation, keyed by name, makes every asserted tree
true. `tree_model_sound` and `ext_tree_model_sound`: the model is bound
by name. What stays trusted: the SMT-LIB / Verus front ends and the 1:1
copy into the kernel's mirror type. Also fixes #262: a constant with
bits above its width no longer degrades a sliver query to `Unknown`.
CLI output and certificate bundles are byte-identical to 0.33.0.

**The proven flattener** (#192, TR-073). Every answer now rests on the
query AS THE CALLER BUILT IT: the step from the assertion trees —
variables, arrays and functions by name — to the node lists the
trusted checks are stated over is performed by the trusted crate
itself and proven in Lean. What stays trusted: the one-`match`-arm-per-
constructor copy of the trees into the kernel's mirror type and the
SMT-LIB / Verus front ends. Every term and `ext` block, every bundle
and the CLI output are byte-identical to 0.33.0.

### Added
- **`ordeal_lrat::flatten_tree`, the proven flattener** (TR-073;
  `crates/ordeal-lrat/src/term_kernel.rs`, a `#[path]` submodule of
  `kernel.rs`, one Aeneas translation unit with the checker, the
  lowering and the sliver check). The kernel's own tree type `TBv` /
  `TArray` / `TArgs` / `TBool` (the closed fragment plus `select` over a
  store chain and `call`; names as byte strings), `flatten_tree` (the
  post-order, left-to-right walk `dag::flatten` and `sliver::flatten_ext`
  performed: variables shared by name — a name at two widths refused,
  `FlatError::NameWidth` — constants interned by value and width, arrays
  and functions numbered by first appearance), `project_core` (the
  `ordeal-term/v1` block of a closed tree) and the by-name model
  binding `check_tree_model` / `check_tree_model_ext` (entry `k`'s node,
  through the map(s), reads the value advertised under entry `k`'s
  name). `lean/TreeFlatten.lean` gives the tree a semantics (`treeBv` /
  `treeBool`, an environment keyed by name and width, array / UF
  interpretations by name) and proves `flatten_tree_sound`, the
  capstones `tree_unsat_sound` / `tree_model_sound` /
  `tree_verdicts_exclusive` (closed trees, composed with `check_term_dag`
  and `check_query` / `check_query_model`) and `ext_tree_unsat_sound` /
  `ext_tree_model_sound` / `ext_tree_verdicts_exclusive` (extended trees,
  composed with `check_sliver_lowering`), all pinned axiom-clean in
  `AxiomCheck.lean`; `Kernel.lean` keeps 0 axioms.
- `ordeal::mirror`: the 1:1 copy of a `BoolTerm` / `ExtBoolTerm` into
  the kernel's tree and back (a bijection, tested over every seeded
  corpus), and the kernel's tables read back as the bundle's `vars` /
  `arrays` / `funcs`.
- `examples/term_scan.rs`: the core-path verdict scan (the seeded
  `0x192` / `0xC0FFEE` corpora, the bmc corpus, the #262 shapes), the
  twin of `examples/sliver_scan.rs`.

### Changed
- `QueryTerm::flatten` and `QueryTerm::flatten_sliver` produce the term
  and `ext` blocks with the kernel's `flatten_tree` and take the
  variable table from it; the model re-checks (`TermSatCertificate` /
  `SliverSatCertificate::recheck`) run the kernel's by-name binding.
  `dag::flatten` stays as the differential twin — every corpus flattens
  byte-identically through both. The untrusted width guard
  (`check_var_widths_bool`) stays as defence in depth; the proof does
  not rely on it, and a test disarms it to show the kernel refuses a
  name at two widths by itself.
- `QueryTerm::flatten` returns `Result<QueryTerm, ordeal_lrat::FlatError>`
  and `flatten_sliver` `Result<_, SliverFlattenError>` (a refused tree
  degrades to `Unknown` on every entry point, as every other trusted
  rejection does).

### Fixed
- #262: a constant whose raw value exceeds its width (`x = 0x1FF:8`) was
  compared and interned by its raw value in the sliver lowering, so the
  trusted check refused the lowering and the answer was `Unknown`; two
  `select` indices equal in bits but not as raw values were two reads
  with no congruence root (the same refusal). The lowering now masks
  constants (`sliver::masked_bv`, `as_const`, the memo keys); the DAG
  builder and the kernel are unchanged and raw, so every block stays
  byte-identical, and the three shapes decide (`Sat` with `x = 255`,
  `Unsat`, `Unsat`).

## [0.33.0] - 2026-10-21

**The proven sliver** (#192, TR-072). Every answer about a query with
arrays or uninterpreted functions now rests on a trusted, Lean-proven
check that the lowered core is the read-over-write, Ackermann and
congruence elimination of the extended query as asked. An accepted
`Unsat` refutes the extended query under every array and UF
interpretation; an accepted model pulls back to an extended model.
Anything the check rejects degrades to `Unknown`. New bundle format
`ordeal-cert/v4`. Core queries, their v3 bundles and the CLI output are
byte-identical to 0.32.1.

### Added
- **The proven sliver: every array/UF answer rests on the trusted
  `check_sliver_lowering`** (TR-072, `ordeal-cert/v4`). Until now the
  proven chain of #192 stopped at the LOWERED core: a certificate about a
  loom memory or `pure_call` obligation proved the core unsat, and that
  the core was the elimination of the extended query — eager
  read-over-write, Ackermannization, array and call congruence — was the
  trusted Rust of `sliver.rs`. The trusted `ordeal-lrat` crate gains
  `kernel::sliver_kernel::check_sliver_lowering(e, ebits, eside, eroots,
  map, reads, calls, cargs, t, tbits, troots)`: given the EXTENDED query
  as asked (`ordeal-ext/v1`: a node list with `select` over a store chain
  and `call` beyond the closed fragment; arrays and functions by id) and
  the untrusted map and read / call tables, it verifies node by node that
  the lowered core is the elimination — a `select` by walking its chain
  (two constant indices settle a level statically, exactly as the
  lowering does; otherwise `ite(index = idx, value, rest)` over the
  images) down to the registered read variable, a call to the registered
  result variable over its arguments' images, a closed operator exactly,
  a variable to an unclassified core variable (the three classes — query
  variable, read, call — partition the core variables the extended query
  reaches, which is #247 re-established by the check itself), and the
  congruence roots computed by the check (every pair of reads of one
  array, every pair of sites of one function, in table order) rather than
  hinted. Lean (`lean/SliverCheck.lean`): the extended semantics
  `extSim` (Lean `BitVec`, arrays as total `BitVec 32 → BitVec 8`
  functions, functions as total maps from argument values),
  `sliver_corr_values`, the two transports — `pushforward_sat` (an
  extended model pushes forward to a core model: Ackermann's functional
  consistency) and `pullback_tables_agree` (a core model pulls back to an
  interpretation built from the read and call variables, well defined by
  the congruence roots) — and the capstones `check_sliver_lowering_sound`,
  `check_sliver_unsat_sound` (composed with `check_term_dag` and
  `check_query`: the extended query is unsatisfiable under EVERY array
  and UF interpretation), `check_sliver_model_sound` (with
  `check_query_model`: an interpretation built from the model satisfies
  it) and `sliver_verdicts_exclusive`, axiom-clean and pinned in
  `AxiomCheck.lean`; no earlier theorem's statement changed. Every sliver
  entry point — `Solver::from_sliver` and every `check*` on it,
  `check_sliver`, the bounded twins, `prove_equiv_sliver` — runs the
  check before the term and query checks; a rejection is `Unknown`.
  `Solver::check_sliver_with_term` returns the extended certificate
  (`SliverCertificate` / `SliverSatCertificate`, the latter with the
  extended model the core model pulls back to: arrays at every read's
  index value, functions at every call's argument values). Untrusted
  side: `sliver::lower_ext` / `flatten_ext` (one walk flattens and
  lowers), `QueryTerm::flatten_sliver` (the lowered core hash-consed,
  `ordeal-term/v2`, with the reads' indices and the calls' arguments as
  witness nodes), the `ext` block (`SliverBlock`, sha256 over its
  canonical text), `ordeal-cert/v4` = v3 plus `ext` (and `ext_model` on
  `sat`), `recheck.min_version 0.33.0`, a NEW format tag so v1–v3 readers
  refuse it and the v4 readers refuse them. Core queries, their v3
  bundles and the CLI output are byte-identical.

### Changed
- **The sliver lowering's congruence roots come in table order** (TR-072):
  pairs `p < q` of the access set in creation order (one array), then
  of the call sites (one function) — the order the trusted check
  enumerates — instead of arrays and functions grouped by name; and a
  `select` settled by a concrete hit no longer registers the base-array
  read it discards (that read variable was unconstrained, so no verdict
  changes; the trusted check refuses a dead table entry). Sliver CNFs with
  several arrays or functions, or a concrete hit above a base read, differ
  from v0.32.1's; verdicts do not (the old-vs-new scan is recorded in
  VE-062). loom should build its solver with `Solver::from_sliver` rather
  than call `sliver::lower` and assert the core itself: only a solver
  built from the extended query runs the sliver check.

## [0.32.1] - 2026-10-20

**Patch: a sliver soundness fix** (#247). A query variable named like one
of the sliver's fresh variables (`$sel:…` / `$uf:…`) could be identified
with a read or call. The result was a certified `Unsat` for a satisfiable
extended query. Also fixed: `eval_const` constancy (#248). The toolchain
pin moves to varve layer `2026.10.23`.

### Fixed
- **Soundness: a sliver fresh variable could capture a query variable**
  (#247, TR-071). `sliver::lower` named its fresh read and call variables
  `$sel:<array>:<index>`, `$sel:<array>:#<n>` and `$uf:<fn>:<n>` without
  checking the query's own variables. A query variable with such a name
  was silently identified with the read or call. So the satisfiable
  `select(a, 5) != $sel:a:5` lowered to `$sel:a:5 != $sel:a:5`, and
  `check_sliver` returned a certified `Unsat`. The checker was right
  about the lowered core; the trusted lowering changed the query. Fresh
  names now avoid every query variable: a `'` is appended until the name
  is unused. A query without such names keeps its names. The proven
  sliver (next) takes this step off the trust base.
- **`sliver::eval_const` reported a non-constant term as constant**
  (#248, TR-071). It compared the term's value under two base fills.
  `(a[7] + 1) & 0xFE` is 0 under both 0x00 and 0xFF, but 2 when
  `a[7] = 1`. Constancy is now decided structurally: a ground term is
  constant only if no `select` falls through its store chain to the
  base array.

### Changed
- **Toolchain pin: varve layer `2026.10.23`** (rivet 0.41.0). The previous
  layer, `2026.09.16`, was supported only until 2026-10-25. `2026.10.9` and
  `2026.10.17` are behind the line's anti-rollback high-water mark;
  `2026.10.23` is the newest layer. The new rivet's schema allows
  `part-of-execution` only from verdicts, so the nine redundant
  measure-to-execution links (VER-061..070) are removed; the verdicts
  still link each execution.

## [0.32.0] - 2026-10-15

**Every answer rests on the term check** (#192, TR-070). The proven
query and term checks of v0.31.0 stop being opt-in: `Solver::check`,
`check_with_limit`, `check_with_deadline`, `check_with_witness`, the
sliver one-shots and the CLI's default output now return a verdict only
after the trusted crate has related the assertions, flattened as asked,
to the DAG the solver lowered them to (`check_term_dag`) and either
re-encoded that DAG and checked the LRAT proof against the CNF it
produced (`check_query`) or evaluated every root under the model and
bound every model value through the term's variable map
(`check_query_model`, `check_input_value`). `canon.rs`, `dag.rs` and
`eval.rs` leave every answer's trust path. Output is byte-identical to
v0.31.0: same verdicts, same certificate bytes, same models, no new JSON
fields unless `--with-term` is given.

### Changed
- **One pipeline, one trusted gate** (TR-070). `Solver::solve_core`
  replaces the three former pipelines (`solve_pipeline`, `solve_witness`
  and `query_verdict` / `check_with_term` on top of them): lower,
  search, then `gate_unsat` (`check_term_dag` + `check_query`, which
  checks the LRAT proof **once**; the solver's CNF is compared with the
  trusted re-encoding) or `gate_sat` (the `eval.rs` self-check kept as
  defence in depth, then `check_term_dag`, the CNF-level witness check,
  `check_query_model` and the per-value `check_input_value`). Every
  entry point is a projection of the same `TermCheckResult`:
  `check` keeps the certificate or model, `check_with_witness` the
  witness, `check_with_query` the query block, `check_with_term` all of
  it — so the opt-in entries now cost nothing beyond `check`. The
  CaDiCaL lane runs the same gate. Anything the trusted crate rejects
  degrades to `Unknown` on every entry point.
- **`dag::term_map` resolves the map from the roots** (found by the
  default-path verdict scan): two input constants with equal low bits
  are two DAG constant nodes, and a parent key can exist for both; the
  greedy first-hit choice refused queries at the root. On the new default
  path that would have been an `Unknown` regression. It also affects
  v0.31.0's opt-in `--with-term` / `check_with_term`: those return
  `Unknown`, never a wrong answer, on 6 of the 1000 queries of
  `oracle::gen_corpus(0xC0FFEE, 1000)` (q140, q150, q169, q216, q419,
  q620). This release decides all six. Every term node
  now keeps every candidate image with the operand images its key
  used, and the DAG's roots fix the choice top-down. The function takes
  the DAG's roots as a new parameter. The denotation guard and a new
  regression test cover it; the trusted check is unchanged.
- Still trusted, stated honestly (`docs/formal-verification.md`): the
  1:1 flattening of the assertions into the term (`dag::flatten`), the
  variable names, the sliver lowering and the SMT-LIB / Verus front
  ends.

### Added
- **The default-path negative control** (VER-070): a test-only hook
  (`solver::tamper`, compiled out of every non-test build) corrupts one
  term-map entry, or swaps two term variables, before the trusted crate
  sees them — solver, search, proof and model untouched — and `check`
  with its five siblings and the sliver one-shots must all return
  `Unknown`, then decide again when disarmed. A gate that skipped the
  term check fails these tests.

## [0.31.0] - 2026-10-15

**The answer is about the term you asked** (#192 phase 7, TR-069). The
trusted crate gains `check_term_dag`: given the assertions flattened as
asked and the DAG the solver built from them, it verifies, node by node
along an untrusted map, that the DAG is a semantics-preserving rewrite
of the term — a commutative swap, a comparison mirror, a constant fold
evaluated by the proven encoder, and hash-consing are all that is
admitted. Proven: `check_term_unsat_sound` (the proof refutes the term),
`check_term_model_sound` (the model satisfies the term) and
`term_verdicts_exclusive`. `canon.rs` and `dag.rs` leave the trust base
on the new `check_with_term` / `--with-term` / `ordeal-cert/v3` path;
default output, `--with-query`, v1 and v2 are byte-identical.

### Added
- **`ordeal_lrat::check_term_dag`, the proven term-to-DAG correspondence
  check** (#192 phase 7, TR-069). `lean/TermCheck.lean`:
  `check_term_dag_sound` (under any two input assignments that agree on
  the variables through the map, every term root has the value of its
  DAG root), `check_term_unsat_sound`, `check_term_model_sound`,
  `term_verdicts_exclusive`, all axiom-clean and pinned. The rule for a
  fold is "constant-valued", which admits what `canon.rs` folds through
  `eval.rs`'s short-circuits: an `ite` with a constant condition whose
  dead branch reads a variable, a boolean `and` / `or` decided by a
  constant operand.
- **`ordeal_lrat::var_offset` and `check_input_value`** (7d): the proven
  model binding at the DAG level (`check_input_value_sound`: an accepted
  value's bits are the inputs at the variable's offset). The v3 SAT
  re-check binds every advertised model value through the term's own
  variable map; `QueryInputs::check_consistent` uses them too.
- **`Solver::check_with_term`, `TermCheckResult`, `TermCertificate`,
  `TermSatCertificate`, `QueryTerm`** (`ordeal-term/v1`), the untrusted
  `dag::flatten` / `dag::term_map`, `smtlib::solve_str_with_term`, and
  `ordeal check --format json --with-term` — the `--with-query` output
  plus the `term` block.
- **`ordeal-cert/v3`** (`to_cert_v3` / `from_cert_v3`, `TermBundle` /
  `TermSatBundle`, `recheck.min_version` `0.31.0`): the v2 envelope plus
  the `term` block, under a new `format` tag so that v1 and v2 readers
  refuse it rather than ignore the block; the v3 readers refuse v1 and
  v2.

## [0.30.0] - 2026-10-15

**Bounded sliver entry points, and the DAG translation under test**
(#236, #192). loom gets `Solver::from_sliver` and deadline- and
conflict-bounded sliver one-shots. The untrusted term-to-DAG translation
is now checked against the independent evaluator, ahead of its proof.

### Added
- **Bounded sliver entry points, with the refusal kept visible** (#236,
  TR-067). `Solver::from_sliver(assertions) -> Result<Solver, SliverError>`
  lowers an array/UF query into a solver over the closed core, so an
  out-of-sliver query is an `Err` rather than an `Unknown`. Every core entry
  point (`check_with_deadline`, `check_with_limit`, `check_with_query`)
  applies to the result. `Solver::check_sliver_with_deadline` and
  `Solver::check_sliver_with_limit` are the bounded one-shots; the
  deadline's clock starts before the sliver is lowered.
- **The term-to-DAG translation is checked against the evaluator** (#192,
  TR-068). This is evidence, ahead of a proof. The trusted crate now
  re-checks both answers against the query DAG, so what remains trusted is
  the step that builds that DAG: `canon.rs`, `dag.rs`, and the glue that
  writes a model into the DAG's inputs. A new seeded test runs 1500 random
  assertions, over every operator at widths 1 to 128 (including 3, 5, 12
  and 24), under models biased to the edge values. `check_query_model` must
  accept exactly when `eval.rs` says the original assertion holds, on both
  lowering paths. Canonicalization alone must preserve the value too. A
  bug planted in each layer is caught.

### Changed
- **The optional CaDiCaL backend uses `cadical-sys` 0.8, which is CaDiCaL
  3.0.1** (#237). `sat_cadical.rs` is ported to the new API. Every CaDiCaL
  `Unsat` is still gated on `ordeal_lrat::check` of its LRAT proof.
  CaDiCaL 3.0.1's proofs check, and the own-core / CaDiCaL / Z3 parity
  holds.

### Fixed
- **The sliver docs no longer say concrete indices only** (#236).
  `SliverError::NonConcreteIndex` is documented as never returned:
  symbolic BV32 indices have been decided since v0.11.0 (TR-028). The
  variant stays so that exhaustive matches keep compiling. The
  `check_sliver` doc, which sat on `prove_equiv_sliver`, is back on
  `check_sliver` and says symbolic indices are in the sliver.

## [0.29.0] - 2026-10-14

**Both answers rest on the query now** (#192 phase 6). `check_with_query`
returns a `sat` answer only after the trusted crate has checked the model
against the query with the proven encoder, just as phase 4 did for
`unsat`. The loom sliver also lifts every core operator over arrays and
calls (#231).

**The sat answer is checked against the query, too** (#192 phase 6,
TR-065). The trusted crate gains `check_query_model`, the SAT twin of
`check_query`: it evaluates the lowered term DAG under the model's input
bits with the proven encoder and simulator, and `Solver::check_with_query`
returns `Sat` only after it accepted. Proven: `check_query_model_sound`
(every root is true under the inputs, in the SAME `dagBool` semantics
`check_query_sound` negates) and `query_verdicts_exclusive` (no query has
both an accepted refutation and an accepted model). Default output and
every v1 format are byte-identical.

### Added
- **Every core operator lifts over sliver children** (#231, TR-066). The
  sliver's `ExtOp` gains `Ite`, `Urem`, `Sdiv`, `Srem`, `Rotl`, `Not` and
  `Neg`, so a `select` or `pure_call` can sit under any of them, for example
  `ite(c, select(mem, i), x)`, `ite(c, pure_call(f, a), x)`,
  `urem(pure_call(f, a), b)`, or loom's trap guard
  `ite(trap, 0, sdiv(select(..), call(..)))`. Each lowers to the core node
  of the same name, so the closed fragment gains no operator. A call or read
  under the untaken branch of an `ite` stays constrained: the congruence
  constraints are emitted unconditionally. `ExtOp` is `#[non_exhaustive]`,
  so the change is additive.
- **`ordeal_lrat::check_query_model(ns, bits, roots, inp)`** and
  `ordeal_lrat::dag_nin` (trusted crate, `kernel.rs`; `ModelError`):
  `dag_wf` / `roots_wf` / `encode_fits` as `check_query`, then the DAG's
  input count (an assignment shorter than it is rejected, never padded),
  then `encode` + `simulate` and every asserted output literal must be
  true. Fails closed on malformed input and on overflow (TR-063). Lean:
  `dag_nin_spec`, `check_query_model_loop_spec`,
  `check_query_model_sound`, `check_query_model_satisfiable`,
  `query_verdicts_exclusive` (`lean/QueryCheck.lean`), the two capstones
  pinned axiom-clean in `lean/AxiomCheck.lean`; `Kernel.lean` keeps 0
  axioms.
- **`QuerySatCertificate`** / **`QueryInputs`** (`ordeal::query`): the v1
  `SatCertificate` (`.witness`) plus the lowered `QueryDag` and the DAG's
  input assignment (`bits`, input 0 first; the `(name, width, Var node)`
  map; sha256 over a canonical text tagged `ordeal-inputs/v1`).
  `recheck()` runs the v1 witness re-check, the untrusted
  model-vs-inputs consistency check, then the trusted `check_query_model`.
- **`ordeal-cert/v2` SAT bundle** (`cert-bundle` feature):
  `QuerySatCertificate::to_cert_v2` / `from_cert_v2` / `QuerySatBundle` —
  the v1 witness envelope plus `query` and `inputs` blocks,
  `recheck.min_version` `0.29.0`, five content hashes verified before
  `recheck()`. The UNSAT v2 reader now reports a SAT v2 bundle as
  `WrongVerdict` (was `Malformed`).
- **`ordeal check --format json --with-query` on `sat`** prints the
  `query` and `inputs` blocks inside `certificate`; without the flag the
  output is unchanged.

### Changed
- **`QueryCheckResult::Sat` carries a `QuerySatCertificate`** instead of
  a bare `SatCertificate` (the opt-in `check_with_query` entry, one
  release old): `.witness` is the previous payload. `check` /
  `check_with_witness` / `WitnessCheckResult` are untouched. The
  `eval.rs` self-check and the CNF-level witness re-check still run on
  the query path (defence in depth); the `Sat` answer now rests on the
  trusted evaluation, and a model it rejects degrades to `Unknown`.
- Docs: `docs/design/query-cnf-gap.md` phase 6 and
  `docs/formal-verification.md` state the remaining trust for `sat`
  plainly — the DAG builder (`dag.rs`), including which `Var` node a
  model value is written into, and canonicalization; the default `check`
  path still returns `Sat` on the CNF witness plus the evaluator.

## [0.28.0] - 2026-10-13

**The derived ops are proven, not rewritten** (#192 phase 5). `bvnot`,
`bvneg`, `bvrotl`, `bvsdiv` and `bvsrem` are DAG nodes encoded by
Lean-proven rules on every path. The `lowering.rs` rewrite has left the
trust path. Verdicts are unchanged. Some `bvsdiv`/`bvsrem` queries get a
CNF with renumbered variables.

### Changed
- **The default path lowers derived ops as proven nodes** (#192 phase 5,
  maintainer decision). `check` and `check_with_witness` now encode
  `bvnot`, `bvneg`, `bvrotl`, `bvsdiv` and `bvsrem` with the proven
  composite rules, so the `lowering.rs` rewrite is no longer on any answer's
  trust path. Verdicts are unchanged and every stored fixture and benchmark
  digest is identical. Queries whose `bvsdiv`/`bvsrem` operands
  canonicalization reorders can get a CNF with renumbered variables, and so
  a different certificate.

**The derived ops stop being trusted rewrites** (#192 phase 5, TR-064).
`bvnot`, `bvneg`, `bvrotl`, `bvsdiv` and `bvsrem` are constructs of the
closed fragment with proven bit-blasting rules; `check_with_query` lowers
them as their own DAG nodes and the `ordeal-cert/v2` query block carries
the operation. Default output is byte-identical to v0.27.0.

### Added
- **New `BvTerm` variants** (`#[non_exhaustive]` policy, #104 — consumers
  with a `_ =>` arm are unaffected; one without must add arms):
  `BvTerm::Not`, `BvTerm::Neg`, `BvTerm::Rotl`, `BvTerm::Sdiv`,
  `BvTerm::Srem` — the five formerly derived ops, now in the closed
  fragment because each has a proven rule. The SMT-LIB front end builds
  them directly; `lowering::bvnot` / `bvneg` / `bvrotl` / `bvsdiv` /
  `bvsrem` now construct them (same signatures). The evaluator defines
  their SMT-LIB semantics directly (`a sdiv 0` is `-1` for `a >= 0` and
  `1` otherwise, `INT_MIN sdiv -1 = INT_MIN`; `a srem 0 = a`,
  `INT_MIN srem -1 = 0`; `rotl` by the amount mod the width).
- **Five proven composite rules** in the trusted crate
  (`blast_kernel::blast_bvnot`, `blast_neg`, `blast_rotl`, `blast_sdiv`,
  `blast_srem`) with `DagNode::{BvNot, Neg, Rotl, Sdiv, Srem}` and
  `encode_node` arms; `lean/BlasterDerived.lean` proves
  `blast_bvnot_bitvec` (`~~~A`), `blast_neg_bitvec` (`-A`),
  `blast_rotl_bitvec` (`A.rotateLeft (B.toNat % w)`, every width),
  `blast_sdiv_bitvec` (`A.smtSDiv B`, division by zero and
  `INT_MIN / -1` included) and `blast_srem_bitvec` (`A.srem B`), pinned
  axiom-clean in `AxiomCheck.lean`; `encode_sound`, `dag_refuted`,
  `dag_wf_spec` and `check_query_sound` are re-established over the larger
  DAG language. `node_wf` / `node_width` cover the new nodes; the gate
  budget `gateBound` / `encode_fits` is `70·w² + 70·w + 1`.
- **`ordeal-dag/v2`**: a query block that uses a derived-op node is tagged
  `ordeal-dag/v2` (`bvnot`, `neg`, `rotl`, `sdiv`, `srem`) with
  `recheck.min_version` `0.28.0`; one without them keeps `ordeal-dag/v1`.
  Readers accept both (`query::encoding_supported`), hash under the
  declared tag (`QueryDag::sha256_tagged`), and refuse a v1-tagged block
  carrying a derived node. `QueryDag::encoding` / `has_derived`.
- `lowering::expand_bv` / `expand_bool` (the v0.27.0 rewrite as one pass)
  and `lowering::rewrite_*` (the per-op rewrites, formerly the
  constructors' bodies).
- Tests: the five rules against the evaluator, exhaustively at widths
  1..=6 and sampled to 128 (`derived_rules_match_the_evaluator`); the
  rules are the rewrite gate for gate (`derived_rules_are_the_rewrite`);
  `op(a,b) ≠ rewrite(op(a,b))` refuted through `check_with_query`
  (`rewrite_equals_the_proven_rule_with_a_trusted_recheck`); the Z3
  differential of the rules through `check_with_query` at every corpus
  width (`derived_ops_differential_through_check_with_query`, `oracle`
  feature); the bundle-level negative control (`sdiv` → `udiv` fails the
  recheck); the CLI `--with-query` block with the derived nodes.

### Changed
- `Solver::check_with_query` / `ordeal check --with-query` lower the
  derived ops as nodes (`DerivedOps::Nodes`); `Solver::check` /
  `check_with_witness` / `ordeal check` keep applying the rewrite first
  (`DerivedOps::Rewrite`), so their certificates are byte-identical to
  v0.27.0 (24 fixtures, JSON and text; the four corpus digests). For a
  query where canonicalization reorders a commutative parent of the op or
  a variable first occurs inside the op's second operand, the two paths'
  CNFs differ in variable numbering (same verdict, both certified);
  switching the default is one line in `Solver::lower` and the
  maintainer's call (`docs/design/query-cnf-gap.md`, phase 5).
- `lowering.rs`'s Z3 differential (`UV-017`) now compares the rewrite
  (`expand_bv`) with Z3's native operators (the variants themselves map
  to those operators).

## [0.27.0] - 2026-10-01

**The trusted checker re-checks the query, not just a CNF** (#192 phase 4).
`ordeal_lrat::check_query` re-encodes a well-formed term DAG with the
proven encoder. `check_query_sound` states that an accepted bundle refutes
the query DAG. It ships as an opt-in `ordeal-cert/v2`; v1 bundles and
default output are unchanged. The trusted crate now fails closed on overflow
in release builds (#225).

### Fixed
- **The trusted checker fails closed on overflow in release builds** (TR-063,
  #225). The Lean proofs model overflow as failure, but release builds
  wrapped silently. `overflow-checks` is now on for `ordeal-lrat` in the
  release profile. Cost: about 1% on a 30 MB-proof query. Downstream
  workspaces should add the same override (see `docs/consuming-ordeal.md`).

**The trusted checker re-checks the query, not only the CNF** (#192,
phase 4). The proven lowering moved into `ordeal-lrat`, which gains
`check_query`: a proven well-formedness check of the term DAG, the
re-encoding through the same proven code the solver runs, and the LRAT
check against *that* CNF — `check_query_sound` has no side conditions
left. `ordeal-cert/v2` carries the query alongside the v1 pair; v1 is
untouched and default output is byte-identical to v0.26.0.

### Added
- **`ordeal_lrat::check_query`** (`kernel::check_query`, #192 phase 4):
  given a term DAG (`DagNode` list, constant bits, roots), the solver's
  compaction hints and an LRAT certificate, it checks the DAG well-formed
  (`dag_wf`), re-runs `encode` / `compact` / `map_word` / `tseitin` and
  checks the certificate against the CNF it produced, returning that CNF.
  `lean/QueryCheck.lean` proves `dag_wf_spec` (the Rust check returns
  `Ok` iff the Lean `DagWF` predicate holds and every width fits `usize`)
  and the capstone `check_query_sound` (an accepted run ⟹ no assignment
  to the DAG's variables makes every root true), composed from
  `dag_wf_spec`, `encode_sound`, `compact_sound`, `tseitin_refutes_outputs`
  and `lrat_check_sound` through phase 3's `dag_refuted`; both pinned
  axiom-clean in `AxiomCheck.lean`, each with a negative control recorded
  in `docs/design/query-cnf-gap.md`.
- **`ordeal-cert/v2`** (`cert_bundle.rs`, `cert-bundle` feature): the v1
  envelope plus a `query` block (`ordeal-dag/v1`: nodes as `[op, args…]`,
  constant bits, roots, hints, `sha256`) and `format: "ordeal-cert/v2"`.
  `QueryCertificate::to_cert_v2` / `from_cert_v2` (all three hashes
  verified before returning) / `QueryBundle::recheck` (the trusted
  `check_query`, plus a check that the re-encoded CNF is the carried one).
  Flipping one constant bit of the query fails the recheck while the CNF
  and the proof are untouched; a stale query hash fails at parse.
- **`Solver::check_with_query`** and `ordeal::query` (`QueryDag`,
  `QueryCertificate`, `QueryCheckResult`, always compiled): the opt-in
  entry that returns the certificate together with the lowered query,
  re-checked by the trusted crate before `Unsat` is returned.
- **`ordeal check <f> --format json --with-query`**: the unsat certificate
  also carries the `query` block (same fields and hash as the bundle).
  JSON only; without the flag the output is byte-identical to v0.26.0.
- rivet: TR-062 / VER-062 / VE-052 / VV-109.

### Changed
- **The proven lowering lives in the trusted crate.**
  `crates/ordeal/src/blast_kernel.rs` moved to
  `crates/ordeal-lrat/src/blast_kernel.rs` (a `#[path]` submodule of
  `kernel.rs`, so Charon/Aeneas translate checker and lowering as ONE unit
  into `lean/Kernel.lean`: `kernel.*` and `kernel.blast_kernel.*`);
  `ordeal::blast_kernel` re-exports it and keeps the solver-side
  differential tests. `lean/regen.sh` has one mode (`kernel`; `all` /
  `blaster` are aliases), `BlastKernel.lean` is gone, and the thirteen
  `Blaster*.lean` developments only changed their `import` and
  `namespace` lines (no theorem restated). `ordeal-lrat` still declares
  no dependencies.
- `BundleError::WrongFormat`'s message no longer hard-codes v1 (the v2
  reader uses it too).

## [0.26.0] - 2026-10-01

**Every query is lowered through proven code** (#192, phase 3). A proven
term-DAG encoder and a proven folding/hashing pass now run in the solver.
`dag_refuted` states that a CNF the checker accepts a refutation for comes
from an unsatisfiable term DAG. Output is byte-identical to v0.25.0, and
lowering is 1.1-1.85x slower.

**The solver's lowering is proven from the term DAG to the CNF** (#192,
phase 3). A proven DAG encoder and a proven folding + hashing pass replace
the phase-2 replay bridge; the CNF is now produced by the proven Tseitin
encoder; and one theorem states that a certificate the checker accepts
refutes the query's term DAG, not only the CNF. What the solver decides is
unchanged: output is byte-identical to v0.25.0.

### Added
- **A proven term-DAG encoder** (`blast_kernel::encode`, #192 phase 3).
  The input is a topologically ordered DAG of `blast_kernel::DagNode`s
  (the closed `term.rs` fragment); the encoder calls the Lean-proven rule
  for every node. `lean/BlasterDag.lean` defines the DAG's semantics
  directly over Lean `BitVec` (`dagSim`) and proves `encode_sound`: under
  every primary-input assignment, every node's word denotes its value and
  every asserted output literal is its root's boolean value.
- **A proven folding + structural-hashing pass** (`blast_kernel::compact`).
  It rebuilds the raw arena with the shipped `Aig::and` folds and shares
  gates through hints that it checks (`hint_matches`); a wrong hint costs
  a duplicate gate, never a wrong value. `lean/BlasterCompact.lean`
  proves `compact_sound` for any hints.
- **The query→CNF capstone** `dag_refuted` (`lean/BlasterCapstone.lean`):
  `encode` + `compact` + `map_word` + `tseitin` + an accepted LRAT
  certificate ⟹ no input assignment satisfies the DAG's roots — composed
  with `lrat_check_sound`. `dag_refuted_raw` is the same without
  compaction. All new capstones are pinned axiom-clean in
  `AxiomCheck.lean`, each with a negative control recorded in
  `docs/design/query-cnf-gap.md`.
- Structural frame lemmas for every blast rule that lacked one
  (`lean/BlasterFrame.lean`).

### Changed
- **The solver lowers through the proven encoder** (#192 phase 3). The
  canonicalized assertions become a hash-consed term DAG (`dag.rs`,
  untrusted glue), `blast_kernel::encode` builds the AIG, the untrusted
  `dag::strash_hints` reproduces the strash decisions, `blast_kernel::compact`
  folds and hashes, and `blast_kernel::tseitin` emits the CNF. The phase-2
  replay bridge (`blast/mod.rs`) and `cnf.rs`/`aig.rs` are out of the
  production path and serve the per-family differentials and the
  gate-identity tests. The shipped CNF and certificate bytes are
  unchanged: `ordeal check --format json` is byte-identical to the
  v0.25.0 binary on all 24 fixtures, and the `cnf_gap_digest` digests over
  1211 queries (44.6 M clauses) are identical to the phase-2 record.

## [0.25.0] - 2026-10-01

**The solver runs the Lean-proven blast rules** (#192, phases 1 and 2).
The CNF encoding is proven satisfiability-preserving, and the duplicate
rule bodies are gone. What the solver decides is unchanged: output is
byte-identical to v0.24.0. Encoding is 11-19% slower on gate-heavy queries.

### Added
- **Tseitin satisfiability preservation, proven** (#192 phase 1).
  `blast_kernel::tseitin` mirrors `cnf::tseitin` clause for clause (a
  differential test pins it). `lean/BlasterTseitin.lean` proves
  `tseitin_sat_preserving` — an input assignment that satisfies every
  asserted AIG output satisfies the emitted CNF — over Sound.lean's own
  CNF semantics, and `tseitin_refutes_outputs` composes it with
  `lrat_check_sound`: an accepted certificate against the encoded CNF
  refutes the circuit. Axiom-clean, pinned in `AxiomCheck.lean`.
- **Gate identity, tested.** For every mirrored rule at widths 1..=16 the
  reference AIG, rebuilt node by node through `aig::Aig::and` (folding +
  hashing), is node-identical to the shipped rule's AIG.
- **CNF-size benchmark** of the shipped blaster with no simplification,
  folding only, and folding + hashing (`docs/design/query-cnf-gap.md`).

### Changed
- **The solver runs the proven blast rules** (#192 phase 2). The term walk
  in `solver.rs` now calls `blast_kernel::blast_*` — the Aeneas-translated,
  Lean-proven rules — at every arm, through a bridge (`blast/mod.rs`) that
  runs a rule on a scratch reference arena and replays it node by node into
  the shipped `aig::Aig` via `Aig::and` (folding + hashing, unchanged). The
  duplicate rule bodies in `blast/{arith,bitwise,shift,muldiv,structural}.rs`
  are deleted; those modules are one-line bridges that keep the per-family
  evaluator differentials and the Kani harnesses on the code that runs.
  The shipped CNF and certificate bytes are unchanged (the `cli_baseline`
  fixtures and a 1211-query digest over the bench and oracle corpora are
  byte-identical before and after; `docs/design/query-cnf-gap.md` has the
  blast+Tseitin timing). Still unproven: the walk, the folding and hashing
  inside `Aig::and`, canon, lowering, the sliver and the front ends.
- **Kani harnesses target the proven rules directly** (`blast/proofs.rs`):
  each harness builds the rule on the reference arena and simulates with
  the kernel's own fold. Harnesses through the replay bridge do not
  terminate under CBMC (a literal read back out of a reallocated `Vec` is
  opaque to its constant propagation, so every fold in `Aig::and` becomes
  a symbolic branch); the bridge and the shipped fold/hash are covered by
  the gate-identity tests and the byte-identity digests instead. The tier
  lists are unchanged; `kani.yml` also triggers on `blast_kernel.rs`.
- **The reference XOR gadget is `aig::xor`'s shape** — `(x & !y) | (!x &
  y)`, three gates in the shipped order. It was `(x | y) & !(x & y)`: the
  same function, a different circuit, so the model's CNF was not the
  shipped CNF. The gadget proof was redone; every downstream theorem is
  unchanged (the gate count is still three).
- `smtlib.rs` / `lowering.rs` module docs no longer say `rotate_left` is
  exact only at widths 8/32/64 — it has been exact at every width since
  #182.

## [0.24.0] - 2026-09-30

**Proof and evidence depth.** The shift and rotate proofs now hold at every
bit-width. A release's test evidence comes from its own CI run. ordeal
records its own certificates and supply chain in rivet. Kani proves the
light width-32/64 rules on CI. What the solver decides is unchanged.

### Added
- **ordeal records its own evidence with its own rivet types** (TR-058,
  #191).
  - The `ordeal-certificate` and `supply-chain` schemas are now loaded.
  - Two re-checked `ordeal-cert/v1` bundles, at widths 12 and 24 (the
    #182 class), are stored under `evidence/certs/`. Each is pinned by
    sha256 and regenerates byte-identically from its recorded recheck
    command, the new `cert_bundle_smt2` example.
  - The v0.23.0 release is recorded: 7 signed assets, each with its SLSA v1
    provenance and the SBOM components.
- **Kani proves the light width-32/64 rules again** (#169, TR-046).
  - Light rules at widths 32 and 64 are in a new nightly `wide` tier, one
    job per harness. Before, `xor_32` didn't finish in 88 min.
  - The cause was CBMC's default 64-byte limit on array field sensitivity.
    A width-32 `Word` is 128 bytes, so symbolic execution of the real rule
    blew up. The tier raises the limit with `--cbmc-args`. The harnesses
    and their assertions are unchanged.
  - On CI (dispatch run 36759511157) 8 of them are proven: and/or/xor/add/sub
    at width 32, and and/or/xor at width 64, in 2–9 minutes per job.
  - `add_64` and `sub_64` complete locally (about 17 minutes, 5.3 GB), but
    the CI runner cancelled both after about 32–35 minutes. They stay
    unscheduled, with that reason recorded, until they get a bigger runner
    or a lighter encoding.
- **Test results are release evidence** (TR-057, #203).
  - CI runs the test suite through cargo-nextest with JUnit output.
    `scripts/junit_to_rivet.py` maps each test to the rivet measures named
    by its `// rivet: verifies <ID>` markers, and CI uploads the result.
  - A marker that matches no test fails CI. Markers the default run can't
    cover are listed, with reasons, in `scripts/junit_to_rivet.skip`.
  - The release gate downloads those results from the tagged commit's own
    main CI run. It fails on any failed result, or if an in-scope measure
    that runs `cargo test` has no result. `rivet import-results` ingests
    the results.

### Fixed
- **Removed the 9 unsynced rivet externals** (#191). They were never synced
  and ordeal made no outbound links into them. Their unprefixed IDs also
  produced false cross-repo backlinks (rivet#1015).
- **Shift and rotate proofs now cover every width** (#201). The Lean
  theorems `blast_shl_bitvec`, `blast_lshr_bitvec`, `blast_ashr_bitvec` and
  `blast_rotr_bitvec` assumed a power-of-two width (`2 ^ stages = w`); at
  any other width they said nothing, and the Lean-proven reference copy of
  the blaster (`blast_kernel.rs`) rotated wrongly there for amounts `>= w`
  (e.g. width 3, `a = #b001`, `b = #b100`: reference `#b001`, SMT-LIB and
  the shipped blaster `#b100`). The reference copy now mirrors the shipped
  blaster exactly — `ceil(log2 w)` stages computed by a halving loop
  (proved exact), the out-of-range test over the amount bits above the
  stages, and `rotr` reducing the amount mod `w` with `blast_urem` at
  non-power-of-two widths — and the four theorems take only `0 < w`: no
  width hypothesis remains. The rotate capstone lives in the new
  `lean/BlasterRotr.lean` (it composes the barrel with the divider);
  `AxiomCheck.lean` pins all four capstones axiom-clean. The mirror-to-real
  differential compares `rotr` on its full amount domain at every width,
  and a new test pins the mirror's stage count against the shipped formula
  and `is_power_of_two`. No change to what the solver decides.

## [0.23.0] - 2026-09-30

**Trust-integrity release** (#184–#189). Every claim ordeal makes about
what is checked is now either checked or stated exactly. No change to what
the solver decides at any width, except that a release-build `check_cnf`
`Sat` is now re-checked by the trusted kernel.

### Fixed
- **Supply chain and portability** (TR-055, #189).
  - Every release and CI tool is pinned. CI and the release now use the same
    `cross` revision, so CI tests the tool that builds the shipped aarch64
    binaries.
  - A macOS CI job builds and runs the binary on every change.
  - `ordeal` now requires `ordeal-lrat = "=X.Y.Z"`, enforced in CI. A caret
    requirement let consumers pair the solver with an untested checker
    patch.
  - Releases publish the `wasm32-wasip2` component inside the signed sums.
    It must build byte-identically twice, and the wasm-native differential
    runs on the exact published bytes.
- **Gates that could pass while checking nothing now fail closed** (TR-052,
  #187):
  - The verification-citation checker crashed on string-shaped `steps` yet
    exited 0. It also read only one artifact file. It now reads every
    artifact file, checks positional filters and `--test` targets, and exits
    non-zero on any error. It immediately found two citations that ran zero
    tests (UV-016 and UV-018), now repointed. The `ite` unit test now also
    covers what UV-016 claims: exhaustive at width 8, randomized at 32 and 64.
  - The fuzz target gains a semantic oracle. Every `unsat` with at most 16
    declared bits is brute-forced through the evaluator, which shares no
    code with the bit-blaster. With the pre-#182 shifter it finds the bug.
  - The dependency-freedom check now counts build-dependencies and matches
    exact crate names.
  - The fuzz job fails if the fuzz crate or its target list is missing.
  - The exhaustive float-to-int trap test (VER-019) now runs nightly.
- New read-only `Solver::assertions()` and
  `smtlib::assertions_at_check_sat`, used by the semantic fuzz oracle.
- **Nothing in a release runs before the release gate** (TR-053, #186).
  - A new first job checks three things: the tagged commit is on main, its
    CI run succeeded, and the rivet V-closure gate passes. Every other job
    depends on it, so builds, cosign signing and the SLSA attestation all
    come after it.
  - crates.io publishing moved into the release workflow as its last job. It
    used to run on the tag push independently, and v0.22.0 reached crates.io
    before its gate ran.
  - `v*` tags can no longer be moved or deleted, and only admins can create
    them (repository rulesets).
  - A CI check enforces the job order.
- **Trust claims now match what is proven** (#185). The Lean-proven
  reference blaster is now compared with the blaster the solver runs, on
  every op. The comparison is exhaustive at widths 1 to 8 and sampled up to
  128 (TR-051). The only width limit on the comparison: at non-power-of-two
  widths, the reference `rotr` is wrong for amounts at or above the width,
  and its Lean theorem assumes a power-of-two width. That gap is documented
  and tracked in #201.
- **Verification evidence is recorded, not asserted** (TR-054, #188).
  - New error rules require every software and unit verification measure to
    carry a recorded verdict. Nine were `verified` with no result, and all
    nine were re-executed and recorded.
  - Six unit verdicts that pre-dated the code they cover were re-run.
  - CI now fails a PR commit that combines `Trace: skip` with
    `Implements`/`Verifies` trailers, which silently cancelled them. Orphan
    commits and broken references fail too. An opt-in commit-msg hook
    enforces the same rule locally.
  - Eight roadmap features are now verified by their real measures, not only
    by the phase review.
- **`Solver::check_cnf` now re-checks a `Sat` model in release builds**
  (TR-050, #184). The documented self-check was a `debug_assert`, so release
  builds returned the SAT assignment unchecked. The model now goes through
  `ordeal_lrat::check_sat`, the trusted kernel, before return. A rejected
  model degrades to `Unknown`.

## [0.22.1] - 2026-09-30

**Soundness fix** (TR-049; issue #182). Upgrade is strongly recommended.

### Fixed
- **Shifts and rotations at non-power-of-two widths were mis-encoded**
  (`bvshl`, `bvlshr`, `bvashr`, `rotate_left`, `rotate_right`, and the
  `bvrotl` lowering). This affected every published release from 0.2.0
  through 0.22.0: the library API since 0.2.0, and the `ordeal check` CLI in
  every release that has it. (An earlier draft of this entry said 0.8.0; that
  was only the oldest CLI tested.)
  - The barrel shifter used too few stages at widths such as 3, 5, 12 or 24.
  - Release builds could answer `unsat` to a satisfiable query, *with a
    certificate that re-checks*: the checker certifies the CNF it is given,
    and the CNF was the wrong encoding.
  - The SMT-LIB front end also did not reduce constant rotate amounts
    modulo the width.
- Widths 1, 2, 4, 8, 16, 32, 64 and 128 are unaffected. Their encoding is
  unchanged.

### Verification
- A new exhaustive test covers every width from 1 to 7, with randomized tests
  at every width from 9 to 128.
- The Z3 differential now runs at widths 3, 5, 8, 12, 24, 32 and 64
  (previously 8, 32 and 64).
- Two new differential fixtures cover `lshr` at width 24 and a rotate
  round-trip at width 5.
- Negative controls: with the old stage count, both the exhaustive test and
  the differential fail.

## [0.22.0] - 2026-09-25

**Released through a full ASPICE V-closure gate** (TR-046, TR-047; issues
#153, #169). No change to what the solver decides or emits: the crates and
the CLI behave exactly as in 0.21.0. This release changes how a release is
allowed to happen, and makes the verification layers complete.

### Added
- **Full, level-matched ASPICE V-closure is the release gate** (TR-047).
  `schemas/ordeal-v-closure.yaml` adds one rule per level at severity error:
  SWE.2 allocation, SWE.3 refinement, SWE.4/5/6 verification, SYS.3
  allocation, SYS.4/5 verification. The release job runs `rivet validate`
  (the whole graph) and `rivet release status <tag>` (the scope) before it
  publishes anything. Both are needed: release status only sees its own
  scope.
- The architecture model now covers everything that ships:
  - five new components (front ends, evidence formats, consumer libraries,
    release pipeline, verification infrastructure), with designs and unit
    verifications;
  - every requirement allocated to at least one component;
  - a system architecture;
  - integration verification for every component and system element.
- ordeal's own tools come from a pinned **varve layer** (`varve.toml`,
  2026.09.15). The release job installs varve through a verified path and
  gets rivet from the layer. A `varve-pin` CI job checks on every change
  that the pin resolves.
- `examples/quickstart.rs`: the README's Rust starter, run in CI.

### Fixed
- **The Kani proof layer completes again** (TR-046, #153). It had not
  completed since 2026-07-16. The harness tiers are now defined once in
  `scripts/kani_tiers.sh` with a coverage gate, and the heavy harnesses run
  as separate jobs. Only harnesses measured to finish are scheduled; the
  rest are listed as unscheduled with their measured reasons (#169).

### Changed
- README rewritten as an introduction: what ordeal answers, how to get it
  (varve, cargo, release binaries, Bazel), and a quick start.
- `rivet validate`: 58 warnings → 0. The 57 cross-references that existed
  only in prose are typed `traces-to` links.


## [0.21.0] - 2026-09-24

**The SAT direction closes: proven, and shipped at the command line**
(TR-039/040/044/045; issues #161, #162; rivet#988/#991). The witness the
API gained in 0.20.0 is now machine-checked in Lean and emitted by the
dependency-free binary, so both verdict directions are evidence for every
consumer — and the proof found (and CI now gates) an axiom that had
silently re-entered the trusted model.

### Added
- **The SAT witness checker is machine-checked** (TR-044, #161 — the half
  of #133 deferred at the TR-038 design): `lean/SatWitness.lean` proves,
  over the Aeneas-regenerated model and in `Sound.lean`'s own vocabulary,
  `check_sat_sound` (an accepted witness satisfies every clause of the
  actual CNF argument — hence `check_sat_satisfiable`, not `unsat`),
  `check_binding_sound` (bit `k` of an advertised model value *is* the
  truth value of the signed literal it is bound to) and
  `verdicts_exclusive` (no CNF has both an accepted LRAT refutation and an
  accepted witness). Zero `sorry`; `AxiomCheck.lean` pins all three to
  `[propext, Classical.choice, Quot.sound]`.
- **CI gates axioms in the generated models.** The proof surfaced that
  `clause_satisfied`'s `unsigned_abs()` call had put an opaque `axiom`
  into `Kernel.lean` (TR-038 re-introduced it; nothing caught it because
  `AxiomCheck` only sees axioms reachable from pinned theorems). The scan
  now goes through `lit_var` like `check_binding` — the one logic line
  changed in the trusted kernel — and a new step after regen fails on any
  `^axiom` line in either generated model.
- **The SAT witness ships in the CLI** (TR-045, #162 — a field finding from
  rivet's witness ingestion, rivet#988/#991): `ordeal check --format json`
  on `sat` now carries `certificate.clauses` plus a `witness` block (the
  full assignment as `bitstring-lsb-var1`, the per-variable bit map, and
  both content hashes), byte-identical to the `ordeal-cert/v1` witness the
  API emits — so a consumer of the released binary re-establishes a `sat`
  the same way it re-establishes an `unsat`, with `ordeal_lrat::check_sat`
  + `check_binding` and zero trust in the process. Text mode is unchanged
  on stdout (a witness note goes to stderr). Every CLI `sat` is now only
  printed after the trusted recheck (it degrades to `unknown` otherwise).
- **In-tree SHA-256** (`ordeal::sha256`, FIPS 180-4 known answers +
  differential against `sha2` on every padding boundary in `cargo test`)
  so the witness hashes ship in the **dependency-free default binary** —
  the option chosen on #162 over pulling `sha2`/`serde_json` into the
  shipped closure. Integrity only; the soundness argument is unchanged.

### Changed
- `SatCertificate`, `WitnessCheckResult`, `SatRecheckError`,
  `Solver::check_with_witness` and `smtlib::solve_str_with_witness` are no
  longer behind `cert-bundle`; they live in the always-compiled
  `ordeal::witness` module (re-exported from `cert_bundle` and the crate
  root, so 0.20.0 paths keep compiling). `cert-bundle` no longer depends on
  `sha2`.

## [0.20.0] - 2026-09-24

**Execute what we ship, and both verdict directions become evidence**
(TR-037/038/039/040/041/042/043; issues #132, #133, #135–#141, #143, #144,
#146). Shaped by the 2026-09-16 four-agent consistency sweep (build-vs-test,
claims-vs-reality, gate potency, citation rot) and three varve field asks.

### Added
- **Re-checkable SAT witness** (TR-038, #133): `Solver::check_with_witness`
  returns a `SatCertificate` — model + CNF + full assignment + bit map —
  validated by the trusted `ordeal-lrat` crate (`check_sat`,
  `check_binding`) BEFORE `Sat` is returned, symmetric with the LRAT gate.
  Both verdict directions now re-check against the same carried CNF. The
  `ordeal-cert/v1` SAT bundle gains an optional, hash-verified `witness`
  block (rivet 0.32.0 tolerates it); a lying model is caught semantically.
  The Lean statement for `check_sat` rides v0.21.0.
- **`--format json`** (TR-037, #132): structured verdicts for `check` and
  `verus`; on unsat the JSON carries the full CNF + LRAT pair, so the
  output is itself re-checkable evidence.
- **musl release builds** beside gnu (TR-039, #143) and a **CycloneDX SBOM**
  inside the cosign-signed `SHA256SUMS.txt` (TR-040, #144).
- **CycloneDX VEX** (TR-043, #146) for the shipped closure — generated from
  the tag's own lockfile, bom-linked to the SBOM, recording the advisory-db
  commit; never auto-judged; weekly re-audit opens an issue, re-issues are
  new signed assets. `cargo-deny` blocks on the shipped closure.
- **Fuzz crate** with a soundness oracle (#139): every fuzz-found verdict,
  both directions, must re-check. Its first 30 s found a real panic (below).

### Fixed
- **API-reachable panic**: a name declared at two widths (duplicate
  `declare-const`, or `Var{a,32}` + `Var{a,8}` via the API) slipped past
  per-term validation into a blaster width assert. `Solver::validate` now
  enforces one width per name (→ `Unknown`, per contract); the parser rejects
  width-changing redeclaration and malformed declarations. Fuzz-found.
- A Linux-only EPIPE race in the CLI test harness.

### Changed — gates
- The required wasm32 job now **executes** the component under wasmtime and
  demands byte-identical verdicts, models and certificates vs native
  (TR-041, #135); every release leg solves a certified unsat; the aarch64
  musl leg runs its assert under qemu; repro compares shipped configs.
- **Axiom cleanliness is a gate** (TR-042, #137): `lean/AxiomCheck.lean`
  pins the axiom list of the soundness chain and blaster capstones.
- `cert-bundle` compiles in a blocking job; the sorry guard's scope is
  tree-derived and exit-code-honest; CaDiCaL joined the required contexts
  (8); examples execute; benches build; rivet citations are checked in CI
  (VER-016/017 had cited commands that ran zero tests); Bazel runs its
  tests; Kani's nightly wider tier is real. Five stale doc surfaces
  re-aligned with shipped reality, drift guard extended.

### Scope
- TR-032 (seed portfolio) moved to backlog with no release: its
  measure-first activation has never fired; it re-enters a release with a
  consumer measurement.

## [0.19.0] - 2026-08-20

**TCB deepening: drift made unrepresentable, and a second mechanisation
run adversarially** (FEAT-scope: TR-034, TR-035, TR-036, TR-033
verification; issues #48, #47, #120, #116 tail). The releases's theme is
the verification-approach sweep: generation over checking, independence
used adversarially.

### Changed
- **The trusted Lean models are build products, never committed**
  (TR-034/VER-031, #48): `lean/Kernel.lean` and `lean/BlastKernel.lean`
  left the tree; the required Lean CI job regenerates both from the Rust
  sources (Charon/Aeneas pinned once, in `lean/toolchain-pins.env`)
  before every proof build. A proof about a stale model is now
  unrepresentable — and the previously UNGUARDED blaster model drift
  surface is closed by construction. The #44 drift workflow retired via
  an ordered branch-protection swap (never weaker at any commit).
  One-time mutation demonstrations recorded: a fail-open `check_rup` and
  an xor→or `blast_kernel` mutation — one line each, no manual model
  step — each turned the required Lean job red at exactly its own proof
  development.
- CI: the regenerating Lean job runs warm in ~28 s (three stacked cache
  defects found and fixed: `nix run` leaves no GC root; exact-key cache
  hits skip saves; PR-branch caches are invisible to main).

### Added
- **Adversarial dual-mechanisation differential** (TR-035/VER-033, #47):
  ordeal's Aeneas-proven checker differenced against Lean core's
  independently verified `Std.Tactic.BVDecide.LRAT.check` on a
  deterministic 48-pristine + 16-mutant corpus (`examples/
  dump_lrat_corpus.rs`, `lake exe diffcheck`), gated in CI — any verdict
  disagreement is a hard error. The differential immediately surfaced
  two real LRAT spec ambiguities (Lean core resolves hints positionally,
  ignoring declared step ids; its formula loader preloads original unit
  clauses) — both sides sound, ordeal strictly stricter, both documented
  in `lean/DiffCheck.lean` rather than papered over.
- **CLI version baseline** (TR-036/VER-032, #120, org survey
  pulseengine.eu#167): `--version`/`-V`/`version` print `ordeal <semver>`
  and exit 0; unknown flags keep the strict exit-2 reference behaviour;
  the help banner's honesty text is pinned by test; the release workflow
  asserts each freshly built native binary self-reports exactly the
  tagged version (first exercised by this release).
- TR-033 (cosign-signed checksums, shipped v0.18.0) verified against the
  published assets: `cosign verify-blob` Verified OK; varve layer
  2026.08.2 re-added ordeal signed.

### Scope
- TR-032 (seed-portfolio parallelism) deferred to v0.20.0 by explicit
  decision — its measure-first activation condition has not fired.

## [0.18.0] - 2026-08-08

**Consumer scale-out: the BMC practical-k envelope, the measured caching
rejection, and rivet ingestion demonstrated** (FEAT-015; TR-030, TR-031,
TR-009 closure; issues #112, #57, #116; rivet#693 Part 2, spar#350). The
release shaped by the 2026-07-29 asks sweep — everything consumer-pulled.

### Added
- **BMC practical-k envelope** (TR-031/VER-028, #111, spar#350): a
  `#[doc(hidden)]` BMC corpus (`bmc_corpus.rs` — queue-overflow and
  two-lock-deadlock shapes over the closed fragment) plus the two-lane
  criterion bench `benches/bmc.rs`. Measured certified end-to-end (macOS
  arm64): queue shape crosses 1 s around k ≈ 90, 2.53 s at k = 128 (own
  core) vs 2.00 s (cadical accelerator); deadlock shapes stay under
  ~275 ms through k = 96 — where the accelerator LOSES on fixed
  DIMACS/proof-file overhead. Seeded defects go SAT with replayable
  schedules; every UNSAT leg re-checks offline.
- **rivet ingestion demonstrated against a released rivet** (TR-030/
  VER-029): rivet v0.31.0+ ships the `ordeal-certificate` artifact type
  (rivet#693 Part 2, rivet PR #743). The new
  `examples/rivet_ingestion.rs` produces a bundle from a live solve,
  re-ingests it the way rivet does (hash-verified parse + `recheck()`),
  proves structurally tampered proof/problem payloads are rejected at
  ingestion, and emits a fixture that released rivet 0.32.0 validates
  clean — with the never-re-checked negative failing the
  recheck-gates-verifies rule. The TR-025 evidence spine is closed
  end-to-end.
- **Keyless cosign signing of release checksums** (#116, TR-033, varve):
  the release workflow now signs `SHA256SUMS.txt` via Sigstore keyless
  OIDC, publishing `.cosign.bundle`/`.sig`/`.pem` — the org Track-A
  standard, unblocking ordeal's re-entry into varve toolchain layers.
  This release is the first signed one.
- **Consumer parallelism guidance + compile-time `Send + Sync`
  guarantee** (#111): `docs/consuming-ordeal.md` documents the
  parallelize-across-queries model with the measured envelope; a
  compile-time assertion pins every API type `Send + Sync` so the
  guarantee cannot silently regress.

### Changed
- **TR-009 term-graph caching: REJECTED with data** (#113, closing #57's
  remainder): at BMC k = 128 the entire frontend (canon + blast +
  Tseitin) is 7.6 ms of a 2,555 ms certified solve (0.3 %) — caching
  addresses work that is not where the time goes. Recorded in the rivet
  graph; re-openable only with a workload where the frontend share is
  material.
- Seed-portfolio parallelism parked as TR-032 (measure-first activation;
  certificate-nondeterminism concession documented in the consumer
  guide).
- `Solver` internals: shared `lower()` / `decode_and_check()` split, and
  a `#[doc(hidden)]` `check_with_cadical` yardstick entry (TR-004 role
  unchanged: never load-bearing).

## [0.17.0] - 2026-07-29

**Certificate as evidence + the optional CaDiCaL accelerator** (FEAT-011,
TR-025, TR-004/VER-008; issues #91, #57-adjacent). The certificate becomes
audit-grade evidence consumable outside this repo, and TR-004's reserved
CaDiCaL option is real — held to the identical soundness contract.

### Added
- **`cadical` feature — the optional CaDiCaL accelerator** (TR-004,
  VER-008). `sat_cadical::solve` runs CaDiCaL 2.1.3 (vendored hermetically
  by cadical-sys; native-only, never load-bearing, never on the wasm path)
  and returns `Unsat` **only** with an LRAT proof the verified checker
  accepted, `Sat` only with a self-checked model. The load-bearing detail:
  CaDiCaL emits standard LRAT numbering only via DIMACS input (its parser
  reserves ids 1..=n for the originals; the incremental add() API interleaves
  derived ids and the checker rightly rejects those proofs), so the CNF goes
  in through a temp DIMACS file. Three-way parity executed (VE-019/VV-041):
  own core vs CaDiCaL vs Z3 on 150 corpus queries + 200 random CNFs — zero
  disagreements. CI gains a blocking `cadical` job; the oracle job runs the
  three-way parity.
- **`ordeal-cert/v1` bundle serialization** (`cert-bundle` feature, #107):
  `Certificate::to_cert_v1`/`from_cert_v1` with both content sha256s
  verified before parsing returns (integrity before mathematics), and
  `UnsatBundle::recheck()` for offline re-validation.
- **rules_ordeal v0.1.0** (separate repo, pulseengine/rules_ordeal):
  hermetic `ordeal_check`/`ordeal_verus_check` Bazel test rules over a
  sha256-pinned ordeal release download; a non-`unsat` verdict fails the
  gate. The rivet-ingestion leg of TR-025 is split to TR-030 (v0.18.0),
  blocked on rivet#693.
- **Criterion latency benchmarks** (#106, VER-010/VE-018): the honest
  two-lane numbers — certified ordeal vs unchecked Z3 — including the
  concessions (Z3 wins genuine search 42x on the srem VC).

### Falsification
This release is wrong if: the `cadical` feature can surface an `Unsat` whose
LRAT proof `ordeal_lrat::check` did not accept; or the default build's
dependency tree contains anything beyond `ordeal-lrat`; or an `ordeal_check`
Bazel gate passes on a file whose verdict is not `unsat`; or a tampered
ordeal-cert/v1 bundle (proof or problem) survives `from_cert_v1`.

## [0.16.1] - 2026-07-23

**Patch: the unsigned twin of #97** (issue #101, synth). v0.16.0 fixed the
derived `bvsrem` lowering; direct users of the native `BvTerm::Urem` enum
still hit the restoring divider's remainder, so a urem-vs-multiplicative VC
stayed exponential (synth's `verify_i32_rem_u`: over 7 m 48 s, killed).

### Fixed
- **The native `Urem` blast rule is multiplicative**: `a − (a udiv b)·b` at
  the circuit level — exact for all inputs including /0 with no special case
  (`a udiv 0` is all-ones; `all-ones · 0 = 0`). Measured on synth's VC shape:
  over 7 m 48 s → **UNSAT in 5.2 ms**. The term-level op stays native.
- **The Lean proof moved with the encoding**: `blast_urem_bitvec` re-proven
  against the new composition, same headline (`denotes A % B`, all widths),
  via the new `umod_eq_sub_smtUDiv_mul` identity (all divisors, including 0).
  The capstone's proof-coupling held: the encoding change broke exactly the
  changed rule's proof, and shipped only re-proven.
- #101 regression guard added beside the #97 one (the VC shape under a 10 s
  deadline, ~2000x headroom).

### Falsification
Wrong if: either VC-shape guard (#97 signed, #101 unsigned) exceeds its
deadline; or any `Blaster*.lean` theorem acquires a `sorry` (CI budget).

## [0.16.0] - 2026-07-23

**The #97 regression fix + migration ergonomics** (TR-029, issues #97/#71/#57).
Anchored by a real consumer report: synth's srem trap VCs went <1 s (0.9.1) to
>240 s (0.12.0), turning a 41 s CI suite into a 6 h hang.

### Fixed
- **`bvsrem` VCs against multiplicative consumer models hung** (#97). v0.10.0
  rewired `lowering::bvsrem` through the restoring divider's remainder;
  consumers model `rem_s` multiplicatively (synth's `Sdiv+Mls`, loom's
  WASM-spec form), so every srem equivalence VC became a divider-vs-multiplier
  cross-circuit proof. Measured: UNKNOWN at a 15 s deadline → **UNSAT in
  5.3 ms** with the multiplicative form restored. `bvurem` stays native and
  `bvsdiv` multiplier-free; **TR-022's "no derivation instantiates a Mul"
  claim is partially retracted for `bvsrem`, deliberately** — the shape is now
  pinned in both directions by `div_rem_derivation_shapes_are_deliberate`,
  plus a VC-shape regression guard under a 10 s deadline.
  *Why the v0.10.0 gate missed it: exhaustive value tests drive constants
  (which never search) and the Z3 differential checks verdicts, not time.*

### Added
- **`Solver::check_with_deadline(timeout_ms)`** — wall-clock twin of
  `check_with_limit`; exhaustion is a conservative `Unknown`, checked at the
  per-conflict site so propagation-decided queries never abandon (#71a).
- **`Solver::prove_equiv_sliver(a, b)`** — one-call equivalence over extended
  terms with the sliver's congruence in force (#71b).
- **`sliver::eval_const(t)`** — ground-term evaluation that *refuses*
  interpretation-dependent terms via dual-fill detection, rather than silently
  returning the total-model fill (#71c). `SliverModel` gains `base_fill`.
- **LRAT-proof trimming** (#57 item 1): refutation-unreachable steps dropped at
  emission; certificates still checker-validated before `Unsat` returns.
  Measured honestly: 1–2% on current trace shapes (PHP(4,3) trims nothing) —
  real, safe, small; bigger wins await clause-DB churn or bulk re-checking.

### Moved (logged scope decisions)
Term-graph caching + the criterion benchmark (TR-009 remainder), and the
CaDiCaL-parity + Z3-benchmark measures → v0.17.0.

### Falsification
Wrong if: the srem VC-shape guard exceeds its 10 s deadline (the cross-circuit
regression returned); a deadline-bounded check ever returns a wrong verdict
instead of `Unknown`; `eval_const` returns a value for a base-array-dependent
read; or a trimmed certificate fails `recheck()` or exceeds its raw size.

## [0.15.0] - 2026-07-22

**P12 — the assurance capstone: Lean-verified bit-blaster** (FEAT-012 /
TR-027, issue #68). Every bit-blasting rule in the closed fragment now
carries an **unbounded Lean 4 proof** — the encoder joins the checker in the
formally-verified core, and the pipeline's soundness argument no longer leans
on Kani-bounded evidence.

### Added
- **All 27 rules proven against `BitVec` semantics for every width**, stated
  about the Aeneas-generated translation of the blaster model
  (`lean/BlastKernel.lean`, pinned Charon+Aeneas via `regen-blaster.sh`):
  bitwise, add/sub, all eight comparisons, eq/ne, ite, the four structural
  rules, the four shifts, the multiplier, and the divider. Six proof
  developments (~7,400 lines), total-correctness WP (no panic, no
  divergence), exact gate counts proven as length equalities.
- **The divider's w-bit trick is now a theorem.** The Rust comment's
  soundness argument — the shifted-out top bit alone decides the (w+1)-bit
  compare, and the w-bit modular difference is exact because `rem < divisor`
  bounds it below `2^w` — is machine-checked (`pDivGeStep_eq_decide`,
  `pDivRemStep_denotesBits`). Division-by-zero is proven precisely:
  quotient = `smtUDiv` (all-ones; core's `udiv` differs, `#eval`-confirmed),
  remainder = core `%` (already SMT-LIB-conformant).
- **`crates/ordeal/src/blast_kernel.rs`** — the Charon-translatable model,
  plus the **fidelity differential**: every one of the 65,536 width-8 input
  pairs through the real (strashed) blaster and the model, bit-for-bit,
  across every rule family.
- **CI gates the capstone like the checker**: the lean job builds all seven
  proof libraries and enforces an elaborator-based zero-`sorry` budget over
  every `Blaster*.lean`.

### The assurance chain (each link labeled with its actual strength)
```
shipped blaster =(exhaustive width-8 differential; bounded, test evidence)= model
model           =(Lean 4, ALL widths, zero sorry, three standard axioms)=  BitVec
```
The Kani harnesses remain as defense-in-depth; they are no longer the claim.

### Falsification
Wrong if: any `Blaster*.lean` theorem acquires a `sorry`/`sorryAx` (the CI
budget catches this); the fidelity differential finds any input where the
model and the shipped blaster disagree; a regenerated `BlastKernel.lean`
breaks a proof (CI `lake build`); or any proven rule disagrees with the Z3
differential on any query.

## [0.14.0] - 2026-07-21

**P11a — propositional SAT front-end** (FEAT-014 / TR-026, issue #67). The
certificate-as-evidence thesis at the Boolean level: decide a caller's CNF
through the same certified path as the bit-blaster, so a consistency verdict is
offline-re-checkable evidence rather than an internal solver's say-so.

### Added
- **`Solver::check_cnf(&CnfFormula) -> CheckResult`** — solve a propositional
  clause set directly, below the bit-blaster. On `Unsat` the LRAT proof is
  emitted from the CDCL trace and validated by `ordeal-lrat` **before** the
  verdict returns; the certificate is over **exactly** the submitted clauses, so
  a consumer re-checks against the formula it sent. On `Sat`, a self-checked
  `v1..vN` configuration. No term graph, no new solver theory, no new trusted op.

### Use case
A feature-model / variant consistency query (a mutual-exclusion or requires
conflict) becomes a certified `Unsat` a tool can re-validate — audit-grade
evidence for DO-178C / ISO-26262 / EU-AI-Act, the differentiator none of the
unchecked-Z3 or Kani/CBMC paths can deliver.

### Scope
This ships **piece 1 of three** from #67. The cross-repo pieces — the rivet
`ordeal-certificate` evidence artifact schema and the `rules_ordeal` hermetic
Bazel rule (a new repo) — are tracked separately in #91, scoped to v0.17.0.

### Corrections (premises that contact with the tracker falsified)
- #67 frames this as unblocking rivet#128. That issue is **closed** — rivet
  already ships its own constraint-propagation feature-model resolver with no
  SAT/ordeal dependency — so this is an *upgrade path* to certificate-backed
  variant verdicts, not an unblock.

### Falsification
Wrong if: `check_cnf` and the bit-blaster path disagree on a query expressible
both ways; a returned `Unsat` certificate fails `recheck()` against the
submitted clauses; or a `Sat` model fails to satisfy the formula.

## [0.13.0] - 2026-07-21

**P10 — equivalence & soundness toolkit** (FEAT-010 / TR-024, issue #66). A
public `prove_valid` primitive plus runnable consumer recipes, so a
certificate-checked equivalence/validity check lives in the toolchain instead of
being re-derived per incident.

### Added
- **`Solver::prove_valid(goal) -> CheckResult`** — prove a QF_BV predicate valid
  (assert its negation, run the certificate-checked pipeline). `Unsat(cert)` ⟹
  valid for every input and `cert.recheck()`-able; `Sat(model)` ⟹ a
  counterexample input; `Unknown` ⟹ conservative. Mirrors `prove_equiv`, which
  is now exactly `prove_valid(Eq a b)`.
- **`examples/consumer_recipes.rs`** — the recurring consumer shapes as one
  certificate-checked call each: a relay codec round-trip, a spar packed-field
  layout extract, a scry zext/trunc abstraction transfer (all proven valid,
  certificates re-checked), plus the sigil 64-bit varint-overflow and meld
  offset-fold **regression guards** (both refuted with real counterexamples).

### Changed
- The `trap` module's two gates now delegate to the public `Solver::prove_valid`
  rather than a private copy — one primitive, no duplication. No behaviour
  change (trap's suite is unchanged).

### Corrections (premises that contact with the tracker falsified)
- Issue #66 lists meld#338 as "a live silent miscompile". It was **closed
  2026-07-15** — meld fixed it — so its recipe is a *regression guard*, not a
  live catch. #66's other consumer references are loose pointers to the consumer
  *area*, not a specific obligation; the recipes are labelled accordingly.

### Falsification
Wrong if: `prove_valid(goal)` and `prove_equiv`/`check` disagree on the same
query; a recipe proven valid fails `cert.recheck()`; or a regression-guard
recipe (meld offset-fold, sigil varint overflow) stops producing a
counterexample.

## [0.12.0] - 2026-07-17

**P9 — Verus-VC bridge** (FEAT-009 / TR-023, issue #65). Discharge the
`by (bit_vector)` obligations **Verus itself emits** with a re-checkable
certificate — no hand transcription in the loop.

### Added
- **`ordeal verus <verus --log-all dir | file> [--cert-out DIR]`** — lifts each
  `by (bit_vector)` obligation out of a Verus SMT log and discharges it,
  writing one `.lrat` certificate per obligation (each re-checked by the trusted
  checker before its verdict is reported). Prelude dumps and ordinary quantified
  queries are **skipped, not failed**: only queries Verus marks
  `;; query spun off because: bitvector` are in the QF_BV fragment.
- **`ordeal::verus`** module — `extract`/`is_bitvector_query`, the slicer that
  lifts the bit-blast sub-query out of the surrounding quantified encoding.
- SMT-LIB reader: **`Bool`-sorted `declare-const`**, **`=>`** (n-ary,
  right-associative), and **boolean `=`** (`iff`, i.e. Verus's `<==>`). All
  expressed in the closed fragment — a `Bool` is a BV1 read as `= #b1`, `=>` is
  `Or(Not a, b)` — so **no new solver theory and no new trusted op**.

### Verified
Against the real toolchain: verus **0.2026.02.15.61aa1bf** (sha256-identical to
the release `rules_verus` pins — the exact binary gale verifies with) ran a full
verification of gale's crate (**1159 verified, 0 errors**), and `ordeal verus`
discharged **62 of 62** of its `by (bit_vector)` obligations — across
`fault_decode.rs` (17), `work.rs` (13), `executor.rs` (10), `userspace.rs` (7),
`event.rs` (6), `spinlock_validate.rs` (4), `atomic.rs` (3), `mpu.rs`,
`cpu_mask.rs` — converting gale's ASIL-D evidence for those leaves from
unchecked Z3 into an independently re-checkable, Lean-checker-backed certificate.

### Slicing is sound by construction
The slicer keeps a **contiguous tail** of Verus's query, so its assertions are a
subset of what Verus sent — and dropping assertions only makes UNSAT *harder*.
A sliced UNSAT therefore implies the obligation Verus posed holds; a mis-slice
can lose a proof, never fabricate one.

### Corrections (premises that contact with the code falsified)
- Issue #65's stated gap was "let-bindings + the bitvector idioms". Verus emits
  **zero** `let` and **zero** `define-fun`; the real gaps were a Bool constant
  (which rejected every VC on its first goal) and `=>`, plus boolean `=` found
  only by widening past the first lemma.
- The obligation count is **62**, not the issue's 54.

### Falsification
Wrong if: a lifted obligation disagrees with gale's hand-encoded transcription
of the same lemma; the slicer accepts a query Verus did not mark as a bitvector
spin-off; or a `*_mutant.smt2` discrimination file returns `unsat` instead of
`sat`.

## [0.11.0] - 2026-07-17

**P8 — symbolic-index linear-memory sliver** (FEAT-013 / TR-028, issue #70).
Unblocks loom's verifier migration off Z3. Pulled ahead of the Verus-VC bridge
because it blocks a real consumer today rather than a planned capability.

### Added
- **Symbolic BV32 indices for `select`/`store`** over `Array(BV32 → BV8)`.
  loom models linear memory as one global array and does multi-byte load/store
  as little-endian chains over a **symbolic** base address (a `local.get` or
  computed stack value). Previously a symbolic index returned
  `NonConcreteIndex` → `Unknown`, so **every loom function touching memory
  reverted** — memory-heavy modules would have gotten near-zero optimization
  the moment loom flipped its backend.
- **Array congruence** — `index_i = index_j → value_i = value_j` over each base
  array's access set (Ackermann over the index set). A base-array read is a
  unary uninterpreted function of its index, so reads must agree wherever their
  indices do.

### Changed
- `select(store(a,i,v), j)` now lowers to `ite(i = j, v, select(a,j))` when the
  aliasing is not statically decidable. **No new solver theory and no new
  trusted operation** — `Ite` and `Eq` were already in the closed fragment with
  proven rules, so `term.rs` is untouched.
- **The concrete fast path is preserved.** When both indices are constants the
  aliasing is settled statically: no `ite`, and no congruence clause (distinct
  constants never alias). A fully concrete query lowers to exactly its
  assertions, as before.

### Evidence
The read-over-write law under a symbolic index: `select(store(a,i,v),i) = v` is
UNSAT to refute; with `i ≠ j` the store is transparent; and **without** `i ≠ j`
the same equality stays **SAT** — so the encoding does not silently assume
non-aliasing. Congruence is **mutation-checked**: deleting it makes
`i = 5 ⇒ a[i] = a[5]` fail with the spurious model
`Sat([("$sel:a:#0",0), ("$sel:a:5",128), ("i",5)])` — i.e. `i = 5` while
`a[i] ≠ a[5]`. loom's own two-byte LE chain over a symbolic base round-trips.
Every `Unsat` runs the full certificate-checked pipeline. The Z3 differential
now draws concrete / symbolic / symbolic+offset indices and agrees with Z3's
**native array theory**, which performs neither the read-over-write elimination
nor the congruence: 165 oracle-feature tests, 0 failed.

### Falsification
Wrong if: a symbolic-index query disagrees with Z3's array theory; a model
satisfies `i = j` while `a[i] ≠ a[j]` for the same base array; a fully concrete
query gains an `Ite` or a congruence clause; or loom reports a memory-touching
function still reverting to `Unknown` for a symbolic base address.

## [0.10.0] - 2026-07-16

**P7 — layout & arithmetic completeness** (FEAT-008 / TR-021 + TR-022). The
foundation the consumer research named: byte-layout primitives for the wire-codec
and ABI-equivalence consumers, plus a multiplier-free div/rem family.

### Added
- **`crates/ordeal/src/layout.rs`** — `to_le_bytes` / `from_le_bytes`, pure
  `extract`/`concat` compositions over the closed fragment (no new operations).
  Byte 0 is least-significant. Paired with `prove_equiv` these turn "does this
  codec round-trip?" (relay#265) and "does this record encode that layout?"
  (spar#327) into one certificate-checked query.
- **`bvurem` is now a native fragment op** (`BvTerm::Urem`) with a proven blast
  rule (`blast_udivrem` exposes the remainder the restoring-division circuit
  already computes) and Kani harnesses at 8/32/64.

### Changed
- **The div/rem family is multiplier-free.** `lowering::bvurem` was
  `a - (a udiv b) * b` and `lowering::bvsrem` was `a - bvsdiv(a,b) * b` — each
  instantiated a multiplier. `bvsrem` is now a sign correction over the native
  `bvurem` (`(|a| urem |b| ^ sa) - sa`); `bvsdiv` was already multiplier-free.
  Verified structurally: no derivation contains a `Mul` node.
- Width **16** is now exercised by the oracle matrix (relay CCSDS/CRC-16, kiln
  `extend8/16_s`).

### Fixed
- **`trap_div(DivOp::RemS)` wrongly demanded a trap on `INT_MIN / -1`** (#72).
  Per WASM Core §4.4.1 only `idiv_s` traps on the overflow pair (its quotient
  `2^(N-1)` is unrepresentable); `irem_s(INT_MIN, -1)` is **defined and returns
  0**. The clause was gated on "is the op signed", which swept in `RemS` — so the
  library rejected **correct** `rem_s` lowerings and would have blessed
  spuriously-trapping ones. Found by synth's derived-ARM-trap gate (synth#166)
  with counterexample `dividend=0x80000000, divisor=0xFFFFFFFF`; synth's pinned
  workaround can now be dropped.
  - **Why it hid:** both sides of a trap-equivalence VC used this same builder,
    and ordeal's own test reused the implementation's `is_signed()` predicate —
    consistent wrongness is invisible to a consistency gate. The test is now
    grounded in **result definability** per the spec (computed in `i128`),
    independent of `trap_div`'s internals, and a mutation check confirms it fails
    if the bug is reintroduced.
- Z3-bridge (`oracle.rs`) coverage for the native `bvurem`, so the differential
  corpus generates and cross-checks it against Z3's operator.

### Corrections (premises that contact with the code falsified)
- `bvsdiv`/`bvsrem`/`bvurem` were **not** missing — they already existed as
  derived lowerings. The gap was **cost** (a multiplier), not capability. So this
  release promotes exactly **one** op to the trusted fragment, not three.
- Width 16 was **not** unsupported — the engine is width-parametric
  (`check_width` admits 1..=128); it was merely untested.

### Evidence
Exhaustive width-8 (all 65536 pairs): native `bvurem` vs the evaluator, and the
derived `bvurem`/`bvsdiv`/`bvsrem` vs an independent **Z3-free** SMT-LIB
reference — every sign combination, `INT_MIN/-1`, and every divide-/
remainder-by-zero case. Plus width 16/32/64, the le-bytes round-trip proven with
a `recheck()`-able certificate, and a byte-swapped reassembly caught as `Sat`
(the oracle is not vacuous).

### Falsification
Wrong if: a div/rem derivation disagrees with the SMT-LIB reference for any
input, a `Mul` node reappears in one of them, or the `le-bytes` round-trip fails
to prove for some width.

## [0.9.1] - 2026-07-11

**Phase B — float→int truncation trap classifier** (TR-020, issue #59). Completes
the trap library: the trap condition for `iN.trunc_fM_s/u` — NaN, ±∞, and
out-of-target-range — expressed as a QF_BV predicate over the **float's bits**,
so a consumer gates trunc trap-preservation with no new solver theory.

### Added — `crates/ordeal/src/trap.rs`
- `FpFmt` (F32/F64), `IntTarget` (I32/I64), and classifiers `fp_is_nan`,
  `fp_is_inf`, `fp_trunc_out_of_range`, and `trap_trunc` — the out-of-range check
  uses the IEEE **monotonic bit-order** (magnitude compares against derived
  `2^k` threshold bit-patterns, with the WASM sign asymmetry: `x == 2^(N-1)`
  traps but `x == -2^(N-1)` converts).

### Boundary (held)
No floating-point in the solver, no new operations — the float enters only as a
`BvTerm` bitvector, classified with `Extract`/`Eq`/`Ne`/`Uge`/`And`/`Or`/`Not`.
FP-value arithmetic equivalence (QF_FP) remains out of the fragment by design.

### Proof
Each classifier is verified by eval-equivalence against the **real Rust float**
WASM trunc trap predicate (range math in exact f64). **f32→i32 (signed and
unsigned) is EXHAUSTIVE** over all 2³² bit patterns; the other six
source×target×signedness variants use a structured exponent×mantissa sweep + a
±64-ULP boundary sweep; every synth#709 boundary case is an explicit assertion.
Independently clean-room-verified (own exhaustive re-run + independent threshold
constants). Consumer: synth trunc gate (#709 regression-lock).

### Falsification
Wrong if `trap_trunc(bits)` disagrees with `iN.trunc_fM_s/u`'s real-float trap
predicate for any bit pattern.

## [0.9.0] - 2026-07-11

**P6 (Phase A) — WASM trap/partiality semantics** (FEAT-007 / TR-019, issue #59).
A shared library that expresses each partial WASM op's **trap condition** as a
QF_BV predicate over its operand bits, so a verifier can prove **trap**-equivalence
— not just value-equivalence — and catch a transformation that *drops a trap*
(the root cause of loom#273/#274/#278 and synth#633/#666/#665/#642). Both
consumers adopt it: loom (loom#279) and synth's `translation_validator`
(VCR-VER-002).

### Added — `crates/ordeal/src/trap.rs`
- **Trap-condition builders** (each a `BoolTerm` over operand bits):
  - `trap_div` — ÷0 (all four div/rem) + `INT_MIN/-1` signed overflow.
  - `trap_always` — `unreachable`.
  - `trap_mem_oob(addr, size, mem_bound)` — OOB with a **caller-supplied symbolic
    `mem_bound`**, wraparound-safe.
  - `trap_call_indirect` — `bounds ∨ null-slot ∨ type`, where the type clause is
    `TypeTrap::Runtime` (runtime `Ne`) or `StaticallyDischarged` (closed-world
    tables, contributes `false`).
  - `trap_any` — Or-fold for block-local composition.
- **`DefineOrTrap`** `(value, may_trap)` wrapper and two VC helpers:
  - `trap_equivalence_vc` / `prove_trap_equivalence` — full
    `(trap ⇔ trap) ∧ (¬trap ⇒ value_eq)`.
  - `trap_condition_equivalence` / `prove_trap_condition_equivalence` — the
    **trap clause alone**, for consumers (synth memory ops) that model no op
    value; still catches a dropped bounds/null check.

### Boundary (held)
ordeal **classifies bits** — it adds **no operations** and does **no
floating-point arithmetic**. Trap-equivalence VCs are decided by the normal
certificate-checked pipeline, so `Unsat` is LRAT-validated and `recheck()`-able.
Phase B (float→int `trunc` classifier, proven against synth's #709 IEEE table)
and FP-value equivalence (QF_FP, out of the QF_BV fragment by design) are
separate.

### Falsification
Wrong if: a `trap_condition` builder ever disagrees with the WASM trap predicate
for some input (`eval` mismatch), or the VC reports a trap-dropping lowering as
`Unsat` (or a trap-preserving one as `Sat`).

## [0.8.0] - 2026-07-11

**P5 (core) — canonicalization + const-folding above the AIG** (FEAT-005 /
TR-018, issue #35). Closes a concrete, measured solver cliff by making
semantically-equal-but-structurally-different terms share an AIG node before
blasting — an untrusted preprocessing pass, so soundness is untouched.

### Added
- `crates/ordeal/src/canon.rs`: a semantics-preserving canonicalization pass
  run on every assertion before bit-blasting. It (1) orders the operands of
  commutative operators (`add`/`mul`/`and`/`or`/`xor`, `eq`/`ne`), (2) mirrors
  the "greater" comparisons to their "less" twins, and (3) constant-folds
  all-constant subterms. So `mul(a,b)` and `mul(b,a)` reduce to the **same**
  term → the same node via structural hashing.
- Kill criterion met: **synth's A5 shape** `Ne(Mul(a,b), Mul(b,a))` @ 32 now
  decides **UNSAT with a re-checkable certificate essentially instantly** (was:
  did not finish in 590 s). It is now decided by root propagation at any conflict
  budget — the v0.4.0 `check_with_limit` stopgap is no longer needed for it.

### Soundness (unchanged)
The rewrites are on the **untrusted side**: every `Unsat` is still validated by
`ordeal-lrat`, and every `Sat` model is re-evaluated against the **original**
assertions. A wrong rewrite could only make the solver slower or `Unknown`,
never unsound. Each rule is proven semantics-preserving under `eval` (the
reference) by `eval(canonicalize(t)) == eval(t)` sweeps in `canon.rs`.

### Deferred (tracked as #57)
LRAT-proof trimming, cross-pass incremental term-graph caching, and a full
criterion benchmark harness vs Z3 — none on the soundness path.

### Falsification
This release is wrong if: canonicalization ever changes a verdict — i.e. for
some query `check` disagrees with the pre-canonicalization pipeline or with the
Z3 differential, or `eval(canonicalize(t)) ≠ eval(t)` for some assignment.

## [0.7.0] - 2026-07-11

**P3 (ordeal side) — portable, independently re-checkable certificate + consumer
integration surface** (FEAT-003 / TR-017). Turns an UNSAT verdict from something
a consumer *trusts ordeal about* into a proof object a consumer *re-checks
itself* — the primitive a certifying translation validator (synth) needs, and
an adoption path for a solver-trusting rule verifier (loom).

### Added
- `Certificate` now carries the refuted DIMACS CNF (`cert.cnf`) alongside the
  LRAT proof (`cert.lrat`), and exposes **`Certificate::recheck()`** — re-runs
  the formally-verified `ordeal-lrat` checker over the `(cnf, lrat)` pair, so a
  consumer re-establishes UNSAT with **zero trust in the untrusted solver**.
  `lrat_text()` and the `CertificateError` type are public and re-exported.
- `crates/ordeal/examples/translation_validation.rs`: a runnable worked example
  mirroring synth's WASM→ARM translation-validation use case — proves correct
  lowerings (each certificate re-checked) and catches a buggy
  `i32.mul(x,3) ⇒ LSL x,#1` with a counterexample.
- `docs/consuming-ordeal.md`: new "Translation validation (synth)" section; the
  soundness contract now documents the actionable `cert.recheck()` path.

### Changed
- The `Certificate` doc's promise — "callers can independently re-check" — is
  now **true through the public API** (previously the CNF was discarded, so
  `ordeal_lrat::check` was uncallable by a consumer). No behavioural change to
  verdicts; the pipeline threads the already-computed CNF out to the caller.

### Falsification
This release is wrong if: a consumer holding an `Unsat(cert)` finds
`cert.recheck()` returns `Ok(())` for a `(cnf, lrat)` pair the standalone
`ordeal-lrat` checker rejects (or vice-versa) — i.e. the in-crate re-check and
an external LRAT checker ever disagree on the carried certificate.

### Scope (honest)
Cross-repo *adoption* is not claimed here and is owned by the consumers:
synth-verify already runs on ordeal with Z3 as a differential oracle
(synth#553); the portable-certificate upgrade is proposed on synth#667; loom
still verifies rules directly with Z3 and is invited to adopt on loom#277.

## [0.6.0] - 2026-07-11

**P4 — Kani proofs of bit-blaster correctness** (FEAT-004). Machine-checked
proofs that each bit-blasting rule equals the concrete reference semantics
(SMT-LIB QF_BV, mirroring `eval::eval_bv`/`eval_bool`) for **all** inputs — the
Z3-independent soundness evidence for the blaster.

### Added
- `crates/ordeal/src/blast/proofs.rs`: **79 Kani harnesses** — every operation
  (`add`/`sub`/`mul`/`udiv`/`and`/`or`/`xor`/`shl`/`lshr`/`ashr`/`rotr`, all 10
  comparisons, `concat`/`extract`/`zext`/`sext`/`ite`) at widths 8/32/64. Each
  asserts `word_value(blast) == r_op(inputs)` over symbolic input bits; Kani
  proves it for every assignment. Validated: every op family verifies
  `SUCCESSFUL` at width 8 (incl. the signed comparisons, sign-extend, extract).
- `.github/workflows/kani.yml`: nightly / on-demand Kani job (non-blocking)
  running the fast tier (every rule at width 8 + the structural rules).

### Changed
- `Aig`'s structural-hash cache is a **no-op under `cfg(kani)`** — the default
  `RandomState` hasher seeds from the OS RNG, which Kani cannot model. The
  un-deduped AIG simulates identically, so the proof covers the deduped
  production AIG. Production build is byte-for-byte unchanged (101 lib tests
  pass).

### Scope (honest)
The light ops (arithmetic, bitwise, shift, rotate, comparison, structural) are
Kani-tractable at 8/32/64. **64-bit `mul`/`udiv` are a compute frontier** — a
bit-blasted 64-bit multiplier is a huge SAT instance — and retain the
exhaustive-width-8 test + the Z3 differential oracle. So this release adds
proof-based soundness for the tractable majority of the op set; fully removing
Z3 awaits a tractable proof strategy for wide multiply/divide.

**Falsification statement:** this release is wrong if any enabled Kani harness
fails, or if a `r_*` reference diverges from `eval::eval_bv`/`eval_bool`.

## [0.5.1] - 2026-07-10

Soundness **drift-hardening**. No runtime code or API change — this release
strengthens the link between the v0.5.0 Lean proof and the shipped Rust.

- **Drift gap closed (verified).** Confirmed with the real Charon+Aeneas toolchain
  that the committed `lean/Kernel.lean` is **byte-identical** to the current Aeneas
  translation of `crates/ordeal-lrat/src/kernel.rs`. So `lrat_check_sound` is
  verified against the *actual shipped code*, not a stale model — closing the one
  residual gap called out in `docs/formal-verification.md`.
- **Model-drift guard operational** (#44). The `kernel-model-drift` CI workflow now
  runs on every PR (required-safe), passes in seconds when the model/kernel/regen
  script are unchanged, and on relevant changes regenerates via a cached
  Charon+Aeneas toolchain and fails on any diff. Advisory pending a warm-cache run
  before promotion to a required branch-protection check.
- Fixed a Rust 1.97 `clippy::unused_format_specs` lint (test-message format width)
  that was failing CI on the new stable toolchain.

**Falsification statement:** this release is wrong if a change to `kernel.rs` can
land on `main` with a stale `lean/Kernel.lean` and a green build once the drift
guard is a required check.

## [0.5.0] - 2026-07-08

The LRAT/RUP **checking algorithm** `kernel::check_steps` is now machine-checked
**sound** in Lean 4: if it accepts a certificate's steps against a CNF, that CNF
is unsatisfiable (`∀ σ, ¬ cnfHolds σ cnf`), proved with **zero `sorry`** over the
**Aeneas-generated** model of the Rust source (`crates/ordeal-lrat/src/kernel.rs`).
This closes issue #12 (TR-013). `#print axioms kernel.spec.lrat_check_sound`
reports **only** `propext` / `Classical.choice` / `Quot.sound` — no `sorryAx`,
no `native_decide` (axiom-clean, like the core `pure_check_sound`).

Scope and trust are stated precisely in
[docs/formal-verification.md](docs/formal-verification.md): the proof is over the
Aeneas translation (Charon+Aeneas trusted), soundness only (not completeness),
under the benign side condition `|cnf| + |steps| ≤ usize::MAX`. Certificate/DIMACS
parsing, I/O, the wasm harness and the (untrusted) solver are out of scope. No
Rust code changed; this release marks the trust-boundary milestone: the solver
stays untrusted, and the now-proven checker is trusted.

**Falsification statement:** this release is wrong if
`kernel.spec.lrat_check_sound` is found to depend on `sorryAx` (or any axiom
beyond `propext` / `Classical.choice` / `Quot.sound`), if `unsat` is not the
standard "no assignment satisfies", or if the committed `lean/Kernel.lean` does
not match `regen.sh`'s output on the shipped `kernel.rs`.

### Added
- `docs/formal-verification.md` — the precise "what is proven / what is trusted"
  trust-boundary statement.
- `kernel-model-drift` CI workflow (advisory) — re-runs `regen.sh` and fails on
  `lean/Kernel.lean` drift from the shipped `kernel.rs` (issue #44).

### Changed
- `ordeal-lrat`'s `check_steps` soundness is now machine-checked (Lean 4 /
  Aeneas); the Lean CI job is blocking and asserts a zero-`sorry` budget.

## [0.4.2] - 2026-07-03

spar's integration question (issue #38): a semantic oracle for its generated
WIT record data-type layouts — small, closed QF_BV equivalence queries, in
ordeal's existing fragment. This adds a one-call equivalence helper and a
worked example; no new fragment op, no optimization/LP surface. **Falsification
statement:** this release is wrong if `Solver::prove_equiv(a, b)` returns a
verdict that disagrees with asserting `BoolTerm::Ne(a, b)` and calling
`Solver::check` on the same terms.

### Added

- **`Solver::prove_equiv(a, b)`** — prove two same-width bitvector terms
  equivalent via the standard equivalence-as-UNSAT encoding. `Unsat` (with a
  checker-validated LRAT certificate) ⟹ equal for all inputs; `Sat` ⟹ a
  counterexample; `Unknown` (including a width mismatch) ⟹ conservative, no
  claim. Decision-only — it does not grow an optimization/LP arm.
- **`docs/consuming-ordeal.md`** — a layout/data-type equivalence section
  (pack+extract round-trip) showing the programmatic `BvTerm` graph + verdict.

## [0.4.1] - 2026-07-03

loom's v0.4.0 smoke-test (issue #34). loom asked for a text front-end so it
can drive ordeal without hand-building `BvTerm`s, and flagged that the README
still described a phase-0 skeleton. This patch ships both. **Falsification
statement:** this release is wrong if `ordeal check` returns a verdict for an
SMT-LIB2 query that disagrees with the equivalent `Solver` API call on the
same query, or if any construct inside the documented QF_BV subset is rejected
as `unsupported`.

### Added

- **SMT-LIB2 front-end — `ordeal check <file.smt2>`** (or `-`/stdin). A small
  hand-written s-expression reader (`ordeal::smtlib`, pure `std`, no new deps)
  over the QF_BV subset loom/synth emit: `declare-const`/`declare-fun`,
  `assert`, `check-sat`, `get-model`/`get-value`. Prints `sat` (+ SMT-LIB
  model), `unsat` (+ checker-validated LRAT byte count), or `unknown`. Every
  op routes through the existing closed core or `ordeal::lowering`; nothing new
  enters the fragment. Any out-of-subset construct → `unsupported: <what>`,
  exit 2. The reader lives in the library (unit-testable, wasip2-clean); the
  binary owns I/O, model formatting, and exit codes.

### Fixed

- **README staleness (loom #34)** — the status line described a "phase-0
  skeleton" returning `Unknown` for every query; corrected to the live v0.4.x
  engine and the new `check` subcommand documented in the quickstart.

## [0.4.0] - 2026-07-03

synth's burn-in asks (issue #29). Their v0.3.0 report — 34 real wasm≡arm
equivalence queries, **0 wrong verdicts, faster than Z3 on 33/34** —
identified the exact gaps blocking adoption behind synth-verify's solver
interface. This release closes asks 1–3. **Falsification statement:** this
release is wrong if `BvTerm::Ite`, any `ordeal::lowering` derived op, or any
`check_with_limit`-decided verdict disagrees with Z3 on the same query, or
if `check_with_limit` ever returns a verdict other than `Unknown` on budget
exhaustion.

### Added

- **`BvTerm::Ite(cond, then, else)`** — the bool→BV bridge (synth used `ite`
  49×). A native op with a proven bit-blasting rule (per-bit AIG mux on the
  condition literal), so it joins the closed fragment legitimately. Verified
  exhaustively at width 8 and across the Z3 differential corpus.
- **`ordeal::lowering`** — blessed derived-op constructors over the closed
  core for the ops synth emits but the fragment omits: `bvnot`, `bvneg`,
  `bvrotl`, `bvurem`, `bvsdiv`, `bvsrem`. No new blast rules (the checker
  still gates every `Unsat`); each form verified against Z3 including
  division-by-zero and `INT_MIN`/`-1` edges.
- **`Solver::check_with_limit(max_conflicts)`** — a resource-bounded check
  returning `Unknown` on budget exhaustion, preserving the conservative
  soundness contract. Makes hard shapes (synth's A5 mul-commutativity,
  previously DNF > 590 s) CI-survivable.

### Notes for consumers

- Depend on `ordeal = "0.4.0"`. `Unknown` stays conservative; only a
  certificate-checked `Unsat` authorizes a transformation.
- synth-verify's full query mix is now expressible with Z3 retained only as
  a differential oracle.

## [0.3.0] - 2026-07-02

The array/UF sliver — loom/synth can now try ordeal on their full query
mix, not just pure QF_BV. **Falsification statement:** this release is
wrong if any in-sliver query (array select/store over concrete offsets, or
uninterpreted `pure_call`) lowered by `Solver::check_sliver` yields a
verdict that disagrees with Z3's array/UF theories on the same query, or a
`Sat` model that does not re-evaluate to true.

### Added

- **`Solver::check_sliver`** — one-shot decision for extended (array/UF)
  queries. The sliver is eliminated into the closed QF_BV core and decided
  by the normal certificate-checked pipeline; out-of-sliver queries return
  `Unknown` (conservative). Soundness is unchanged — no array/UF construct
  reaches the bit-blaster; only the lowered core does.
- **`sliver` module** — the extended term language (`ArrayTerm`,
  `ExtBvTerm`, `ExtBoolTerm`) and `lower()`: eager read-over-write for
  `Array(BV32→BV8)` select/store over concrete offsets, and Ackermannization
  for uninterpreted `pure_call` congruence. Verified against Z3's array and
  UF theories across a 550-query differential corpus (zero disagreements).

### Notes for consumers (loom / synth)

- Depend on `ordeal = "0.3.0"`; `ordeal-lrat` is pulled transitively.
- Requires a Rust toolchain supporting **edition 2024** (rustc ≥ 1.85).
- Treat `Unknown` conservatively (never optimize / accept on it). Only a
  `CheckResult::Unsat` (which carries a checker-validated LRAT certificate)
  authorizes a transformation.
- Please file trials as issues on `pulseengine/ordeal` — see
  `docs/consuming-ordeal.md`.

## [0.2.0] - 2026-07-02

First public release: the QF_BV decision pipeline, oracle-verified and
certificate-checked. **Falsification statement:** this release is wrong if
any well-sorted query over the closed fragment yields a `Sat` model that
does not re-evaluate to true, an `Unsat` whose carried LRAT certificate the
`ordeal-lrat` checker rejects on re-check, or any verdict disagreeing with
Z3 on the same query.

### Added

- Verification evidence layer: `verification-execution` / `verification-verdict`
  artifacts pin each measure's executed result to CI runs (the right side of
  the V is now evidence, not plan). 47 artifacts advanced to `verified`;
  `rivet release status v0.1.0` reports **cuttable**. New CI job
  `Reproducible build` (VER-003): dependency-free assert + bit-identical
  double build. VER-004 (loom/synth call-site conformance) moved to v0.4.0
  and VER-008 (CaDiCaL parity) to v0.6.0 as logged scope decisions.

- **P2 certificate path: `Unsat` is now checker-validated.**
  - `lrat.rs` — LRAT emission from the CDCL proof trace (pure formatting of
    the RUP-ordered antecedent chains; strictly sequential ids in exactly
    the `ordeal-lrat` dialect).
  - `Solver::check` returns `CheckResult::Unsat(Certificate)` **only after
    the `ordeal-lrat` checker accepts the emitted certificate**; a rejected
    certificate degrades to `Unknown`. The certificate bytes carried in
    `Certificate::lrat` are the validated ones, re-checkable by callers.
  - Emission verified on directed UNSAT cases, PHP(4,3), and a random
    UNSAT 3-SAT corpus; mutation cases still rejected.
  - The remaining P2 obligation — the checker's formal soundness proof
    (Rust → Lean 4 via Aeneas, TR-013) — is scaffolded in `lean/README.md`
    and tracked as issue #12; until it discharges, trust rests on the
    small, dependency-free, mutation-tested Rust checker.

- **P1 engine: the full QF_BV decision pipeline** (blast → AIG → Tseitin CNF
  → own pure-Rust CDCL core → self-checked models), oracle-verified:
  - `eval.rs` — total concrete evaluator (executable SMT-LIB semantics), the
    test oracle for every blasting rule and the SAT-model self-check.
  - `aig.rs` — AIGER-convention And-Inverter Graph arena with constant
    folding and structural hashing.
  - `blast/` — per-op-family blasting rules (bitwise/eq, add/sub/comparisons,
    barrel shifts/rotate, mul/restoring-udiv, structural), each verified
    exhaustively at width 8 (65 536 operand pairs) and randomized at 32/64
    against the evaluator.
  - `cnf.rs` — Tseitin encoder (linear size), equisatisfiability-tested.
  - `sat.rs` — dependency-free CDCL (two-watched literals, first-UIP
    learning, VSIDS + phase saving, Luby restarts), deterministic and
    wasm-clean, with a proof trace whose antecedents form RUP chains so P2
    LRAT emission is a formatting step.
  - `solver.rs` — pipeline dispatcher with the op-enablement kill-criterion
    gate; `Sat` models are re-evaluated before being returned; engine-UNSAT
    is reported as `Unknown` until the P2 verified checker lands (no
    unchecked `Unsat`, ever). `Solver::validate` gives distinct
    well-sortedness errors.
  - `ordeal-lrat` — new zero-dependency crate: the RUP-only textual LRAT
    checker (the future sole trusted component), mutation-tested.
  - `oracle.rs` — real Z3 differential oracle (`z3` crate, optional,
    native-only, behind `oracle`): fragment translation, seeded corpus
    generator, and the differential harness. **Milestone: ordeal's raw
    verdicts agree with Z3 across the 300-query corpus (both SAT and UNSAT
    exercised, zero disagreements).**

### Changed

- Rivet release management adopted (requires rivet ≥ 0.23):
  - Phase artifacts renamed `FEAT-P0`…`FEAT-P5` → `FEAT-000`…`FEAT-005` so
    they are valid commit-trailer references (`Implements: FEAT-001`).
  - 33 artifacts scoped to releases via the `release:` field — v0.1.0 = P0
    (skeleton), v0.2.0 = P1, v0.3.0 = P2, v0.4.0 = P3, v0.5.0 = P4,
    v0.6.0 = P5. `rivet release status <version>` is the cuttability
    burn-down.

- Rivet artifact graph reconciled with the architecture decisions:
  - `FEAT-P0`…`FEAT-P5` now mirror ROADMAP.md's phase breakdown one-to-one
    (P0 skeleton, P1 bit-blaster + own SAT core, P2 LRAT + verified checker,
    P3 sliver + integration, P4 drop Z3 from soundness + op-by-op proofs,
    P5 performance); the rivet artifacts are the source of truth and
    ROADMAP.md is the human-readable mirror.
  - `TR-004`, `TR-011`, `ARC-005`, `ARC-008`, `VER-003`, `VER-008`, `VER-013`
    updated from the abandoned "CaDiCaL primary / varisat wasm fallback" plan
    to the decided backend story: ordeal's own pure-Rust CDCL core is primary
    on every target; CaDiCaL is an optional cfg-gated native accelerator;
    varisat is a reference only.
  - `FEAT-P0` marked `implemented` (the phase-0 skeleton is done and CI-gated).
  - Added the schema-authorable inverse links (`allocated-to`) so the
    requirement→architecture allocation is bidirectional.
- ROADMAP.md phase P4 now lists op-by-op bit-blaster verification explicitly.

### Added

- Initial project scaffold (phase-0 skeleton).
  - Cargo workspace with the `ordeal` crate (library + binary).
  - `term.rs`: the closed QF_BV fragment from loom issue #246 — `BvTerm`,
    `BoolTerm`, and `Sort` covering widths 8/32/64. The array/UF sliver is
    present only as a documented `TODO`.
  - `solver.rs`: one-shot `check-sat` interface (`Solver`, `CheckResult`,
    `Certificate`, `Model`). `check` conservatively returns `Unknown` — sound
    by construction — until the bit-blaster + SAT engine + verified LRAT
    checker land.
  - `oracle.rs`: Z3 differential-oracle stub behind the off-by-default `oracle`
    feature. The default build has zero external dependencies.
  - Minimal CLI printing the version and roadmap status notice.
  - Documentation: README, ARCHITECTURE, ROADMAP, AGENTS, CLAUDE.

[Unreleased]: https://github.com/pulseengine/ordeal/compare/v0.39.3...HEAD
[0.39.3]: https://github.com/pulseengine/ordeal/releases/tag/v0.39.3
[0.39.1]: https://github.com/pulseengine/ordeal/releases/tag/v0.39.1
[0.39.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.39.0
[0.38.2]: https://github.com/pulseengine/ordeal/releases/tag/v0.38.2
[0.38.1]: https://github.com/pulseengine/ordeal/releases/tag/v0.38.1
[0.38.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.38.0
[0.37.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.37.0
[0.36.1]: https://github.com/pulseengine/ordeal/releases/tag/v0.36.1
[0.36.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.36.0
[0.35.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.35.0
[0.34.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.34.0
[0.33.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.33.0
[0.32.1]: https://github.com/pulseengine/ordeal/releases/tag/v0.32.1
[0.32.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.32.0
[0.31.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.31.0
[0.30.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.30.0
[0.29.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.29.0
[0.28.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.28.0
[0.27.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.27.0
[0.26.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.26.0
[0.25.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.25.0
[0.24.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.24.0
[0.23.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.23.0
[0.22.1]: https://github.com/pulseengine/ordeal/releases/tag/v0.22.1
[0.22.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.22.0
[0.21.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.21.0
[0.20.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.20.0
[0.4.2]: https://github.com/pulseengine/ordeal/releases/tag/v0.4.2
[0.4.1]: https://github.com/pulseengine/ordeal/releases/tag/v0.4.1
[0.4.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.4.0
[0.3.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.3.0
[0.2.0]: https://github.com/pulseengine/ordeal/releases/tag/v0.2.0

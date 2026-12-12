# The LRAT checker soundness proof (TR-013 / FEAT-002)

This directory holds the Lean 4 side of ordeal's trust story. The soundness
theorem below is **proved** — `sorry`-free and axiom-clean — and the proof is
gated in CI (the *Lean model + soundness proof* job). Issue #12 is discharged.

## The obligation

The sole trusted crate is `crates/ordeal-lrat` (dependency-free; a RUP-only
textual LRAT checker whose string-free checking core is `kernel.rs`, which
since #192 phase 4 `#[path]`-includes the proven lowering
`blast_kernel.rs`, the sliver check `sliver_kernel.rs` and the flattener
`term_kernel.rs` as ONE Aeneas translation unit). The checker's soundness
theorem:

> If `ordeal_lrat::check(cnf, cert)` returns `Ok(())`, then `cnf` is
> unsatisfiable.

Stated in Lean terms (against the Aeneas-generated functional model of the
Rust code), and proved as `kernel.spec.lrat_check_sound` in `Sound.lean`:

```lean
theorem lrat_check_sound
    (cnf : Slice (alloc.vec.Vec Std.I32)) (steps : Slice Step)
    (hfit : cnf.val.length + steps.val.length ≤ Std.Usize.max)
    (h : kernel.check_steps cnf steps = ok (core.result.Result.Ok ())) :
    unsat (cnf.val.map (fun c => c.val))
```

## The path taken (ARCHITECTURE.md)

1. Translate `crates/ordeal-lrat` to a Lean 4 functional model with
   [Aeneas](https://github.com/AeneasVerif/aeneas) (`Kernel.lean`).
2. Prove the theorem against that model (RUP-step soundness by induction
   over the hint chain; acceptance implies the empty clause is derivable).
3. Build the proofs with `elan` + `lake` (the *Lean model + soundness proof*
   CI job) and gate CI on the proof discharging. (`rules_lean` is only a
   commented placeholder in `MODULE.bazel`; it has never built anything here.)

## Status — proved

**The Lean model exists and is complete.** `Kernel.lean` is the Aeneas
translation of `crates/ordeal-lrat/src/kernel.rs` (the string-free checking
core) — generated with ZERO translation errors after the kernel was written
in the Aeneas-friendly fragment (index loops, no early returns inside loops,
owned step in the main loop; see the kernel's module docs). The model is a
**build product** (TR-034): it is `.gitignore`d, and both models come from
`lean/regen.sh all` (one translation unit since #192 phase 4: `kernel.rs`
`#[path]`-includes the proven lowering `blast_kernel.rs`, so `Kernel.lean`
holds the checker as `kernel.*` and the lowering as `kernel.blast_kernel.*`;
pinned Charon/Aeneas via nix, pins single-sourced in
`toolchain-pins.env`) — run it once before proof development; the Lean CI
job runs it before every proof build, so the proofs always certify the
current translation. `lake build Kernel` — a CI gate — is green: **zero
axioms** (every former external was eliminated at the Rust source) and zero
sorries in the model. That "zero axioms" is now a CI gate of its own
(*Generated models carry no axioms*, right after regen): TR-038 had
re-introduced `core.num.I32.unsigned_abs` — a std call the pinned Aeneas has
no model of, emitted as an opaque `axiom` — and nothing caught it until
TR-044 pinned a theorem that reached it. See the SAT-witness section below.

**The mathematics is proved.** `Sound.lean` contains a PURE, monad-free
restatement of the checker (`pCheckSteps`) and a complete, `sorry`-free proof
that it is sound — `pure_check_sound : pCheckSteps cnf steps = true → unsat
cnf`. This is the whole mathematical content of #12: RUP-step soundness, the
"every live clause is implied by the CNF" invariant carried through the
deletion/addition loop, and empty-clause ⇒ UNSAT.

**The simulation obligation is discharged.** `kernel_refines_pure` — that an
accepting run of the generated monadic Aeneas model is an accepting run of the
pure checker on the same data — is proved (Aeneas `progress` + loop lemmas
over the generated code). `lrat_check_sound` follows from `pure_check_sound`
composed with it, end to end. There is no remaining `sorry`.

**Axiom-clean and CI-gated.** `#print axioms kernel.spec.lrat_check_sound`
shows ONLY the three standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) — no `sorryAx`, no `native_decide`. The *Lean model + soundness
proof* CI job is a real gate (no `continue-on-error`): it builds `Kernel` and
`Sound` and fails if `lake env lean Sound.lean` reports any sorry-bearing
declaration. A proven leaf cannot silently regress to `sorry`.

## The model Tseitin encoder (issue #192, phase 1)

`BlasterTseitin.lean` proves the direction an UNSAT verdict needs for the
reference Tseitin encoder `blast_kernel::tseitin` (a clause-for-clause
mirror of the shipped `cnf::tseitin`, pinned by a differential test). It
reuses Sound.lean's CNF semantics (`litHolds` / `cnfHolds` / `unsat`) so
the encoder's output is judged by the meaning `lrat_check_sound` refutes.
`sorry`-free, axiom-clean (pinned in `AxiomCheck.lean`), a default
`lake build` target:

```lean
/-- DIMACS variable v is AIG node v - 1's simulated value (cnf_lit). -/
def simAsn (vals : List Bool) : Asn := fun v => vals.getD (v - 1) false

theorem tseitin_sat_preserving (aig : Aig) (outputs : Slice Lit)
    (inp : List Bool) (L : Nat)
    (hwf : AigWF aig.nodes.val L)
    (h0 : aig.nodes.val[0]? = some Node.False)
    (hi32 : (aig.nodes.val.length : Int) ≤ I32.max)
    (hcap : 1 + 3 * aig.nodes.val.length + outputs.val.length < Usize.max)
    (houts : ∀ l ∈ outputs.val,
      l.node.val < aig.nodes.val.length ∧
      pEvalLit (pSim inp aig.nodes.val) l = true) :
    tseitin aig outputs ⦃ cnf =>
      cnfHolds (simAsn (pSim inp aig.nodes.val)) (cnf.val.map (fun c => c.val)) ⦄

theorem tseitin_satisfiable … :
    tseitin aig outputs ⦃ cnf => ¬ unsat (cnf.val.map (fun c => c.val)) ⦄

/-- The two proven halves meet: an accepted LRAT certificate against the
    encoded CNF means no input assignment satisfies the asserted outputs. -/
theorem tseitin_refutes_outputs … (henc : tseitin aig outputs = ok cnf)
    (hchk : kernel.check_steps ⟨cnf.val, cnf.property⟩ steps
      = ok (core.result.Result.Ok ())) :
    ∀ inp : List Bool, ¬ (∀ l ∈ outputs.val,
      l.node.val < aig.nodes.val.length ∧
      pEvalLit (pSim inp aig.nodes.val) l = true)
```

Scope, stated plainly: this is a theorem about the kernel encoder over the
kernel AIG. In phase 1 that was a *reference* copy of the shipped
`cnf.rs` / `aig.rs`, reached only through the differential tests in
`blast_kernel.rs` (gate identity and clause-for-clause equality); since
phase 3 (below) the kernel encoder is the one the solver runs, and
`cnf.rs` / `aig.rs` are out of the production path. The reference XOR
gadget is gate-identical to `aig::xor` since phase 1 (it was the same
function as a different three-gate circuit before — the same CNF only up
to equisatisfiability).

## The term-DAG encoder and the compaction pass (issue #192, phase 3)

Three more hand-written files close the query→CNF gap from the term DAG
down (`sorry`-free, axiom-clean, pinned in `AxiomCheck.lean`, default
`lake build` targets):

- `BlasterFrame.lean` — structural "frame" lemmas (prefix, gate budget,
  `AigWF`, output range) for every rule that lacked one, and the leaf
  specs of the encoder's helpers (`word_inputs`, `word_bits`, `lit_word`).
- `BlasterDag.lean` — the DAG semantics directly over Lean `BitVec`
  (`dagSim`, `dagWidths`, `DagWF`) and the encoder's soundness:

```lean
theorem encode_sound (aig : Aig) (ns : Slice DagNode) (bits : Slice Bool)
    (roots : Slice Std.Usize) (W : Nat)
    (hne : 0 < aig.nodes.val.length) (h0 : aig.nodes.val[0]'hne = Node.False)
    (hwf0 : AigWF aig.nodes.val 0)
    (hdag : DagWF ns.val bits.val.length)
    (hW : ∀ w ∈ dagWidths ns.val, w ≤ W)
    (hcap : aig.nodes.val.length + ns.val.length * gateBound W ≤ Usize.max)
    (hroots : ∀ r ∈ roots.val, r.val < ns.val.length ∧ (dagWidths ns.val).getD r.val 0 = 1) :
    encode aig ns bits roots ⦃ p =>
      aig.nodes.val <+: p.2.nodes.val ∧
      AigWF p.2.nodes.val (dagNin ns.val) ∧
      p.1.1.val.length = ns.val.length ∧
      (∀ (inp : List Bool) (j : Nat) (hj : j < p.1.1.val.length),
        Denotes (pSim inp p.2.nodes.val) (p.1.1.val[j]).val
          ((dagSim inp bits.val ns.val).getD j dDflt).1
          ((dagSim inp bits.val ns.val).getD j dDflt).2) ∧
      p.1.2.val.length = roots.val.length ∧
      (∀ l ∈ p.1.2.val, l.node.val < p.2.nodes.val.length) ∧
      ∀ (inp : List Bool) (k : Nat) (hk : k < p.1.2.val.length),
        pEvalLit (pSim inp p.2.nodes.val) p.1.2.val[k]
          = dagBool inp bits.val ns.val (roots.val.getD k 0#usize).val ⦄
```

- `BlasterCompact.lean` — the folding + hashing pass preserves every
  literal's simulation value, whatever the (untrusted, checked) hints say.
  Since v0.38.0 (#314) one more fold is a case of `compact_and_spec`: when
  a hint asks for it, `mux_fold` recognises `!(g&r) & !(!g&r)` and returns
  `!r` (`mux_fold_spec`). The statement below did not change:

```lean
theorem compact_sound (aig : Aig) (hints : Slice Std.Usize) (L : Nat)
    (hwf : AigWF aig.nodes.val L)
    (hne : 0 < aig.nodes.val.length)
    (h0 : aig.nodes.val[0]'hne = Node.False) :
    compact aig hints ⦃ p =>
      p.2.val.length = aig.nodes.val.length ∧
      AigWF p.1.nodes.val L ∧
      0 < p.1.nodes.val.length ∧
      p.1.nodes.val[0]? = some Node.False ∧
      p.1.nodes.val.length ≤ aig.nodes.val.length ∧
      (∀ l ∈ p.2.val, l.node.val < p.1.nodes.val.length) ∧
      ∀ (inp : List Bool) (j : Nat) (hj : j < p.2.val.length),
        pEvalLit (pSim inp p.1.nodes.val) p.2.val[j]
          = (pSim inp aig.nodes.val).getD j false ⦄
```

- `BlasterCapstone.lean` — `dag_refuted` (and `dag_refuted_raw`, without
  the compaction): `encode` + `compact` + `map_word` + `tseitin` + an
  accepted `check_steps` run ⟹ `∀ inp, ¬ (∀ k, dagBool inp bits ns roots[k]
  = true)`. The full statement is in `docs/formal-verification.md`. The
  solver runs exactly this composition (`solver.rs::lower_with`); what
  stays unproven above it is the DAG builder (`dag.rs`), canon, the
  default path's rewrite of the derived ops, the sliver and the front ends.
- `BlasterDerived.lean` (issue #192 phase 5 / v0.28.0) — the five
  formerly derived operations as proven composite rules, each against the
  Lean `BitVec` operation SMT-LIB names: `blast_bvnot_bitvec` (`~~~A`),
  `blast_neg_bitvec` (`-A`), `blast_rotl_bitvec` (`A.rotateLeft (B.toNat
  % w)`, every width — `rotateRight_neg_eq_rotateLeft` is the power-of-two
  identity, false elsewhere), `blast_sdiv_bitvec` (`A.smtSDiv B`:
  `sshiftRight_last`, `xor_sub_signMask`, `sdiv_construction`) and
  `blast_srem_bitvec` (`A.srem B`: `srem_eq_sub_smtSDiv_mul`), with
  frames; also the home of the harvesting infrastructure (`harvest`,
  `bin_pure_of_sim`, `sim_of_pure`, `WordFrame`) BlasterDag builds on.
  `encode_node_spec` has 37 arms since; `gateBound` is `70·W² + 70·W + 1`.

## The term-to-DAG correspondence check (issue #192, phase 7 / TR-069)

`TermCheck.lean` proves `kernel::check_term_dag` — the trusted check
that the DAG a certificate carries (what `check_query` refutes and
`check_query_model` satisfies) is a semantics-preserving rewrite of the
TERM the caller asked, along an untrusted index map — and composes it
with the two query-level capstones. `sorry`-free, axiom-clean (pinned
in `AxiomCheck.lean`), a default `lake build` target:

```lean
theorem check_term_unsat_sound … (ht : kernel.check_term_dag t tbits troots map ns bits roots = ok (Ok ()))
    (hq : kernel.check_query ns bits roots hints steps = ok (Ok cnf)) :
    ∀ inp0 : List Bool, ¬ (∀ k (hk : k < troots.val.length),
      dagBool inp0 tbits.val t.val (troots.val[k]).val = true)

theorem check_term_model_sound … (ht : …) (hm : kernel.check_query_model ns bits roots inp1 = ok (Ok ())) :
    ∃ inp0 : List Bool, VarsAgree t.val ns.val map.val inp0 inp1.val ∧
      ∀ k (hk : k < troots.val.length), dagBool inp0 tbits.val t.val (troots.val[k]).val = true

theorem term_verdicts_exclusive … : False
theorem check_input_value_sound … : ∀ k < w.val, inp.val.getD (offset.val + k) false = value.val.testBit k
```

The term is a `DagNode` list with variables shared by name only, so its
semantics is `dagSim`; the proof is the induction `corr_values` (every
mapped term node has the value of its image) over a syntactic
correspondence the main loop establishes, with `const_indep` (a
constant-valued node's value does not depend on the inputs — the fold
rule) and the two transports `pullback` / `pushforward` between a term
assignment and a DAG assignment. `docs/formal-verification.md` and
`docs/design/query-cnf-gap.md` (phase 7) state what is and is not
covered.

## The proven flattener (TR-073 / v0.34.0)

`TreeFlatten.lean` proves `kernel::term_kernel::flatten_tree` — the
trusted flattening of the caller's TREES (the kernel's own `TBv` /
`TArray` / `TArgs` / `TBool`, variables, arrays and functions by NAME)
into the node lists `check_term_dag` and `check_sliver_lowering` are
stated over — and composes it with the phase-7 and TR-072 capstones, so
the answer rests on the query as the caller built it. The tree gets a
semantics of its own (`treeBv` / `treeBool`: `dagNodeVal`'s arms over
the children's values, an environment `TEnv := Name → (w : Nat) →
BitVec w`, interpretations `NArrs` / `NUfs` keyed by name); the proof
is a structural induction over the tree with the generated
`partial_fixpoint` definitions unfolded (every lemma is partial
correctness, `= ok … → …`), a structural invariant of the flattening
state (`Inv`: consistent tables, injective names — one node per name,
one name per node — constant memo entries over their own bits) and a
per-subtree conclusion stated for every later state (`TreeCorr`). The
two transports are `layout_exists` (an environment lays out into
inputs) and `envOf_agree` (inputs read back by name, well defined by the
injectivity the kernel's lookup establishes — no untrusted width guard
in the proof). `sorry`-free, axiom-clean (pinned in `AxiomCheck.lean`),
a default `lake build` target:

```lean
theorem flatten_tree_sound (ts : Slice TBool) (f : Flat) (h : flatten_tree ts = ok (Ok f)) :
    Inv f ∧ f.roots.val.length = ts.val.length ∧
    ∀ env arrs ufs inp, VarAgree f env inp → ∀ k (hk : k < ts.val.length),
      extBool inp f.bits.val (arrsI f arrs) (ufsI f ufs) f.side.val f.nodes.val (rootOf f k)
        = treeBool env arrs ufs ts.val[k]

theorem tree_unsat_sound … (hf : flatten_tree ts = ok (Ok f)) (hp : project_core e = ok (Ok t))
    … (ht : check_term_dag …) (hq : check_query …) :
    ∀ (env : TEnv) (arrs : NArrs) (ufs : NUfs), ¬ TreeSat env arrs ufs ts.val
theorem tree_model_sound … (hm : check_query_model …) (hb : check_tree_model vn vw map ns inp2 values = ok true) :
    ∃ env : TEnv, (∀ arrs ufs, TreeSat env arrs ufs ts.val) ∧
      ∀ k < nvars f, img map.val (varNodeOf f k) ≠ NONE →
        env (varName f k) (varWidthOf f k) = BitVec.ofNat (varWidthOf f k) (values.val.getD k 0#u128).val
theorem tree_verdicts_exclusive … : False
theorem ext_tree_unsat_sound … (hs : check_sliver_lowering …) … : ∀ env arrs ufs, ¬ TreeSat env arrs ufs ts.val
theorem ext_tree_model_sound … (hb : check_tree_model_ext …) : ∃ env narrs' nufs' arrs ufs inp1, TreeSat env narrs' nufs' ts.val ∧ …
theorem ext_tree_verdicts_exclusive … : False
```

## The SAT-witness checker (TR-038 → TR-044 / VER-039)

`SatWitness.lean` extends the same semantics — nothing in `Sound.lean`
changes; `asnOf` is the only new definition — to the SAT direction,
`kernel::check_sat` / `kernel::check_binding` (the re-checkable witness of
TR-038), with four theorems, `sorry`-free and a default `lake build` target:

```lean
/-- DIMACS variable v ≥ 1 reads assignment[v-1]; past the end reads false. -/
def asnOf (assignment : List Bool) : Asn := fun v => assignment.getD (v - 1) false

theorem check_sat_sound
    (cnf : Slice (alloc.vec.Vec Std.I32)) (assignment : Slice Bool)
    (h : kernel.check_sat cnf assignment = ok (core.result.Result.Ok ())) :
    cnfHolds (asnOf assignment.val) (cnf.val.map (fun c => c.val))

theorem check_sat_satisfiable … : ¬ unsat (cnf.val.map (fun c => c.val))

theorem check_binding_sound
    (assignment : Slice Bool) (bits : Slice Std.I32) (value : Std.U128)
    (h : kernel.check_binding assignment bits value = ok (core.result.Result.Ok ())) :
    ∀ k, (hk : k < bits.val.length) →
      value.val.testBit k = decide (litHolds (asnOf assignment.val) bits.val[k])

theorem verdicts_exclusive
    (cnf : Slice (alloc.vec.Vec Std.I32)) (steps : Slice Step) (assignment : Slice Bool)
    (hfit : cnf.val.length + steps.val.length ≤ Std.Usize.max)
    (hu : kernel.check_steps cnf steps = ok (core.result.Result.Ok ()))
    (hs : kernel.check_sat cnf assignment = ok (core.result.Result.Ok ())) : False
```

- The CNF is the ACTUAL `check_sat` argument (`cnf.val`); the bundle, its
  hash check and its parser stay untrusted, exactly as for UNSAT.
- `asnOf`'s out-of-range default is never load-bearing: the strong form
  `check_sat_witnessed` shows every accepted clause has a literal the kernel
  validated (nonzero, non-`MIN`), read from a real slot
  (`1 ≤ |lit| ≤ |assignment|`) and found true.
- All four are axiom-clean (`#print axioms` = the three standard axioms),
  pinned in `AxiomCheck.lean`. That pin is what surfaced the regression
  described above: `clause_satisfied` originally computed `|lit|` with
  `i32::unsigned_abs` (no Aeneas model → opaque `axiom` in `Kernel.lean`),
  and the first TR-044 proof had to state the `check_sat` family
  conditionally on that function's contract. The kernel now spells `|lit|`
  exactly once, through `lit_var` (as `check_binding` always did), and the
  *Generated models carry no axioms* CI step fails on any recurrence.
- Kernel-review finding, recorded in the file header rather than papered
  over: `clause_satisfied` stops at the first true literal, so literals after
  it in an already-satisfied clause are not validated. Soundness is
  unaffected (a clause with a true literal holds whatever else it contains),
  which is why the spec speaks of "a witnessing literal", not "every literal
  in range".

## Proof files

Every `.lean` file in this directory, what it is and whether it is built by
the required *Lean model + soundness proof* job. `claims.yaml` checks this
list against the directory, both ways.

- `Kernel.lean` — the Aeneas-generated model of `crates/ordeal-lrat`
  (checker + lowering + sliver check + flattener). A build product of
  `regen.sh`, `.gitignore`d, never committed. Default `lake build` target.
- `CnfSpec.lean` — the CNF semantics `lrat_check_sound` is stated in
  (`Asn`, `litHolds`, `clauseHolds`, `cnfHolds`, `unsat`); definitions only,
  so the comparator challenge can import the statement without the proof.
  Default target.
- `Sound.lean` — the pure RUP checker, `pure_check_sound`,
  `kernel_refines_pure`, `lrat_check_sound`. Default target.
- `SatWitness.lean` — `check_sat_sound`, `check_sat_satisfiable`,
  `check_binding_sound`, `verdicts_exclusive`. Default target.
- `BlasterProof.lean` — the pure AIG simulator and the bitwise rules.
  Default target.
- `BlasterArith.lean` — ripple-carry add / sub / ult. Default target.
- `BlasterCmp.lean` — comparisons, equality, ite, structural ops. Default
  target.
- `BlasterShift.lean` — the barrel shifter at every width. Default target.
- `BlasterMul.lean` — the shift-add multiplier. Default target.
- `BlasterDiv.lean` — the restoring divider. Default target.
- `BlasterRotr.lean` — rotate-right at every width. Default target.
- `BlasterTseitin.lean` — `tseitin_sat_preserving`, `tseitin_satisfiable`,
  `tseitin_refutes_outputs`. Default target.
- `BlasterFrame.lean` — frame lemmas and the encoder helpers' specs.
  Default target.
- `BlasterDerived.lean` — the five formerly derived ops as proven rules.
  Default target.
- `BlasterCompact.lean` — `compact_sound`, incl. the mux fold
  (`mux_fold_spec`, #314). Default target.
- `BlasterDag.lean` — the DAG semantics `dagSim` and `encode_sound`.
  Default target.
- `BlasterCapstone.lean` — `dag_refuted`, `dag_refuted_raw`. Default
  target.
- `QueryCheck.lean` — `dag_wf_spec`, `check_query_sound`,
  `check_query_refutes_cnf`, `check_query_model_sound`,
  `query_verdicts_exclusive`. Default target.
- `TermCheck.lean` — `check_term_dag_sound`, `check_term_unsat_sound`,
  `check_term_model_sound`, `term_verdicts_exclusive`,
  `check_input_value_sound`. Default target.
- `SliverCheck.lean` — `check_sliver_lowering_sound`,
  `check_sliver_unsat_sound`, `check_sliver_model_sound`,
  `sliver_verdicts_exclusive`. Default target.
- `TreeFlatten.lean` — `flatten_tree_sound` and the six tree capstones.
  Default target.
- `EchoSpec.lean` — the SMT-LIB model the certified query echo is proven
  against (issue #281, E1): S-expressions and their text (`render`), the
  reader (`lex`), interpretations and the value of a term (`den`),
  `ScriptSat` / `TextSat`. A specification, validated against Z3, not
  proven equal to the standard; no theorems. Default target.
- `Echo.lean` — the printer `kernel::echo_kernel` against that model:
  `lex_render`, `echo_term_sound` / `echo_ext_sound` (the printed script
  is satisfied exactly when the node list's roots are),
  `echo_term_well_sorted` / `echo_ext_well_sorted` (that script is well
  formed under every interpretation, so the equivalence is not vacuous),
  `echo_unsat_sound` / `echo_ext_unsat_sound` (composed with the term and
  sliver capstones) and their text forms. Default target.
- `AxiomCheck.lean` — the `#guard_msgs`-pinned `#print axioms` of every
  capstone (the axiom gate). Default target.
- `DiffCheck.lean` — the TR-035 dual-mechanisation differential
  executable (`lake exe diffcheck`), run by the same CI job.
- `lakefile.lean` — the Lake package: the Aeneas support library pinned to
  the translator's revision, one `lean_lib` per file above.

## Comparator: the headline statements, checked against the proofs

Three theorems have their trusted statement in `Challenge/` (each with
`sorry`), one config each in `comparator/`: `lrat_check_sound` (solution
`Sound`), `check_query_sound` (`QueryCheck`) and `echo_unsat_sound` (`Echo`).
The required Lean CI job runs [leanprover/comparator](https://github.com/leanprover/comparator)
(`scripts/comparator_check.sh`): each solution must prove exactly its
challenge's statement, use no axiom beyond propext / Quot.sound /
Classical.choice, and be accepted by the Lean kernel and by nanoda. The
theorem list is derived from `comparator/*.json`, every listed theorem must be
pinned in `AxiomCheck.lean`, and every challenge must have a config.
`scripts/comparator_controls.sh` plants a weakened statement, an extra axiom
and a renamed theorem, and each must be refused. They run on every push to
main and on PRs that touch `lean/`, the comparator scripts or `ci.yml`
(`scripts/comparator_controls_needed.sh`). comparator runs its builds in a
landrun sandbox, pinned to landrun 5283024; landrun main drops the `--` that
comparator passes to lean4export, and the job checks argv handling first. A PR that changes a challenge,
a config, `CnfSpec.lean` or `EchoSpec.lean` changes what is claimed and is
flagged for the owner (`scripts/check_challenge_files.sh`). `dagBool`, used by
`check_query_sound`, is still defined in `BlasterDag.lean`.

## Trust boundary (what the proof does and does not cover)

The theorem is about the **Aeneas-generated model** (`Kernel.lean`). That
model is **generated, not checked** (TR-034): it is a `.gitignore`d build
product — there is no committed model that could go stale — and the required
*Lean model + soundness proof* CI job re-runs Charon + Aeneas
(`lean/regen.sh all`, pins single-sourced in `lean/toolchain-pins.env`)
**before every proof build**, so the proofs always certify the translation of
the current `kernel.rs` by construction. (Freshness was originally planned as
a separate drift-diff workflow — issue #44 — which this construction absorbed
and retired; see `docs/design/checker-single-sourcing.md`.)

What remains trusted, then: `lrat_check_sound` is a mechanized proof modulo
(a) the three standard Lean axioms plus Lean's kernel, and (b)
**Charon/Aeneas translation faithfulness** at the pinned revisions — the
translator is a research tool and not itself verified. That residual is now
witnessed adversarially by the TR-035 dual-mechanisation differential
(CI-gated): ordeal's Aeneas-proven checker is differenced against Lean core's
independently verified `Std.Tactic.BVDecide.LRAT.check` on a shared
pristine + mutant certificate corpus, and any verdict disagreement fails CI.

Above the checker, the same residual applies to every other theorem in this
directory (they are all stated over the same generated model), and two
pieces of Rust outside the trusted crate are trusted without proof. What
stays trusted, on every path, unless the consumer checks the echo (next
sentence): the SMT-LIB / Verus front ends, the 1:1 copy of the trees
into the kernel's mirror type (`crates/ordeal/src/mirror.rs`, one
`match` arm per constructor;
for a shared-term DAG, the node-for-node copy in
`crates/ordeal/src/shared.rs`), and the toolchain — Lean's kernel with its
three standard axioms, the pinned Charon/Aeneas translation of the Rust
source, and rustc. A consumer who checks an `unsat` bundle's certified
echo against their own script (`ordeal echo-check`, `ordeal-cert/v5`)
trusts, instead of the front ends and the mirror copy, the solver and
parser that decide that comparison, the script `echo-check` writes, and
the Lean model of SMT-LIB meaning the printer is proven against
(`lean/EchoSpec.lean`). (Single-sourced in
`docs/formal-verification.md`; gated
by `claims.yaml`.)

Two developer notes:
- The Aeneas *support library* carries a few `sorry`s of its own
  (`Aeneas/Std/{Slice,StringIter}.lean`). `#print axioms` above confirms
  `lrat_check_sound` does **not** depend on any of them — the theorem is
  axiom-clean regardless.
- Upstream Aeneas extraction bug (workaround in place): assigning an enum
  constant through an index projection (`clauses[i] = None`) extracts as a
  unit store (`Slice.update … ()`), which does not type-check; routing the
  write through a plain `&mut` helper (`clear_slot`) extracts correctly.
  Minimal repro = `kernel.rs` at the commit before `clear_slot` + `regen.sh`.
  Worth reporting to AeneasVerif/aeneas.

With the theorem discharged, an `Unsat` from ordeal is backed by a certificate
whose acceptance criterion is **proved in Lean 4** to imply unsatisfiability
of the CNF it was checked against — and, through the proven lowering and
checks of the sections above (`check_query_sound`, `check_term_unsat_sound`,
`check_sliver_unsat_sound`, `tree_unsat_sound`, `ext_tree_unsat_sound`), of
the query as the caller built it, modulo the trust boundary stated above
(#182 was the bug this closes; #192 tracks it). Not merely validated by a
mutation-tested Rust checker. There is no open mathematics and no open
freshness gap: the model is regenerated under the same required CI job that
proves it.

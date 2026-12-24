# Paper 2 --- Compositional Approximate Refinement and a Fixed-Width/Width-Generic Bridge

Self-contained IEEEtran conference paper (target: CPP / FMCAD / ITP) on the
SilicaMine Lean 4 calculus of approximate refinement for synchronous sequential
circuits, and on the hybrid verification bridge that pairs width-generic
induction with fixed-width `bv_decide` leaves.

## Summary

The paper's centrepiece is `ApproxRefines`: a circuit `impl` approximately
refines a circuit `spec` with budget `eps` when their real-valued observations
differ by at most `eps` on every input stream and at every cycle.  The paper
proves the structural laws (reflexivity, symmetry, monotonicity, transitivity
with additive budgets), the parallel rules for a pointwise maximum observer
(`max {eps1, eps2}`) and a sum observer (`eps1 + eps2`), the serial rule with a
Lipschitz gain (`L * eps1 + eps2`), linear accumulation (`t * eps`), and
contractive feedback (`eps / (1 - alpha)` for `0 <= alpha < 1`).  It then
defines the circuit constructors `par`, `seq`, and `mapOut`, packages a
truncated multiplier as a registered circuit, and proves that the circuit
refines exact multiplication at every cycle with a uniform real budget.  A
separate width-generic exact multiplier (`Arithmetic/Multiplier.lean`, eight
theorems) supplies the exact endpoint: `mul W a b` holds `a.toNat * b.toNat`
in `2W` bits for every width, and `Arithmetic/MulRefinement.lean` proves that
the truncated circuit refines it (`truncMul_approxRefines_mul`).

A latency index (`Core/LatencyRefinement.lean`, eight theorems) removes the
same-cycle restriction of `ApproxRefines`: `LatencyRefines obs eps l C F`
compares the circuit at cycle `t + l` with the stream specification `F` at
cycle `t`, so a register costs one cycle and no error
(`latencyRefines_register`), serial latencies add with the same Lipschitz gain
(`latencyRefines_seq`), and a `k + 1`-stage 1-Lipschitz pipeline has latency
`k + 1` and error at most the sum of its per-stage errors
(`pipeApprox_latency`).  Throughput is deliberately not an index: the circuit
model consumes one input per cycle, and the audit includes a negative control
showing that dropping the latency shift is unsound.

An additive closure-soundness module (`Spec/ClosureSoundness.lean`, ten
theorems) uses the frozen deadline-indexed `CostRefines` relation (defined in
the companion RTL-link paper) without editing it: under
`DeadlineWitnessUnique`, a reachable gap witness refutes the golden contract
(`costRefines_reveals_mutant`), mutant survival is equivalent to the absence
of a zero-tolerance gap witness (`survivor_iff_no_witness`), and the
witness-indexed `BugClass` classifies `revealed` / `tolerated` / `equivalent`
cases.  The latency-side reveal (`latencyRefines_reveals_mutant`) is only a
boundary witness derived from `latencyRefines_weaken`, not the novelty core.
The layer is a reformalization and additive artifact extension; no general
closure-soundness or mutation-testing novelty is claimed.

The second half is the verification bridge.  Width-generic structural induction
over the bit width supplies the specification of record for a ripple-carry and
a parallel-prefix adder; `bv_decide` (verified bit-blasting, CaDiCaL + LRAT)
discharges independent fixed-width leaves at `W = 4, 8, 16, 32`.  Two
propositions are proved twice at `W = 16` (once by SAT, once by instantiating
the generic theorem), and a third concrete-width corollary instantiates the
structural equivalence, so a regression in either checker becomes a compile
error.  The bridge module has four dependency layers: fragment lemmas that put
`lsb`/`tail`/`snocLsb` into the bit-blasting fragment, generic bit-vector
identities, the eight adder leaves, and the three concrete-width corollaries.

Counts: this paper owns **17 modules** with **183 theorems among 250 indexed
declarations**.  The whole artifact has 2109 declarations (1283 theorems and
826 non-theorem entries) over 102 modules and 91 registry targets, all of which
have artifacts.  `verify.sh` exits 0; the sources contain no `sorry`, no
`admit`, and no hand-written axiom.

The G4 audit for the bridge task (`bv-decide-bridge`) compiles a vacuity
witness (2.83 s) and kills 2/2 semantic mutants:
`mutant_rca_ignores_carry_in` (2.72 s) and `mutant_wrong_trunc_mask` (2.67 s),
both refuted by a bit-blasting counterexample.  The latency task
(`latency-refinement`) compiles its vacuity witness (4.04 s) and kills 3/3
mutants: `mutant_zero_latency` (3.61 s), `mutant_latency_k` (3.82 s), and
`mutant_first_stage_only` (3.54 s), each an unsolved goal from the intended
counterexample.  The closure-soundness task (`kernel-closure-soundness`)
compiles its vacuity witness in 3.91 s and kills 4/4 logged mutants (1/1
reviewer-authored in the logged run; a further independent `indep_*` file on
disk was added after the log), with a 79-assertion exact-arithmetic cross-check
that also catches the flipped gap inequality and collapsed deadline window.

## Section-to-module table

| Section | Module | Theorems | Declarations |
| --- | --- | ---: | ---: |
| II (circuit model, temporal induction) | `Core/Circuit.lean` | 3 | 6 |
| II (simp attribute, Bool lemmas) | `Core/Tactics.lean` | 3 | 3 |
| III--VIII (relation, composition, constructors, instance) | `Core/ApproxRefinement.lean` | 26 | 36 |
| VI (latency index, registers, pipeline) | `Core/LatencyRefinement.lean` | 8 | 14 |
| IX (bit-vector decomposition) | `Core/BitVecExt.lean` | 8 | 11 |
| IX (1-bit adder spec) | `Arithmetic/FullAdder.lean` | 4 | 7 |
| IX (width-generic ripple-carry adder) | `Arithmetic/RippleCarryAdder.lean` | 5 | 6 |
| IX (width-generic prefix adder) | `Arithmetic/PrefixAdder.lean` | 11 | 17 |
| VIII (width-generic exact multiplier) | `Arithmetic/Multiplier.lean` | 8 | 11 |
| VIII (approx-to-exact refinement) | `Arithmetic/MulRefinement.lean` | 5 | 6 |
| IX (fixed-width leaves, regression pairs) | `Spec/BVDecideBridge.lean` | 20 | 20 |
| VII (deadline-window closure soundness) | `Spec/ClosureSoundness.lean` | 10 | 19 |
| X (deadline-indexed anytime refinement) | `Approx/AnytimeRefinement.lean` | 10 | 16 |
| XI (sharp softmax sensitivity, MXFP8 interface) | `Approx/SoftmaxSensitivity.lean` | 25 | 30 |
| XII (deadline-indexed stochastic rounding) | `Approx/StochasticDeadline.lean` | 10 | 14 |
| IX (stochastic rounding: deadline-indexed policy crossover) | `Approx/DeadlinePolicy.lean` | 19 | 25 |
| VIII (W-bit truncated divider feasible region) | `Approx/WidthDivider.lean` | 8 | 9 |
| **Total** | **17 modules** | **183** | **250** |

Reference RTL: `rtl/rca.sv`, `rtl/prefix_adder.sv`, and `rtl/multiplier.sv`.
The correspondence is a
manual table in `docs/rtl_correspondence.md`, not a machine-checked refinement;
no theorem in the paper states that a SystemVerilog module implements the Lean
model.  The multi-stage systolic composition mentioned in the text lives
elsewhere in the artifact and is not part of this paper's 17 modules.

## Consistency check

Run from the repository root:

```bash
python3 papers/check_papers.py approx-refinement
```

The checker verifies that every `\cite` key exists in `references.bib`, every
`\ref` has a `\label`, environments are balanced, the source is ASCII-only, no
placeholder markers remain, every `\lean{...}` identifier exists in
`research/memory/lemma_index.json`, and the claimed counts (183 theorems,
17 modules) match the index.

## Build

TeX Live is not installed in the artifact environment, so the PDF is built in CI
or on a workstation with a full TeX distribution.

```bash
cd papers/approx-refinement
make                # latexmk: pdflatex + bibtex + reruns
make quick          # one pdflatex pass (syntax check)
make clean          # remove auxiliary files (keeps main.pdf)
make distclean      # remove auxiliary files and main.pdf
make view           # open the built PDF
```

The paper needs only standard packages: `IEEEtran`, `amsmath`, `amssymb`,
`amsthm`, `booktabs`, `array`, `url`, `xcolor`, and `listings`.  There is no
TikZ figure, no external graphic, and no shell escape: the schematics are
tables.

## Scope / non-claims

- The underlying inequalities (triangle inequality, geometric series, DC gain
  `1/(1-alpha)`) are standard analysis.  The contribution is their mechanized
  composition over time with explicit side conditions, not new mathematics.
- All-width Lean~4 functional correctness of the ripple-carry and prefix adders
  is prior art: Muller-Drechsler (arXiv:2612.30879, 2026-12-18) prove it for
  every width together with exact BDD sizes, polynomial verification cost and
  AI-written kernel-checked proofs.  The adders here are textbook instances;
  the paper claims the approximate-refinement calculus (with truncated
  multiplier/divider, anytime/stochastic-deadline and softmax instances) and
  the width-generic induction plus fixed-width `bv_decide` regression bridge,
  not adder verification or AI-assisted proof writing as novel.
- The circuit model is deterministic, untimed, and real-observed.  It has no
  clock domains, reset semantics, handshake protocol, probabilistic choice,
  timing model, or energy model.  Stalls can be encoded as stuttering
  transitions, but the paper does not reason about them.  The latency index
  records registered pipeline delay only; throughput and backpressure are not
  modelled, because the model consumes one input per cycle.
- The error index is a worst-case `L_infinity` bound.  It is sound but may be
  loose, and worst-case budgets add along composition.
- The serial rule requires the downstream specification to be Lipschitz
  pointwise in its input.  A stage that integrates must use the accumulation or
  feedback rule; a stage that is neither Lipschitz nor contractive is outside
  the calculus.
- The latency pipeline theorem covers the 1-Lipschitz case only, whose error is
  `sum e_i`.  A constant `L != 1` would give `sum L^i e_i`; that arithmetic is
  standard but not mechanized here.
- Composition is proved, but the worked instances in these 17 modules are a
  single combinational block (the truncated multiplier) and the same
  1-Lipschitz stage repeated in the pipeline.  A multi-stage development
  elsewhere in the artifact applies the composition rules over different
  operators; the exact multiplier of `Arithmetic/Multiplier.lean` is connected
  to the approximate one by `truncMul_approxRefines_mul`, a leaf-to-leaf
  refinement rather than a multi-stage composition.
- The closure-soundness layer is conditional on `DeadlineWitnessUnique` (the
  `D=1` witness shows the hypothesis is necessary), classifies a mutant only
  relative to fixed golden/mutated goals and an event predicate, and imports
  the frozen `CostRefines` relation from Paper 7 without redefining it.  It is
  a reformalization/artifact extension: general closure-soundness metrics,
  faithfulness/definition-mutation testing, and LLM-written proof or SVA/bridge
  pipelines are prior art and are not claimed as new; no 2QBF/SMT solver,
  `decide` over a frozen mutant list, or external faithfulness claim is added.
- The 20 bridge theorems are not axiom-free as a module: 15 of them call
  `bv_decide` and carry its generated LRAT trust axiom, and the task whitelist
  includes `Lean.ofReduceBool` and `Lean.trustCompiler` besides `propext`,
  `Classical.choice`, and `Quot.sound`.  The two fragment lemmas and the three
  instantiation corollaries are proved by arithmetic and rewriting.
- The RTL correspondence is manual and not machine-checked.  "Verified" in the
  paper always means verified against the Lean model, never against silicon.
- Benchmarks come from one host (4 logical CPUs, Lean 4.36.0), use the minimum
  of three repeats, and report process-level wall time with a subtracted
  baseline; per-property differences below about 0.05 s are at the noise floor.
- The G4 audit table covers three representative tasks and nine mutants, a
  smoke test rather than a mutation score, and says nothing about the
  false-negative rate of the vacuity witness.
- Counts and timings are read from `research/memory/lemma_index.json`,
  `docs/benchmark_scaling.md`, and `research/logs/proof_log.jsonl`; the full
  build was not re-run in the environment where the manuscript was prepared.

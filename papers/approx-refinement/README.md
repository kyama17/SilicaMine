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

Counts: this paper owns **10 modules** with **93 theorems among 123 indexed
declarations**.  The whole artifact has 526 declarations (298 theorems,
23 modules) over 24 registry targets, all of which have artifacts.  `verify.sh`
exits 0; the sources contain no `sorry`, no `admit`, and no hand-written axiom.

The G4 audit for the bridge task (`bv-decide-bridge`) compiles a vacuity
witness (2.83 s) and kills 2/2 semantic mutants:
`mutant_rca_ignores_carry_in` (2.72 s) and `mutant_wrong_trunc_mask` (2.67 s),
both refuted by a bit-blasting counterexample.

## Section-to-module table

| Section | Module | Theorems | Declarations |
| --- | --- | ---: | ---: |
| II (circuit model, temporal induction) | `Core/Circuit.lean` | 3 | 6 |
| II (simp attribute, Bool lemmas) | `Core/Tactics.lean` | 3 | 3 |
| III--VII (relation, composition, constructors, instance) | `Core/ApproxRefinement.lean` | 26 | 36 |
| VIII (bit-vector decomposition) | `Core/BitVecExt.lean` | 8 | 11 |
| VIII (1-bit adder spec) | `Arithmetic/FullAdder.lean` | 4 | 7 |
| VIII (width-generic ripple-carry adder) | `Arithmetic/RippleCarryAdder.lean` | 5 | 6 |
| VIII (width-generic prefix adder) | `Arithmetic/PrefixAdder.lean` | 11 | 17 |
| VII (width-generic exact multiplier) | `Arithmetic/Multiplier.lean` | 8 | 11 |
| VII (approx-to-exact refinement) | `Arithmetic/MulRefinement.lean` | 5 | 6 |
| VIII (fixed-width leaves, regression pairs) | `Spec/BVDecideBridge.lean` | 20 | 20 |
| **Total** | **10 modules** | **93** | **123** |

Reference RTL: `rtl/rca.sv`, `rtl/prefix_adder.sv`, and `rtl/multiplier.sv`.
The correspondence is a
manual table in `docs/rtl_correspondence.md`, not a machine-checked refinement;
no theorem in the paper states that a SystemVerilog module implements the Lean
model.  The multi-stage systolic composition mentioned in the text lives
elsewhere in the artifact and is not part of this paper's 10 modules.

## Consistency check

Run from the repository root:

```bash
python3 papers/check_papers.py approx-refinement
```

The checker verifies that every `\cite` key exists in `references.bib`, every
`\ref` has a `\label`, environments are balanced, the source is ASCII-only, no
placeholder markers remain, every `\lean{...}` identifier exists in
`research/memory/lemma_index.json`, and the claimed counts (93 theorems,
10 modules) match the index.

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
- The circuit model is deterministic, untimed, and real-observed.  It has no
  clock domains, reset semantics, handshake protocol, probabilistic choice,
  timing model, or energy model.  Stalls can be encoded as stuttering
  transitions, but the paper does not reason about them.
- The error index is a worst-case `L_infinity` bound.  It is sound but may be
  loose, and worst-case budgets add along composition.
- The serial rule requires the downstream specification to be Lipschitz
  pointwise in its input.  A stage that integrates must use the accumulation or
  feedback rule; a stage that is neither Lipschitz nor contractive is outside
  the calculus.
- Composition is proved, but the only worked instance in these 10 modules is a
  single combinational block (the truncated multiplier).  A multi-stage
  development elsewhere in the artifact applies the composition rules; the
  exact multiplier of `Arithmetic/Multiplier.lean` is connected to the
  approximate one by `truncMul_approxRefines_mul`, a leaf-to-leaf refinement
  rather than a multi-stage composition.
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
- The G4 audit covers one task and two mutants.  It is a smoke test, not a
  mutation score, and says nothing about the false-negative rate of the vacuity
  witness.
- Counts and timings are read from `research/memory/lemma_index.json`,
  `docs/benchmark_scaling.md`, and `research/logs/proof_log.jsonl`; the full
  build was not re-run in the environment where the manuscript was prepared.

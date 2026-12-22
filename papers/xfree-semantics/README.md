# Paper 8 --- Two-State from Four-State

Self-contained IEEEtran conference paper (target: CPP / CAV) on the scoped
four-state to two-state refinement of the one-bit skid-buffer RTL model, with
an X-optimism necessity witness and a width-generalised stateful detector.

**alphaXiv preprints:**

- [From Verilog to Protocols](https://www.alphaxiv.org/abs/2612.machine-checked-rtl-cycle-costs) — RTL links (Paper 7).
- [Four-State RTL Scoped Refinement and X-Optimism](https://www.alphaxiv.org/abs/2612.four-state-rtl-scoped-refinement-x-optimism) — four-state/X semantics (this paper, Paper 8).
- [Lean Hardware Verification Adversarial Audit](https://www.alphaxiv.org/abs/2612.lean-hardware-verification-adversarial-audit) — methodology and audit (Paper 4).

## Summary

RTL simulation is four-state (`0`/`1`/`X`/`Z`); RTL proofs are usually
two-state.  The paper closes the gap between the two for a single block:

- the LRM one-bit value tables with X-masking (`0 & X = 0`, `1 | X = 1`,
  `1 & X = X`, `0 | X = X`) and the expression-level `?:` merge
  (`mux4 X 1 1 = 1`, `mux4 X 1 0 = X`);
- the abstraction `alpha : FourState -> Option Bool` and a masking-aware
  `Option Bool` two-state semantics;
- the unconditional expression homomorphism `alpha_eval4`,
  `alpha (eval4 e rho) = eval2 e (alpha . rho)`;
- the scoped `XFree` / `xfreeInput` predicate over sampled controls,
  `valid = 1` registers, and the observed output, with the one-step lemma
  `rtlSkid_xfree_step` and the trace theorem `rtlSkid_xfree_trace`;
- the necessity witness `rtlSkid_xfree_necessary`: with `inData = X` under
  `inValid = 1`, the four-state observation at `t = 1` is `none`, while the
  two collapses `X -> 0` and `X -> 1` emit `some false` and `some true`.
- a stateful detector that carries `X` across cycles, marks a
  reset-uninitialized boundary, and conservatively reports a control-mux
  verdict, plus a point-wise lift to a positive word width `W` with a
  component-indexed hold and an aggregate taint count bounded by `W`
  (`xHold_step_width`, `xSticky_until_clear_width`,
  `xTaintCountW_le_width`).

## Counts and audit

The module `SilicaMine.Spec.XFreeRefinement` owns **9 theorems among 37
declarations**; `SilicaMine.Spec.XOptimismCheck` owns **23 among 49**,
`SilicaMine.Spec.StatefulXDetector` owns **10 among 16**, and the new
`SilicaMine.Spec.StatefulXDetectorWidth` owns **10 among 15**.  This paper owns
**4 modules, 52 theorems and 117 declarations**; the corpus is **1283 theorems
among 2109 declarations over 102 modules**.

`lake build` and `scripts/verify.sh` exit 0, with no `sorry`, no `admit`, and
no custom axiom.  The axiom audit prints `[propext]` for `alpha_eval4`,
`rtlSkidAbs4_init`, and `rtlSkid_xfree_step`, and `[propext, Quot.sound]` for
`rtlSkid_xfree_trace` and `rtlSkid_xfree_necessary`.  No proof uses
`bv_decide`, `native_decide`, or an external solver.  The axiom prints for the
seven issue #67 width theorems are listed in `scripts/check_axioms.lean`; its
G4 audit compiles a vacuity witness, kills 3/3 mutants, and passes the
standard-library cross-check (37 checks).

The G4 audit compiles the vacuity witness (1.19 s) and kills 5/5 mutants:

| Mutant | Author | Result |
| --- | --- | --- |
| `mutant_alpha_x_false` | implementer | killed (1.09 s) |
| `mutant_abs4_ignores_data` | implementer | killed (1.17 s) |
| `mutant_init4_valid_x` | implementer | killed (1.08 s) |
| `indep_alpha_no_z` | reviewer | killed (1.15 s) |
| `indep_xfree_inputs_only` | reviewer | killed (1.17 s) |

There is no cross-check script: the content is a semantics relation, not a
numeric computation.

## Section-to-module table

| Section | Module | Theorems | Declarations |
| --- | --- | ---: | ---: |
| II (semantics) | `Spec/XFreeRefinement.lean` | 9 | 37 |
| II (checker) | `Spec/XOptimismCheck.lean` | 23 | 49 |
| II (stateful detector) | `Spec/StatefulXDetector.lean` | 10 | 16 |
| II (width lift) | `Spec/StatefulXDetectorWidth.lean` | 10 | 15 |
| **Total** | **4 modules** | **52** | **117** |

The modules import the frozen `Spec/RtlSkid.lean` and
`Protocol/SkidBuffer.lean`; those modules belong to paper 3 and are not counted
here.

## Consistency check

Run from the repository root:

```bash
python3 papers/check_papers.py xfree-semantics
```

The checker verifies that every `\cite` key exists in `references.bib`, every
`\ref` has a `\label`, environments are balanced, the source is ASCII-only, no
placeholder markers remain, every `\lean{...}` identifier exists in
`research/memory/lemma_index.json`, and the claimed per-module theorem counts
(9 + 23 + 10 + 10) match the index.

## Build

TeX Live is not installed in the artifact environment, so the PDF is built in
CI or on a workstation with a full TeX distribution.

```bash
cd papers/xfree-semantics
make                # latexmk: pdflatex + bibtex + reruns
make quick          # one pdflatex pass (syntax check)
make clean          # remove auxiliary files
make distclean      # remove auxiliary files and main.pdf
```

The paper needs only standard packages: `IEEEtran`, `amsmath`, `amssymb`,
`amsthm`, `graphicx`, `booktabs`, `array`, `url`, `xcolor`, `listings`.  No
shell escape, TikZ, or external figure is required.

## Scope / non-claims

- The model is a shallow one-bit subset of one block, not an
  IEEE-conformant Verilog semantics.
- `Z` means only "undriven"; there is no tri-state resolution, parser,
  vector word, memory, or part-select.
- No synthesis, timing, glitch, or metastability claim.
- The table sends `and4 Z 1` to `Z` where the LRM would give `X`; the case is
  recorded and no theorem depends on it.
- The equivalence between `xfreeInput` and `to2` being defined is not proved.
- The witness shows that the two natural total collapses disagree; it is not a
  universal impossibility theorem.
- The value tables and `alpha_eval4` are finite table checks, not mathematical
  novelty.
- The width extension is point-wise plus an aggregate count: no full Verilog X
  semantics (`Z` strength, tri-state resolution, gate or transport delays), no
  synthesis or timing claim, and no Yosys/pono dependency.  The forty-two
  pre-existing results of this paper are unchanged, alphaXiv v1 stays as
  published, and no new arXiv version is made without explicit user approval.
- Counts and timings are read from `research/memory/lemma_index.json` and
  `research/logs/proof_log.jsonl`; the full build was not re-run in the
  environment where the manuscript was prepared.

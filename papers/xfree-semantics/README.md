# Paper 8 --- Two-State from Four-State

Self-contained IEEEtran conference paper (target: CPP / CAV) on the scoped
four-state to two-state refinement of the one-bit skid-buffer RTL model, with
an X-optimism necessity witness.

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

## Counts and audit

The module `SilicaMine.Spec.XFreeRefinement` owns **9 theorems among 37
declarations**.  The corpus is **629 theorems among 1023 declarations over 48
modules**; this paper owns one module.

`lake build` and `scripts/verify.sh` exit 0, with no `sorry`, no `admit`, and
no custom axiom.  The axiom audit prints `[propext]` for `alpha_eval4`,
`rtlSkidAbs4_init`, and `rtlSkid_xfree_step`, and `[propext, Quot.sound]` for
`rtlSkid_xfree_trace` and `rtlSkid_xfree_necessary`.  No proof uses
`bv_decide`, `native_decide`, or an external solver.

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
| **Total** | **1 module** | **9** | **37** |

The module imports the frozen `Spec/RtlSkid.lean` and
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
`research/memory/lemma_index.json`, and the claimed theorem count (9) matches
the index.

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
- Counts and timings are read from `research/memory/lemma_index.json` and
  `research/logs/proof_log.jsonl`; the full build was not re-run in the
  environment where the manuscript was prepared.

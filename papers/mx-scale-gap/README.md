# The E8M0 Step Bound Is Not an Error Bound

Companion short paper in the SilicaMine split-paper series.  Target venue:
DAC / ICCAD (six pages).  It is a hardware/CAD paper about MX scale selection,
not a Lean-library paper: the design problem comes first, the Lean development
is the proof method.

## Abstract

Microscaling formats pair a block of low-precision elements with one shared
E8M0 scale, but the specification fixes only the scale's encoding, not how an
encoder selects it.  The natural rule rounds `amax/448` up to a power of two.
It guarantees that no element saturates and that every quantization step stays
below twice the step of the ideal real scale; designers often read the factor
two as an error guarantee.  The paper shows that it is not one.  In Lean 4 we
define the admissible E8M0 ceil-scale, prove the no-saturation and step bounds,
and prove that for every `n` there is a block and an admissible ceil-scale
whose realized subnormal error exceeds `n` times the aligned-scale error, while
the step ratio stays below two.  A 240,000-block evaluation with a bit-exact
round-to-nearest-even E4M3 encoder shows that the typical cost is small (median
ratio to the aligned error 1.07841--1.6856 for the ceil policy) but that the
tail is not (p99 72.1292, worst block 6845.23 on heavy-tailed blocks), and that
nearest-power-of-two selection saturates 49.61--50.28% of blocks.  The closing
section gives design guidance: report the subnormal error and the zeroing
incidence, not only the step bound.

## Section-to-theorem map

| Paper section | Content | Lean module | Theorem / identifier |
| --- | --- | --- | --- |
| II | MX pipeline, three policies, related work | --- | --- |
| III-A | block, aligned scale, step, subnormal quantizer | `SilicaMine.Approx.MXScale` | `fp8Max`, `alignedScale`, `CeilScale`, `ceilScale`, `mxStepR`, `subnormalQuantize`, `mxDotBudget` |
| III-B | policy contract, no saturation, step cost, budget | `SilicaMine.Approx.MXScale` | `ceilScale_spec`, `ceilScale_no_saturation`, `ceilScale_step_lt_two`, `ceilScale_dot_budget_lt_two` |
| III-C | subnormal error floor and separation witness | `SilicaMine.Approx.MXScale` | `subnormalQuantize_error`, `scale_policy_separation` |
| III-D | rounding directions and unbounded error ratio | `SilicaMine.Approx.MXScaleGap` | `roundToInt_eq_zero_of_mem`, `roundToInt_eq_one_of_mem`, `error_ratio_unbounded`, `error_ratio_exceeds_two` |
| IV | 240,000-block sweep, ratio table, witness family | `eval/mx_scale/run.py` | --- |
| V | design implications | --- | --- |
| VI | limitations, conclusion | --- | --- |

The paper states ten theorems, all kernel-checked: six in `Approx/MXScale.lean`
and four in `Approx/MXScaleGap.lean`.  It contains one figure (the two
subnormal grids at the separation witness) and three tables (error ratios,
the realized witness family, and the Gate G4 audit).

## Consistency check

Run from the repository root:

```sh
cd /home/yamamoto/SilicaMine
python3 papers/check_papers.py mx-scale-gap
```

The checker verifies that every `\cite` key exists in this directory's
`references.bib`, every `\ref`/`\eqref` has a label, every environment is
balanced, every `\lean{...}` identifier exists in
`research/memory/lemma_index.json`, the source is ASCII-only, and no
placeholder marker remains.  This paper has no entry in the checker's
`EXPECTED` module table, so it owns no separate theorem-count claim.

Expected output:

```text
== mx-scale-gap: PASS
...
== registry paper coverage: PASS
PASS: citations, references, environments, Lean names, and counts are consistent.
```

The `note:` lines are informational (labels that are not cross-referenced
inside this paper); they are not errors.  The gate is that no `error:` line is
printed and the process exits with status 0.

## Building the PDF

TeX Live (or MacTeX/Overleaf) with `IEEEtran.cls`, `IEEEtran.bst`, TikZ/PGF,
`booktabs`, and `amsthm` is required.  No shell escape is needed.  From this
directory:

```sh
cd papers/mx-scale-gap
make
```

`make` runs `latexmk -pdf`, which performs pdflatex, bibtex, and the required
reruns.  `make quick` runs a single pdflatex pass; `make clean` removes
auxiliary files but keeps `main.pdf`; `make distclean` removes both.

## Scope and non-claims

- The development has **no total E4M3 quantizer**.  The element rounding error
  is cited from `mx_block_quant_error_bound`, which assumes a normal binade and
  a one-sided positive interval.
- The unbounded gap is **subnormal-specific for E4M3**.  In a normal binade the
  relative error is scale-independent, so the E8M0 restriction does not change
  the 1/16 bound there.
- The error family is an **existence statement for each `n`**, not an
  average-case claim.
- The evaluation is a **Python reference model**, not RTL or silicon, and the
  blocks are synthetic and i.i.d.  It checks the mechanism on 240,000 blocks;
  it does not predict a specific network.
- The three policies are the ones defined in the paper.  No claim is made about
  vendor implementations beyond them, and MXC's E2M1 measurement (0.0000 vs
  0.1892 on a 16-element block) is cited only as motivation, never as an E4M3
  result and never reproduced.
- The budget theorem covers the **scale-dependent part** of the block-dot
  bound under an explicit positivity hypothesis, not a full kernel budget.
- The Gate G4 audit is a **smoke test**: six semantic mutants across two tasks,
  all killed.  It is not a statistical mutation score.

## Files

| File | Purpose |
| --- | --- |
| `main.tex` | IEEEtran conference paper source (ASCII, pdfLaTeX) |
| `references.bib` | 12 verified entries (11 topical + `silicamine2026artifact`) |
| `Makefile` | `make`, `make quick`, `make clean`, `make distclean`, `make view` |
| `README.md` | This file |

## Related papers

Paper 1 (`papers/mxfp8-accelerator/`) covers the MXFP8 block-dot theory and
carries a short paragraph on the scale-policy result.  This companion paper is
the full treatment of the scale decision: the policy contract, the step bound,
the unbounded error family, and the 240,000-block evaluation.  The registry
assigns `Approx/MXScale` and `Approx/MXScaleGap` to paper 1, so this companion
owns no separate target slice.

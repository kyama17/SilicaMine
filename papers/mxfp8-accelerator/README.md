# Block-Scale Error Verification for Low-Precision AI-Accelerator Datapaths in Lean 4

Paper 1 of the SilicaMine split-paper series.  Target venue: DAC / ICCAD.

## Abstract

Low-precision accelerator design replaces exact arithmetic with truncated
multipliers, INT4/INT8 quantization, FP8 E4M3 elements under one shared E8M0
block exponent (MXFP8), saturating accumulators, and stochastic rounding.  For
such datapaths the relevant question is quantitative -- how far can the output
drift, for every block length, array size, and cycle count -- rather than
whether the circuit is functionally equal to a reference.  This paper presents
a machine-checked error theory for this datapath class in Lean 4, spanning 142
theorems over 11 modules.  It covers a uniform quantizer with INT4/INT8 bounds,
a dot-product bound, a bit-level truncated-operand multiplier bound, and an
optimal 2:4 structured-sparsity mask theory with a magnitude separator and a
ties-up rounding counterexample; a
total finite surrogate for FP8 E4M3 with a 1/16 binade-relative rounding
theorem and bit-level sign symmetry; an MXFP8 block theory in which the shared
scale factors out of the inner product exactly, the block dot error couples all
k elements, and an outlier-coupling law shows that one shared-exponent change
rescales every element's quantization step by the same power of two; a
weight-stationary systolic chain whose stall cycles are provably invisible and
whose arbitrary-cycle bound is attained; a composition with contractive
feedback giving a uniform stepErr/(1-alpha) bound for all t; and a saturating
accumulator with exact overflow accounting plus unbiased stochastic rounding
(an independent corroboration of FloatLib's stochastic-rounding development,
which additionally proves finite-run tail bounds)
with a 1/4 variance bound.  All results are kernel-checked, free of
placeholders, and audited by vacuity witnesses and semantic mutants (21/21
killed across the seven relevant tasks).

## Section-to-module map

| Paper section | Topic | Lean module(s) | Representative theorems |
| --- | --- | --- | --- |
| Setup | `SeqCircuit`, `ApproxRefines`, composition rules | `SilicaMine.Core.Circuit`, `SilicaMine.Core.ApproxRefinement` (companion paper) | `run_succ`, `approxRefines_seq_lipschitz`, `approxRefines_accum_linear`, `approxRefines_feedback_contraction` |
| Uniform quantization | round-to-nearest, hardware codes, dot products, truncated multiplier | `SilicaMine.Approx.UniformQuant`, `SilicaMine.Approx.ApproxMul` | `roundToInt_error`, `uniform_quant_error_bound`, `dequantize_quantizeCode`, `int4_quant_error_bound`, `int8_quant_error_bound`, `quant_dot_product_error_bound`, `approxMul_error_bound` |
| FP8 and MXFP8 | E4M3 surrogate, E8M0 scales, block dot, outlier coupling | `SilicaMine.Approx.FP8`, `SilicaMine.Approx.MXFP8` | `fp8_neg_real`, `fp8_e4m3_round_error_bound`, `mxBlockDot_eq_factored`, `mx_block_quant_error_bound`, `mx_block_dot_error_bound`, `mx_outlier_scale_coupling` |
| Systolic datapath | PEs, stalls, three-term decomposition, tight bound, leaky loop | `SilicaMine.Approx.SystolicArray`, `SilicaMine.Approx.MXFP8Systolic` | `pe_stall_invariance`, `systolic_chain_error_decomposition`, `systolic_chain_error_bound`, `systolic_array_error_tight`, `mxfp8_systolic_leaky_approxRefines` |
| Saturating accumulation | symmetric clamp, overflow penalty, stall-aware bound, stochastic rounding | `SilicaMine.Approx.SaturatingAccum` | `satClamp_overflow_penalty`, `satAcc_no_overflow`, `satAcc_error_bound`, `satAcc_error_tight`, `stochastic_round_unbiased`, `stochastic_round_variance_bound`, `stochastic_round_sum_unbiased` |
| Evaluation | module counts, RTL correspondence, Gate G4 audit | `research/memory/lemma_index.json`, `research/logs/proof_log.jsonl`, `rtl/*.sv` | 142 theorems / 241 declarations; 21/21 mutants killed |

The 11 modules owned by this paper contribute exactly 142 theorems among 241
indexed declarations: `UniformQuant` 10/19, `FP8` 9/18, `MXFP8` 10/18,
`ApproxMul` 5/9, `SystolicArray` 25/44, `MXFP8Systolic` 19/34,
`SaturatingAccum` 36/57, `MXScale` 6/13, `MXScaleGap` 4/4, `SatTree` 9/15, and
`SparseMask` 9/10.  The whole artifact has 799 declarations (490 theorems, 309
definitions) over 37 modules.

## Consistency check

Run from the repository root:

```sh
cd /home/yamamoto/SilicaMine
python3 papers/check_papers.py mxfp8-accelerator
```

The check verifies that every `\cite` key exists in this directory's
`references.bib`, every `\ref`/`\eqref` has a label, every environment is
balanced, every `\lean{...}` identifier exists in
`research/memory/lemma_index.json`, the source is ASCII-only, and the module
theorem counts match the index.

Expected output:

```text
== mxfp8-accelerator: PASS
   note: mxfp8-accelerator: label never referenced locally: ...
...
PASS: citations, references, environments, Lean names, and counts are consistent.
```

The `note:` lines are informational (labels that are not cross-referenced
inside this paper); they are not errors.  The gate is that no `error:` line is
printed and the process exits with status 0.

## Building the PDF

TeX Live (or MacTeX/Overleaf) with `IEEEtran.cls`, `IEEEtran.bst`, TikZ/PGF,
`booktabs`, `listings`, and `amsthm` is required.  No shell escape is needed.
From this directory:

```sh
cd papers/mxfp8-accelerator
make
```

`make` runs `latexmk -pdf`, which performs pdflatex, bibtex, and the required
reruns.  The same build can be invoked directly with:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

The equivalent manual sequence is:

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

A single syntax pass without bibliography is `make quick` (one pdflatex run).
`make clean` removes auxiliary files but keeps `main.pdf`; `make distclean`
removes both.

## Scope and non-claims

The paper is explicit about what is and is not proved.  In particular:

- The datapath is a **real-valued abstraction** of RTL, not a gate-level
  netlist semantics.  No timing, power, area, clock-domain, or carry-chain
  property is proved.
- FP8 is a **total finite surrogate** over all 256 codes.  Subnormals are
  decoded as `mant/512`, and the E4M3 NaN pattern receives the finite value
  480, but NaN propagation, infinities, flush-to-zero, and IEEE exception
  flags are not modeled.
- The E8M0 shared exponent is an **input** to the block model.  The
  data-dependent selection rule (for example, max-abs over the block) is not
  formalized, so the outlier results are conditional on an exponent change.
- The **RTL correspondence is manual and partial**, not a refinement proof.
  `docs/rtl_correspondence.md` tabulates the adder and protocol modules; the
  accelerator correspondence exists only as informal module headers in
  `rtl/`.  No theorem in this paper is a statement about silicon.
- Stochastic rounding is a **two-point rounding model**.  Only expectations
  and variances are proved; there is no concentration bound and no claim about
  a physical random source being unbiased or independent.
- The block dot bound is **not shown tight**.  Tightness witnesses are
  provided for the systolic chain and for the saturating accumulator.
- The truncated multiplier is an **unsigned, operand-truncating** datapath
  (it drops the low K bits of both operands), not a Booth or Wallace tree.
  Its circuit packaging belongs to the companion refinement paper.
- The Gate G4 audit is a **smoke test**: twenty-one semantic mutants across
  seven tasks, all killed.  It is not a statistical mutation score.  The
  faithfulness audit is specified by the project protocol but not automated,
  and the axiom check lives in a separate purity gate rather than in the audit
  log.

## Files

| File | Purpose |
| --- | --- |
| `main.tex` | IEEEtran conference paper source (ASCII, pdfLaTeX) |
| `references.bib` | 17 verified entries (16 topical + `silicamine2026artifact`) |
| `Makefile` | `make`, `make quick`, `make clean`, `make distclean`, `make view` |
| `README.md` | This file |

## Related paper

The `SeqCircuit` / `ApproxRefines` calculus, the parametric adder proofs, and
the circuit-level packaging of the truncated multiplier are developed in the
companion paper `papers/approx-refinement/`.

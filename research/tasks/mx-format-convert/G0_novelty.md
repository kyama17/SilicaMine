# G0 novelty check: C07 — block-scaled format conversion

- **Task id (proposed)**: `mx-format-convert`
- **Date**: 2026-11-28
- **Geologist**: SilicaMine session
- **Source candidate**: `docs/survey_next_themes.md` C07
- **Original candidate claim**: "MXFP8 ↔ BF16/FP16 conversion error: element
  rounding + shared-exponent re-selection is a double rounding; bound the
  conversion error and compose it with the block-dot error."

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION** (library/engineering contribution), with one `verified-novel-candidate` sub-claim |
| Duplicate? | **No** — the local `ALREADY_MINED` hit is a false positive (see §3) |
| Proceed to G1? | **Yes, but only with the re-scoped claim in §5** |
| Original framing ("double rounding is the new result") | **Rejected**: the core double-rounding theorem is already mechanized in Lean 4 |

## 2. Query log

Local registry:

```
python3 scripts/mine_map.py check "MXFP8 BF16 format conversion error" --external
Verdict: ALREADY_MINED (exit 10)
  - [VERIFIED] approx_mxfp8 (MXFP8 Block-Scale Error Theory (E8M0 + E4M3))
  - related: approx_mxfp8_systolic
```

Live APIs (2026-11-28):

| API | Queries | Result |
| --- | --- | --- |
| arXiv API | `"BF16" AND "format conversion"`, `"bfloat16" AND "double rounding"`, `"microscaling" AND "conversion"`, `"FP8" AND "BF16" AND "error"`, `"bfloat16" AND "Lean"`, `"double rounding" AND (Lean OR Coq OR Isabelle)`, `"BF16" AND "verification"` | Worked; key hits below |
| OpenAlex | `BF16 format conversion error`, `bfloat16 double rounding`, `microscaling format conversion verification`, `FP8 BF16 conversion error`, `formal verification floating point format conversion`, `bfloat16 Lean formalization` | Partially rate-limited (HTTP 429 on 3 of 6); successful hits below |
| GitHub REST | repository search `lean floating point format`, `bf16 lean`, `mxfp8 lean`, `fp8 lean`, `microscaling formal` | Worked; only FloatLib is relevant |
| Semantic Scholar | not queried (previous session hit 429) | — |
| Web search | unavailable in this session | — |

The G0 is **not** a claim of exhaustive prior art.  Items marked
`prior-art-unchecked` below need a second pass before any novelty sentence is
written.

### 2a. Web-search addendum (same day, after the API pass)

The harness `websearch` tool was unavailable during the first pass (it
returned `type: unknown, message: Web search cancelled`), but a later retry
succeeded.  It surfaced two items that sharpen the scope:

- **`mx-conformance` (MXC)**, <https://github.com/chinmaymahananda/mx-conformance>:
  a bit-exact conformance suite for OCP MX arithmetic in RTL.  Its README
  documents **Gap C: block scale selection is not specified by OCP MX**.  On a
  16-element block whose values are all representable in E2M1, it reports
  `MAX_ALIGNED` relative error 0.0000 and `MAX_POW2` relative error 0.1892;
  both are conformant.  The README says no existing conformance suite tests
  this choice, and that its scale-selection policies are a reconstruction of
  plausible vendor behaviour, not vendor-documented fact.
- **An Empirical Study of Microscaling Formats for Low-Precision LLM Training**,
  ARITH 2025, DOI `10.1109/ARITH64983.2025.00011`: empirical MX training
  study; reports the emulation workflow and accuracy/stability trade-offs, not
  a formal error theorem.

The MXC finding changes the emphasis: the **spec ambiguity** and its empirical
cost are already documented, so the contribution cannot be "discovering" the
scale-selection problem.  What remains absent is a *machine-checked* error
theory that (a) proves a bound for each policy, (b) proves a separation between
policies, and (c) composes the result with the block-dot bound.

## 3. Why the local verdict is not a duplicate

`approx_mxfp8` is the block **dot-product** error theory: exact scale
factoring, per-element rounding, block-coupled dot error, outlier coupling.
It takes the FP8 element values and the E8M0 scale as given.  C07 is about the
**conversion pipeline that produces those values**: selecting the shared
exponent, quantizing elements, and changing format.  Different module,
different theorem, different failure mode.  The local checker matches on the
shared token "MXFP8"; the verdict is therefore `SIMILAR_EXISTS` in substance,
not `DUPLICATE`.

## 4. Prior art that changes the scope

| Work | Identification | What it establishes | Why it does not close the gap |
| --- | --- | --- | --- |
| Formally Verified Synthesizable Floating-Point Data Types in ARCH HDL (P39) | arXiv 2607.23715 (verified via arXiv API) | FP32/BF16 arithmetic and conversions verified end-to-end: bit-vector IR -> SystemVerilog + SMT + Lean 4 proof model; Yosys-to-SMT miter for 24 operators | Covers BF16 **elements**, not a block of values with a shared E8M0 exponent, max-abs scale selection, or composition with the block-dot bound |
| When Double Rounding is Correct | arXiv 2610.09005 (verified abstract) | A precise, efficiently checkable criterion for when double rounding is correct, via format containment, **mechanized in Lean 4**; format-inference algorithm; MPFX library | This pre-empts the mathematical core of "double rounding".  It does not model the MX scale-selection pipeline, hardware conversion order, or compose with block-dot error |
| FloatLib (P35) | GitHub `lean-dojo/FloatLib`; arXiv 2609.19352 | Verified arbitrary-precision floating-point arithmetic and rounding in Lean 4 | Provides primitives; no MX block format, no shared exponent, no conversion-error theorem |
| FLoPS (P36) | arXiv 2602.15965 | Lean 4 semantics and properties of P3109 low-precision formats | Element-format semantics; no block scale selection or MX conversion pipeline |
| Hardware for converting floating-point to the MX format | arXiv 2411.03149 (verified abstract) | FPGA converters for FP32 -> MX (E5M2/E4M3/E3M2/E2M3/E2M1/INT8): max-abs over 32 inputs, shared scale, 32 outputs | Hardware/experimental; no formal error bound, no proof of the scale-selection interaction |
| Golden Ruler | arXiv 2606.09686 | 109-format catalog and bit-exact conformance vectors incl. BF16, FP8 E4M3/E5M2, E8M0 | Testing/reference data, not a proof |
| VisionMX | arXiv 2601.09555 / 2506.08027 | Empirical analysis of MX post-training quantization error sources | Empirical; no machine-checked bounds |
| mx-conformance (MXC) | GitHub `chinmaymahananda/mx-conformance` (README fetched) | Bit-exact MX conformance suite; documents **unspecified block-scale selection** and measures MAX_ALIGNED vs MAX_POW2 divergence (0.0000 vs 0.1892 relative error on a 16-element E2M1 block) | Testing/golden model, not a proof; policies are a reconstruction; no error theorem or composition |
| Empirical Study of MX Formats (ARITH 2025) | DOI 10.1109/ARITH64983.2025.00011 | Empirical MX training study and emulation workflow | No formal bounds |

**Consequence.** Any sentence of the form "double rounding for format
conversion is new" is false and must not appear.  The Lean 4 double-rounding
paper is the baseline to cite and build on.

## 5. Technical correction and re-scoped claim

The original C07 text treats "MXFP8 <-> BF16/FP16" symmetrically.  It is not
symmetric:

- **MXFP8 -> BF16/FP16 (widening).**  An E4M3 element has a 4-bit significand;
  BF16 has 8 and FP16 has 11.  Within the target's normal exponent range the
  conversion is **exact** — there is no element rounding to double.  The real
  issues are **range**: E8M0 scales can push the value above the BF16/FP16
  maximum (overflow to infinity) or into the subnormal range (loss of the low
  significand bits).
- **BF16/FP16 -> MXFP8 (narrowing).**  This is the direction with rounding:
  choose the shared scale (max-abs over the block), divide, round to E4M3,
  and multiply back.  This is the pipeline of the FPGA converter above, and it
  is where scale selection and element rounding interact.

**Re-scoped claim (for G1).**

> For a block of `k` BF16 (or FP16) values, the verified MXFP8 conversion
> pipeline — a declared scale-selection policy, the E8M0 shared scale, and
> round-to-nearest E4M3 elements — satisfies a block-uniform error bound in
> terms of the block scale and the element binade.  For two concrete policies
> (`MAX_ALIGNED` and `MAX_POW2`, the two behaviours documented by MXC), the
> development proves their bounds and a **separation**: a block on which the
> `MAX_POW2` policy has strictly larger error.  The conversion bound composes
> with the existing block-dot error.  In the widening direction,
> MXFP8 -> BF16/FP16 is exact within the target's normal range, with an
> explicit overflow/subnormal characterization and witnesses outside it.

The exact pipeline to formalize is the one used by training recipes: with
`S = cast_e8m0(amax / 448)` (round the exponent up, clamp to the E8M0 range)
and `Q_i = cast_e4m3(V_i / S)` (round-to-nearest-even, saturating), for a
block size `k` (32 in OCP MX, but the proofs should be parametric in `k`).

This is a **reformalization** of a known hardware pipeline with a new
machine-checked error/separation/composition theorem; it is not a new
double-rounding theory, and the spec ambiguity itself is already documented.

## 6. Residual gap (what is actually missing)

1. A machine-checked error theory for **block-scale selection policies**,
   including the interaction between the selected scale and the per-element
   E4M3 rounding.  MXC documents the empirical divergence, but no formal
   bound or separation theorem was found.
2. A **composition** theorem: conversion error + `mx_block_dot_error_bound`
   (and, if cheap, the systolic stage), so a kernel-level budget can be
   derived from a conversion budget.
3. A **range-aware exactness** theorem for the widening direction with E8M0
   scales, which the existing MXFP8 module does not state (it treats the
   scale as an arbitrary positive real).

## 7. G0 decision

- **Do not** pursue the original "double rounding is the contribution" framing.
- **Proceed to G1** with the re-scoped claim in §5, under the working title
  *"Verified range-aware conversion for block-scaled FP8"*.
- Target venue: DAC/ICCAD short paper, or a new section in paper 1
  (`papers/mxfp8-accelerator/`).  A standalone paper is justified only if the
  conversion theorem composes end-to-end with the systolic bound and has a
  tightness witness.

### Proposed G1 contract skeleton

- Module: `SilicaMine/Approx/MXConvert.lean`
- Frozen definitions: `mxSelectExp` (max-abs E8M0 selection),
  `mxQuantizeElem` (round-to-nearest E4M3), `mxConvertBlock`,
  `bf16Round`/`fp16Round` total surrogates.
- Contract theorem (narrowing):
  `mx_convert_error_bound : |mxConvertBlock x i - x i| ≤
   scale * (2^-4) * |x i| + ...` for all `i < k`, with the block-scale
  selection hypothesis.
- Contract theorem (widening):
  `mx_to_bf16_exact` (normal range) and `mx_to_bf16_overflow_witness`.
- Composition: `mx_convert_dot_error_bound` combining the conversion bound
  with `mx_block_dot_error_bound`.
- Acceptance: vacuity witness at `k = 4`, 3 semantic mutants (drop the scale,
  select the wrong exponent, skip element rounding), axiom whitelist
  `{propext, Classical.choice, Quot.sound}`.
- Budget: 10 rounds / 60 minutes.

### Kill criteria

- If the conversion bound needs a hypothesis that makes it vacuous for
  realistic blocks (e.g. only the all-equal block), stop and re-scope.
- If the widening exactness theorem is already in FloatLib/FLoPS/P39 with the
  same statement, cite it and drop that half.
- If the composition theorem is only a restatement of the existing block-dot
  bound with a larger constant and no tightness witness, it is not paper-worthy.

## 8. Novelty labels

| Claim | Label |
| --- | --- |
| Double rounding across formats | `reformalization` (pre-empted by arXiv 2610.09005, Lean 4) |
| BF16 element conversion correctness | `reformalization` (P39, arXiv 2607.23715) |
| MX scale-selection error bound per policy | `verified-novel-candidate` (empirical divergence is documented by MXC; no formal bound found; needs a second API pass at G1) |
| Separation theorem between MAX_ALIGNED and MAX_POW2 | `verified-novel-candidate` (first machine-checked separation, if confirmed) |
| Conversion + block-dot composition | `verified-novel-candidate` |
| MX -> BF16/FP16 range-aware exactness | `verified-novel-candidate` |

## 9. G3 outcome (2026-11-28)

The scoped claim was implemented as `SilicaMine/Approx/MXScale.lean` (the G1
working name `MXConvert` was dropped: the normal-binade relative error is
scale-independent, so the new content is the scale-policy analysis, not a total
quantizer).  The module has 7 definitions and 6 theorems:

- `ceilScale_spec`, `ceilScale_no_saturation`, `ceilScale_step_lt_two`,
  `subnormalQuantize_error`, `scale_policy_separation`,
  `ceilScale_dot_budget_lt_two`.

Gate G4: vacuity witness compiles, 3/3 semantic mutants rejected (factor-one
step, dropped lower rail, reversed separation).  The task contract is at
`research/tasks/mx-scale-policy/`.

Artifact totals after integration: 304 theorems, 539 declarations, 24 modules,
25 targets.  Paper 1 carries a short paragraph on the scale-policy result; the
full treatment is a candidate DAC/ICCAD short paper.

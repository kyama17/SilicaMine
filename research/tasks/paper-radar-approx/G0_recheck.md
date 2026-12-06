# G0 recheck -- paper radar 2026-12-06 (Miner1: approximation / rounding / certificates)

Scope: issue #61, branch `task/paper-radar-approx`. Reference only; no Lean
module, theorem, statement, count, registry, ledger, or release artifact was
changed. All three citations below were verified live on 2026-12-06 against the
arXiv abs page and OpenAlex (`/works/https://doi.org/10.48550/arXiv.<ID>`);
nothing is quoted from memory.

## 1. API verification

| # | Exact title (arXiv) | Authors (in order) | Submitted | URL / DOI | OpenAlex |
|---|---|---|---|---|---|
| 1 | TensorLean: Formal Verification of Production GPU Kernels | Wei Qiang, Ganxiang Yang, Yi Rong, Ronghui Gu | 2026-12-03 (v1) | https://arxiv.org/abs/2612.05654 ; 10.48550/arXiv.2612.05654 | `W7242647184` (preprint, cs.PL) |
| 2 | Composing SAT and Algebraic Certificates in Lean for End-to-End Circuit Verification | Daniela Kaufmann, Pedro Saccomani | 2026-11-27 (v1) | https://arxiv.org/abs/2611.37210 ; 10.48550/arXiv.2611.37210 | `W7241603872` (preprint, cs.LO) |
| 3 | Is Finer Better? The Limits of Microscaling Formats in Large Language Models | Andrea Fasoli, Monodeep Kar, Chi-Chun Liu, Swagath Venkataramani, Viji Srinivasan, Leland Chang, Naigang Wang | 2026-01-26 (v1); accepted ICLR 2026 | https://arxiv.org/abs/2601.19026 ; proceedings.iclr.cc 2026 record | `W7125964213` (conference paper, ICLR 2026) |

Verified content relevant to G0:

1. TensorLean mechanizes PTX semantics in Lean 4, builds a symbolic
   happens-before graph, proves data-race freedom and termination, then
   extends correctness to the actual floating-point PTX by **inductive
   round-off bound inference**. 2,078 kernel instances over all 143 kernels in
   FlashAttention-2/-3/-4, DeepGEMM, Liger Kernel; 1,180 proved correct, 66 new
   bugs. No shared E8M0 exponent or scale-selection policy.
2. Kaufmann and Saccomani compose a PAC (algebraic) certificate with LRAT
   (SAT) refutations into **a single Lean 4 theorem** linking the AIGER input
   circuit to the axioms/facts; all 192 64-bit AOKI multipliers, each checked
   in under seven minutes. Certificate composition is prior art.
3. Fasoli et al. report that decreasing the MX block size below a threshold
   can degrade quantized-model accuracy, driven by the interplay of narrow
   tensor distributions and the limited dynamic range of the scales; they give
   a theoretical framework matching experiments and propose FP8 unsigned E5M3
   (UE5M3) scales for FP4 MX. No formalization, no E8M0 ceil/nearest policy
   comparison, no step-vs-error separation theorem.

All three were fully verifiable; none is reported as unverified.

## 2. Edits made (related work + BibTeX, ASCII-only)

- `papers/mxfp8-accelerator/main.tex` + `references.bib`: TensorLean added to
  the floating-point error-analysis related work (inductive round-off bound
  inference is prior art); Fasoli et al. added to the Formats paragraph.
- `papers/approx-refinement/main.tex` + `references.bib`: TensorLean added to
  the introduction's prior-art list; Kaufmann-Saccomani added to the
  fixed-width bridge scope, where `bv_decide`'s native LRAT trust axiom is
  discussed. The differentiation remains the `forall W` structural induction,
  not certificate composition.
- `papers/mx-scale-gap/main.tex` + `references.bib`: Fasoli et al. added to
  Related Work and to mitigation (iii) (finer sub-blocks are not automatically
  better).
- `docs/survey_llm_fv_and_approx.md`: three entries P63/P64/P65, counts
  71 -> 74, plus section 9.1 risk assessment.

## 3. Critical: does Paper 5 still have a defensible novelty claim?

Current claim (verbatim): "The E8M0 step bound is not an error bound / MX scale
selection policy + block-dot composition."

**Risk (quoted from the recheck):** "the phenomenon that a scale decision can
cost accuracy is not ours to claim." `2601.19026` already publishes, in an
ICLR 2026 paper, the *known and valuable* fact that the interaction of narrow
tensor distributions with the limited dynamic range of MX scales produces
unexpected accuracy loss. Under the lab criterion (novelty = publicly known
and valuable; value comes from the certainty of novelty, not its size), any
Paper 5 framing that presents that phenomenon as newly discovered is
`DUPLICATE`-adjacent and should not be submitted as a mathematical claim.

**Does it collapse?** No -- but it must be **narrowed and reclassified**. What
survives the prior art is not the phenomenon but the certified statement:

- a machine-checked separation theorem: an admissible E8M0 ceil-scale can keep
  the quantization step strictly below twice the aligned step while the
  realized subnormal error exceeds `n` times the aligned error for every `n`;
- the exact ceil-policy safety boundary (no saturation) and the factor-two
  propagation into the scale-dependent part of the block-dot budget;
- a tight subnormal rounding-direction witness, vacuity witnesses and semantic
  mutants (3/3 killed per task);
- the design guidance to report subnormal error and zeroing incidence.

`2601.19026` differs on all four axes that carry this contribution: it varies
block size rather than comparing E8M0 scale policies at fixed block size, has
no step-vs-error separation theorem, no subnormal witness, and no Lean
mechanization or audit.

**Narrowed boundary:** "First machine-checked step-vs-error separation and
scale-policy safety analysis for the E8M0 ceil policy at fixed block size,"
with `2601.19026` cited as prior art for the empirical/theoretical phenomenon
and for the warning against finer scales. Reclassify Paper 5 as
`REFORMALIZATION` (formalization / engineering contribution), not new
mathematics. Controller should record that classification in
`docs/novelty_ledger.md` after both PRs merge; this report intentionally does
not touch that ledger. No Lean theorem, statement, numeric result, or artifact
was weakened to fit the prior art.

## 4. Validation

- `python3 papers/check_papers.py` -> exit 0 (all papers PASS; registry PASS).
- `python3 scripts/check_counts.py --strict` -> exit 0
  (`check_counts: PASS (corpus 836/1422/81)`).
- No theorem/declaration count, `\lean{}` identifier, label, or theorem
  statement changed; LaTeX source remains ASCII-only.

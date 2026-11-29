# G0 novelty check: `softmax-l1` — the sharp ℓ∞→ℓ1 sensitivity of softmax

- **Task id**: `softmax-l1`
- **Date**: 2026-11-29
- **Source**: issue [#2](https://github.com/kyama17/SilicaMine/issues/2)
  "[theme] softmax の logit 摂動に対する ℓ1 誤差"
- **Stage-1 survey**: [issue comment](https://github.com/kyama17/SilicaMine/issues/2#issuecomment-7248603932)
- **Original candidate claim** (issue): "for `p = softmax x`, `q = softmax (x + δ)`,
  `∑ i, |q i - p i| ≤ 2 ‖δ‖∞`".
- **Re-scoped claim** (this task): the same inequality with the **sharp** constant
  `1` instead of `2`, plus its composition with the MXFP8 logit error already
  proved in `SilicaMine.Approx.MXFP8Systolic`.

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION** — sharp-constant refinement + cross-layer composition |
| Duplicate? | **No** — local registry `CLEAR_TO_MINE`; the closest machine-checked statement is `≤ 2·K·|t|`, i.e. constant **2**, not 1 |
| Mathematical novelty | **None claimed**: the inequality is the standard smoothness/dual-norm pair for `logSumExp` (equivalently Hoeffding + Pinsker). It is folklore in convex optimization |
| Artifact novelty | constant **1** (sharp) machine-checked, `softmax`/`logSumExp` API for Mathlib, and the MXFP8 end-to-end instance |
| Proceed to G1? | **Yes**, with the non-claims in §7 |
| Kill criterion from the issue | **Not triggered** (see §8) |

The issue's premise — "the ℓ1 error is `2δ`, and formal verification of softmax
sensitivity is missing" — is **half wrong**: the `2δ` bound is *loose by a factor
2* (the sharp constant is 1), and a machine-checked proof with constant 2 exists
in a third-party Lean library (`rlib`, Nov 2026).  What remains is exactly the
sharpening 2 → 1 (a factor-2 improvement on a machine-checked inequality) and
the composition with SilicaMine's MXFP8 error theory.  Both are small, but the
sharp constant is the whole mathematical content of a Lipschitz statement, so
this is a legitimate `REFORMALIZATION`, not a duplicate.

## 2. The claim, checked

### 2.1 Norm pair, and which statement is correct

Frozen statement (closed ℓ∞ ball in, ℓ1 out, **one-sided**, no factor 2):

> For every finite nonempty class set `ι`, every logit vector `x : ι → ℝ` and
> every perturbation `δ : ι → ℝ`,
> `∑ i, |softmax (x + δ) i - softmax x i| ≤ ‖δ‖∞`.

This is the **only** correct sharp form.  The variants are all different
statements, and the issue mixed them up:

| Perturbation class | Norm in → norm out | Sharp constant | Attained? |
| --- | --- | --- | --- |
| full ℓ∞ ball of radius `d` (this task) | ℓ∞ → ℓ1 | **1** | no (sup, `d > 0`) |
| full ℓ∞ ball, positive part | ℓ∞ → `∑ max (q_i - p_i) 0` | **1/2** | no (sup) |
| uniform shift `δ = c·1` | ℓ∞ → ℓ1 | **0** | yes (exactly 0) |
| single coordinate `δ = d·e_j`, `x` uniform | ℓ∞ → ℓ1 | **2(n-1)/n²** | no; `1/2` at `n = 2` |
| matched norms (Nair 2025) | ℓp → ℓp, any `p ≥ 1` | **1/2** | no (sup) |

So the answer to "`≤ ‖δ‖∞` or a two-sided/ℓ1 variant?" is: **`≤ ‖δ‖∞`**, and the
"two-sided" version is the *same* statement because the left-hand side is
symmetric in `x` and `δ` (no sign assumption on `δ` is used anywhere).  The
factor 2 in the issue's `2δ` is not a safety margin that some other norm needs;
it is a genuine loss of the argument that was used (`2(e^{2r}-1)`).

### 2.2 Is it true for all `δ`, not only infinitesimal ones? — yes

Two independent analytic proofs (both written into `blueprint.md`):

1. **subset/sigmoid route.**  The total-variation identity
   `‖p - q‖₁ = 2 max_A (p(A) - q(A))` plus, for a fixed `A`,
   `p(A) = σ(lse_A - lse_{Aᶜ})`,
   `|lse_A(y) - lse_A(x)| ≤ d` (log-sum-exp is 1-Lipschitz in ℓ∞), and
   `|σ a - σ b| ≤ |a - b|/4` (since `σ' = σ(1-σ) ≤ 1/4`).  Then
   `|p(A) - q(A)| ≤ (d + d)/4 = d/2`, so `‖p - q‖₁ ≤ d`.
2. **mean-value route.**  Along `t ↦ softmax (x + tδ)`, the derivative of any
   fixed linear functional `∑ σ_i p_i(t)` is a covariance
   `Cov_t(σ, δ)`, and `|Cov| ≤ ∑ p_i |δ_i - E_p δ| ≤ ‖δ‖∞`
   (mean absolute deviation ≤ half the range).  Integrating over `t ∈ [0,1]`
   with `σ = sign(p - q)` gives `‖p - q‖₁ ≤ d`.

Nothing is linearised: both proofs are global in `δ`, and `d` may be large
(the bound is vacuous only in the trivial sense that `d ≥ 2` is above the
diameter of the simplex; it is still true).

Numerical probe (sanity check only; the proofs above are the real evidence):

```
n ∈ {2,3,4,8,64,512}, 4000 random trials each,
d ∈ 10^[-4,1] log-uniform, x ~ N(0, σ) with σ ∈ [0.1,5],
δ uniform in [-d,d] (half the trials with 1-2 active coordinates):
max ratio  L1 / ‖δ‖∞ = 0.9586   (no violation of ≤ 1)
```

### 2.3 Sharpness: confirmed, with the correction that it is a supremum

For `n = 2`, `x = (-r/2, r/2)`, `δ = (r, -r)` (`‖δ‖∞ = r`):

```
p = (σ(-r), σ(r)),  q = (σ(r), σ(-r)),
‖p - q‖₁ = 2 (σ(r) - σ(-r)) = 2 tanh(r/2) = r - r³/12 + O(r⁵)
2 tanh(r/2) / r → 1   as r → 0⁺
```

Numerically `r = 10⁻³` gives ratio `0.9999999167`.  Since `2 tanh(r/2) < r` for
`r > 0`, the value 1 is **not attained**; the constant is a supremum.  The
family embeds in every `n ≥ 2` (send the other logits to `-∞`, or use
`x = (-r/2, r/2, -M, …, -M)` and let `M → ∞`), so `sup = 1` for all `n ≥ 2`.
The Stage-1 comment's formula `2 tanh(r/2)/r → 1` is **correct**; only its
reading as "attained at r → 0" needs the word *supremum*.

### 2.4 Where the earlier bounds lose their factors

| Bound | Source | Loss |
| --- | --- | --- |
| `2 (e^{2r} - 1)` | `fxeqxmulfx/transformer`, `causalAttnWeights_l1_le` | one `e^r` from each numerator, one from the partition function; exact, but `≈ 2r` for small `r` |
| `8 r` | same repo, `…_linear` | trades `e^{2r}-1` against the trivial diameter 2; 8× |
| `2 K \|t\|` | `rlib`, `sum_abs_softmaxPolicy_sub_le` | bounds `\|δ_i - Eδ\| ≤ 2K` instead of using `∑ p_i\|δ_i - Eδ\| ≤ K`; exactly 2× |

The last one is the important one: it is the *same* statement, machine-checked,
with the *same* proof template (MVT + covariance along a line), and it misses
the sharp constant by exactly the factor that SilicaMine will recover.  See §4.

## 3. Query log

Local registry and lemma index (2026-11-29):

```
python3 scripts/mine_map.py check "softmax Lipschitz l1 logit perturbation attention sensitivity" --external
  Verdict: CLEAR_TO_MINE (exit 0)
python3 scripts/lemma_index.py search "softmax logsumexp lipschitz"
  only satClamp_lipschitz / approxRefines_seq_lipschitz — no softmax entry
```

Live sources (2026-11-29):

| Source | Query | Result |
| --- | --- | --- |
| arXiv API | `all:softmax AND all:Lipschitz` | 41 hits; first hit Nair 2025 (`2510.23012`), matched-norm `1/2` only |
| arXiv API | `all:"log-sum-exp" AND all:Lipschitz` | 5 hits; Nair + Gao–Pavel `1704.00805`; nothing on mixed norms |
| arXiv API | `all:softmax AND all:"total variation"` | 11 hits; `2512.07647` (top-k sparse attention via TV) — no Lipschitz constant |
| arXiv API | `all:attention AND all:Lipschitz AND all:sensitivity` | 16 hits; `2602.18849` "Exact Attention Sensitivity…" — non-formal, no ℓ∞→ℓ1 constant |
| arXiv API | `all:softmax AND all:perturbation AND all:bound` | 20 hits; `2303.01713` convex bounds for verification — bounds, not a Lipschitz constant |
| OpenAlex | `softmax Lipschitz l1 logit perturbation` | 190 hits, top hits are robustness/smoothing surveys; no mixed-norm constant |
| OpenAlex | `log-sum-exp smoothness softmax dual norm` | top hit Gao–Pavel; `10.1007/s11590-026-02279-9` (see below) |
| Crossref | `softmax Lipschitz constant log-sum-exp` | `10.1093/imanum/draa038` (rounding), `10.1007/s11590-026-02279-9` (**LSE smoothness modulus**) |
| GitHub code search | `causalAttnWeights_l1_le` | 3 files: `fxeqxmulfx/transformer` `src/Transformer/GPTMini/SoftmaxStability.lean`, `REVIEW.md`, `AttentionLipschitz.lean` |
| GitHub code search | `softmax lipschitz language:Lean` | 78 files / 14 repos; inspected the 6 non-transformer hits (see §4) |
| GitHub code search | `pinsker language:Lean` | 176 files; Pinsker **is** formalised out-of-tree (e.g. `AxiomMath/CycleCutoff` `FiniteProbability/Pinsker.lean`, `Jiyuan-Tan/CausalSmith`), **not** in Mathlib |
| GitHub repo | `Mantissagithub/rlib` `Rlib/MDP/SoftmaxSmoothness.lean` | **the key hit**: `sum_abs_softmaxPolicy_sub_le : ∑ a, \|p_t a - p_0 a\| ≤ 2 * K * \|t\|`, constant **2** |
| GitHub repo | `phillipnicol/stackedSVD` `Vendor/COLT83/…/LogSumExp.lean` | vendored Mathlib-style LSE/softmax file (298 lines): `lipschitzWith_logSumExp`, `norm_fderiv_logSumExp_le`; no ℓ∞→ℓ1 softmax statement |
| GitHub repo | `lean-dojo/TorchLean` `Verify/RuntimeApprox/Roundoff/Softmax.lean` | IEEE roundoff error of stable softmax/log-softmax — implementation error, not logit sensitivity |
| GitHub repo | `mlc-ai/tx-verify` `Lemmas/Real/Softmax.lean` | online/base-2 softmax algebra (`softmax_acc`, `softmax_sum`, `final_ratio`) — no Lipschitz statement |
| GitHub repo | `fxeqxmulfx/transformer` `SoftmaxStability.lean` + `SequenceModel/Attention/Stability/Softmax.lean` | `causalAttnWeights_le_mul` (factor `e^{2r}`), `causalAttnWeights_l1_le` (`2(e^{2r}-1)`), `weight_l1_error` (`8r`), `headOutput_phase_error` |

Not usable: arXiv API rate-limited (`Rate exceeded`) for a re-check of
`2503.10251` after the queries above; that entry is therefore reported only as
"Stage 1 verified", not re-verified here.  `fxeqxmulfx/diff-gpt` exists in code
search but the guessed raw path 404'd; not inspected.

## 4. Prior art and the gap

| Work | What it establishes | Why it does not close the gap |
| --- | --- | --- |
| **`Mantissagithub/rlib`**, `Rlib/MDP/SoftmaxSmoothness.lean`, thm `sum_abs_softmaxPolicy_sub_le` (Lean 4 + Mathlib, Nov 2026) | **The same mixed-norm statement**, `∑_a \|softmax(θ+t·u)_a - softmax(θ)_a\| ≤ 2·K·\|t\|` with `\|u\| ≤ K` — the closest artifact by far | Constant **2**, not the sharp 1; it bounds `\|u_a - E u\| ≤ 2K` and loses exactly the factor `4 P₊P₋ ≤ 1` (or, equivalently, `MAD ≤ K`). One-function, policy-flavoured; no MXFP8 |
| `fxeqxmulfx/transformer`, `GPTMini/SoftmaxStability.lean` (Lean 4, Nov 2026) | `causalAttnWeights_l1_le : ≤ 2(e^{2r}-1)`, `…_linear : ≤ 8r` ("conservative"), causal-masked rows | Multiplicative bound, 8× at linear order; no sharp mixed-norm constant; no MXFP8 |
| Nair, *Softmax is 1/2-Lipschitz* (arXiv `2510.23012`, 2025) | Lipschitz constant **1/2**, uniform over **matched** ℓp→ℓp norms, tight | Mixed ℓ∞→ℓ1 is explicitly out of scope (the operator norm differs: 1, not 1/2) |
| Luo, Wang, Werenski, Yang, *On the modulus of Lipschitz smoothness of log-sum-exp* (Optimization Letters 2026, `10.1007/s11590-026-02279-9`) | Sharp LSE smoothness modulus `1/2` instead of 1 for `n ≥ 2`, in Euclidean norm | Smoothness in ℓ2; says nothing about the ℓ∞→ℓ1 gradient-map bound |
| Gao & Pavel (arXiv `1704.00805`, 2017) | softmax = ∇LSE, monotone; Lipschitz/co-coercivity as a function of inverse temperature | Not formal, no mixed norm, no sharp constant |
| Blanchard, Higham & Higham (IMA J. Numer. Anal. 2021, `10.1093/imanum/draa038`) | Rounding-error analysis of LSE/softmax | Implementation error, not logit perturbation |
| `phillipnicol/stackedSVD` vendored `LogSumExp.lean` | Mathlib-style `softmax`, `logSumExp`, `lipschitzWith_logSumExp`, `fderiv` bounds | Only the ℓ∞ Lipschitz property of LSE; no ℓ1 sensitivity of softmax |
| TorchLean `Roundoff/Softmax.lean`; tx-verify `Lemmas/Real/Softmax.lean` | Stable/online softmax: rounding bounds, algebraic identities | Different quantity (IEEE rounding, base-2 online normalisation) |
| Pinsker in Lean (`AxiomMath/CycleCutoff`, `Jiyuan-Tan/CausalSmith`, …) | Finite Pinsker `KL ≥ ‖·‖₁²/2` formalised out-of-tree | Not in Mathlib, and not connected to softmax; relevant only as an alternative proof route |

**Gap remaining after this survey.**  In order of value:

1. **constant 1, machine-checked, for the mixed norm** — the sharpening of
   `rlib`'s constant 2 by the exact factor that makes the statement tight;
2. **the composition** with a *certified logit error*, here SilicaMine's
   `mxfp8_pe_beat_error_uniform` (`peStepErr …`), which yields an end-to-end
   attention-weight error with no extra factor — neither `rlib` nor
   `fxeqxmulfx/transformer` has any quantisation interface;
3. **a reusable `softmax` / `logSumExp` API** (`softmax`, `lseOn`, ℓ1 sensitivity)
   which Mathlib still lacks (a vendored imitation exists in `stackedSVD`).

Item 1 is what the contract freezes; item 2 is a companion corollary; item 3 is
the artifact.  The mathematics of item 1 is folklore — the ledger's lesson #2
("sharp constant" is a legitimate novelty type, but it must be verified
numerically first) applies: here the constant is *provably* 1, and the only
thing that was missing was a formal proof.

## 5. Feasibility against Mathlib (measured, not guessed)

Checked in this repo's toolchain (`leanprover/lean4:v4.36.0`, Mathlib from
`lake-manifest.json`):

| Needed | Status |
| --- | --- |
| `softmax`, `logSumExp` | **absent** from Mathlib (grep 0 hits); must be built (≈ 40 lines for the API) |
| `Real.exp`, `Real.exp_pos`, `Real.exp_add`, `Real.exp_le_exp`, `Real.exp_log`, `Real.exp_neg` | present |
| `Real.log_le_log`, `Real.log_nonneg`, `Real.log_pos` | present |
| `Real.sigmoid`, `Real.hasDerivAt_sigmoid`, `Real.deriv_sigmoid`, `sigmoid_pos/lt_one/neg` | present (`Mathlib/Analysis/SpecialFunctions/Sigmoid.lean`) |
| `Convex.norm_image_sub_le_of_norm_deriv_le`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le` | present (`Mathlib/Analysis/Calculus/MeanValue.lean`) |
| `Finset.sum_le_sum`, `Finset.sum_pos`, `Finset.abs_sum_le_sum_abs`, `Finset.sum_filter`, `Finset.sup'_le`, `Finset.le_sup'` | present |
| `Real.tanh` | present, but **no derivative lemma** (`hasDerivAt_tanh` / `deriv_tanh` absent) — so the sharpness limit is routed through `Real.sigmoid`, whose derivative *is* present |
| `Tendsto` | present only as `Filter.Tendsto`; needs `open Filter` (the unqualified name does not resolve) |
| Pinsker (`KL ≥ ‖·‖₁²/2`) | **absent** from Mathlib (formalised out-of-tree); avoided by the chosen route |
| Hoeffding's lemma / LSE smoothness | absent as such; the LSE ℓ∞ Lipschitz half (which is all the chosen route needs) is elementary |

**Two routes, both checked for API availability.**  Route C (subset/sigmoid) is
primary: it needs no Pinsker, no variance bound and no derivative of `softmax`.
Route A (MVT on `softmax` + mean-absolute-deviation) is the cross-check and is
*exactly* the `rlib` template, so its formalisability is already demonstrated
by a third party — the only new lemma is `MAD ≤ ‖δ‖∞`.

Typechecked skeletons (statements only, `sorry`-proved) for `softmax`,
`linfNorm`, `lseOn`, the contract theorem, the ball form, the composition form,
the sharpness limit and the "no smaller constant" corollary all elaborate in
this toolchain.  The vacuity computation
`∑_{Fin 2} |softmax (log 2, -log 2) - softmax (0,0)| = 3/5` is provable by
`simp` + `norm_num` (checked), which also fixes the G4 witness.

## 6. Frozen claim

Contract theorem `softmax_l1_lipschitz` in
`SilicaMine.Approx.SoftmaxSensitivity`:

> For every finite nonempty `ι`, every `x δ : ι → ℝ`,
> `∑ i, |softmax (x + δ) i - softmax x i| ≤ linfNorm δ`,
> where `softmax x i = exp (x i) / ∑ j, exp (x j)` and
> `linfNorm δ = univ.sup' univ_nonempty (fun i => |δ i|)`.

Companions (blueprint, same module): the closed-ball form
`≤ d` under `∀ i, |δ i| ≤ d`; the MXFP8 instance
`attention_weights_l1_le_mxfp8` with `d = peStepErr k Sa Sb Ma Mb εa εb εpe`;
and the sharpness pair
`softmax_l1_ratio_tendsto` (ratio → 1 on the `n = 2` family) and
`softmax_l1_bound_is_sharp` (`∀ c < 1, ∃ x δ, c·‖δ‖∞ < ‖p - q‖₁`).

## 7. Explicit non-claims

- **No mathematical novelty.**  The inequality is the standard fact "`LSE` is
  1-smooth w.r.t. ℓ∞, hence its gradient map is 1-Lipschitz w.r.t. the dual ℓ1"
  (equivalently Hoeffding + Pinsker).  The paper must say so in the introduction
  and cite Nair 2025 and Luo et al. 2026 as the sharp-constant neighbours.
- **No claim of being first to formalise softmax sensitivity.**  `rlib` and
  `fxeqxmulfx/transformer` both have machine-checked ℓ1 sensitivity bounds.
  The claim is *the sharp constant*, on a *general finite softmax*, with a
  *quantisation interface*.
- **No floating-point model.**  `softmax` is the real-valued map; the MXFP8 part
  enters only as an *assumed* certified score error (`|ŝ i - s i| ≤ ε`), it is
  not re-derived here.
- **No stability of the numerical evaluation** (overflow/underflow, max-shift):
  the guard-free `exp` definition is mathematically total on `ℝ`; the
  numerically stable variant and its roundoff are TorchLean's subject.
- **No attention architecture claim** (masking, multiple heads, value mixing):
  only the weight vector of one softmax row is bounded.  A causal/masked row is
  a softmax over a subset and is covered by the general statement, but no
  end-to-end transformer theorem is claimed.
- **The constant is a supremum, not a maximum**: for `d > 0` the inequality is
  strict on the extremal family.  Statements must not say "attained".

## 8. Kill criterion (falsifier), and why it did not fire

The task dies if any of the following holds:

1. **The sharp constant is not 1** (some `x, δ` with ratio > 1).  Two global
   proofs (§2.2) and 24 000 random probes say no. **Not fired.**
2. **A machine-checked statement with constant ≤ 1 for the same mixed norm
   already exists** in Mathlib, `rlib`, `fxeqxmulfx/transformer`, TorchLean,
   tx-verify or the `stackedSVD` vendored LSE file.  None was found; the best
   exact hit is `rlib` at constant 2. **Not fired** (but this is the finding
   that forced the `REFORMALIZATION` classification).
3. **The composition is vacuous** — i.e. the MXFP8 error already bounds the
   *weight* error directly, so the softmax step adds nothing.  It does not:
   `mxfp8_pe_beat_error_uniform` bounds a *score* (dot product), and the map
   from scores to weights is what this task controls. **Not fired.**
4. **The statement needs an infinitesimal/linearisation hypothesis** (`δ → 0`,
   or `|δ|` bounded by a problem-dependent constant).  It does not: both proofs
   are global. **Not fired.**
5. **The exact ℓ1 form is not the right target** (e.g. only the positive part
   is provable).  Both are provable and both are sharp (`d` and `d/2`). **Not
   fired.**

Residual risk is *engineering*, not novelty: the subset/sigmoid route needs the
`p(A) = σ(lse_A - lse_{Aᶜ})` algebra for an arbitrary `Finset`, and the
sharpness lemma needs `Filter.Tendsto` plumbing through
`Real.hasDerivAt_sigmoid`.  Both are ordinary Lean work with a working template
(`rlib`) for the analytic half.

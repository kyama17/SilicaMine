# Blueprint: `softmax-l1` — sharp ℓ∞→ℓ1 softmax sensitivity

## Goal

Prove, for a finite nonempty class set `ι` and arbitrary `x δ : ι → ℝ`,

```
∑ i, |softmax (x + δ) i - softmax x i|  ≤  ‖δ‖∞
```

with **no** factor 2, **no** exponential and **no** smallness assumption on `δ`,
and show the constant is optimal.  Then instantiate it with the already-proved
MXFP8 single-beat score error so that a quantised attention row inherits the
same `ℓ1` error, with no extra factor.

Why this is the interesting form (see `G0_novelty.md` §2):

| quantity | existing machine-checked bound | this task |
| --- | --- | --- |
| causal attention row, score error `r` | `2 (e^{2r} - 1)` and `8r` (`fxeqxmulfx/transformer`) | `r` |
| policy softmax, score error `K|t|` | `2 K |t|` (`rlib`) | `K|t|` |

The `rlib` statement is the same theorem; the improvement is exactly the factor
`4 P₊P₋ ≤ 1` that its covariance estimate drops.

## Frozen definitions (`SilicaMine/Approx/SoftmaxSensitivity.lean`)

```lean
noncomputable section

namespace SilicaMine.Approx

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Guard-free softmax.  `exp` is total on `ℝ`, so no max-shift is needed;
this is the mathematical map, not the stable algorithm. -/
noncomputable def softmax (x : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (x i) / ∑ j, Real.exp (x j)

/-- ℓ∞ norm of a finite real vector (finite supremum of absolute values). -/
noncomputable def linfNorm (x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |x i|)

/-- Log-sum-exp restricted to a set of coordinates. -/
noncomputable def lseOn (x : ι → ℝ) (A : Finset ι) : ℝ :=
  Real.log (∑ i ∈ A, Real.exp (x i))
```

Frozen: the three definitions above and the contract theorem's statement.
`Softmax`/`logSumExp` do not exist in Mathlib, so this file also *is* the
reusable API.

## Lemma DAG

Leaf first.  Route **C** (subset/sigmoid) is primary; route **A**
(MVT + mean absolute deviation) is the independent cross-check.

### Layer 0 — API

- **L1 `softmax_pos`** : `0 < softmax x i`.
- **L2 `softmax_sum_one`** : `∑ i, softmax x i = 1`.  (`Finset.sum_div`, `Finset.sum_congr`.)
- **L3 `linfNorm_nonneg`**, **L4 `abs_le_linfNorm`** (`|x i| ≤ linfNorm x`),
  **L5 `linfNorm_le`** (`(∀ i, |x i| ≤ d) → linfNorm x ≤ d`).
  From `Finset.le_sup'` / `Finset.sup'_le`.
- **L6 `sum_exp_pos`** : `0 < ∑ i ∈ A, exp (x i)` for `A.Nonempty`.

### Layer 1 — the two analytic inputs

- **L7 `lseOn_lipschitz`** (Stage-1's first lemma, `Finset` form)

  ```lean
  theorem lseOn_lipschitz {A : Finset ι} (hA : A.Nonempty) {x y : ι → ℝ} {d : ℝ}
      (h : ∀ i ∈ A, |y i - x i| ≤ d) : |lseOn y A - lseOn x A| ≤ d
  ```

  Sketch: `Sx = ∑_{i∈A} exp (x i)`, `Sy = ∑_{i∈A} exp (y i)`.  From `h`,
  `Sy ≤ exp d * Sx` and `Sx ≤ exp d * Sy` (`Finset.sum_le_sum`, `Real.exp_le_exp`,
  `← Real.exp_add`, `Real.exp_pos`); apply `Real.log_le_log` twice (both sums
  positive by L6) and close with `abs_sub_le_iff`.

- **L8 `sigmoid_lipschitz`**

  ```lean
  theorem sigmoid_lipschitz (a b : ℝ) :
      |Real.sigmoid a - Real.sigmoid b| ≤ |a - b| / 4
  ```

  Sketch: `Real.deriv_sigmoid : deriv σ = fun x => σ x * (1 - σ x)`; on `[0,1]`,
  `σ (1 - σ) ≤ 1/4` (`nlinarith` with `Real.sigmoid_pos`, `Real.sigmoid_le_one`);
  then `Convex.norm_image_sub_le_of_norm_deriv_le` on `univ` with `C = 1/4`,
  or on `Icc (min a b) (max a b)`.  (`Real.hasDerivAt_sigmoid`, `Differentiable`.)

### Layer 2 — the two structural lemmas

- **L9 `subset_sum_softmax_eq_sigmoid`**

  ```lean
  theorem subset_sum_softmax_eq_sigmoid {A : Finset ι} (hA : A.Nonempty)
      (hAc : (Finset.univ \ A).Nonempty) (x : ι → ℝ) :
      (∑ i ∈ A, softmax x i) = Real.sigmoid (lseOn x A - lseOn x (Finset.univ \ A))
  ```

  Sketch: split `∑_{univ} exp = SA + SB` with `SA = ∑_{i∈A}`, `SB = ∑_{i∈univ\A}`
  (`Finset.sum_sdiff`, `Finset.disjoint_sdiff`), then
  `SA/(SA+SB) = 1/(1 + SB/SA) = 1/(1 + exp (log SB - log SA))`
  (`Real.exp_sub`, `Real.exp_log`, `div_add_div_same`, positivity), and
  `Real.sigmoid (log SA - log SB) = (1 + exp (-(log SA - log SB)))⁻¹`.

- **L10 `l1_eq_two_mul_posPart`**

  ```lean
  theorem l1_eq_two_mul_posPart (p q : ι → ℝ)
      (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
      (∑ i, |q i - p i|) =
        2 * ∑ i ∈ Finset.univ.filter (fun i => q i < p i), (p i - q i)
  ```

  Sketch: on the filter, `p - q > 0`; off it, `q - p ≥ 0`; the two partial sums
  are equal because `∑ (p - q) = 0` (`Finset.sum_filter_add_sum_filter_not`
  with `Finset.sum_sub_distrib`).

### Layer 3 — the bound on a subset, and the theorem

- **L11 `subset_mass_diff_le`**

  ```lean
  theorem subset_mass_diff_le {A : Finset ι} (x δ : ι → ℝ) :
      |(∑ i ∈ A, softmax (x + δ) i) - (∑ i ∈ A, softmax x i)|
        ≤ linfNorm δ / 2
  ```

  Cases `A = ∅` / `A = univ` (both sides 0) versus `A` and `univ \ A` nonempty:
  L9 at `x` and at `x + δ`, then L8 with arguments
  `lseOn (x+δ) A - lseOn (x+δ) Aᶜ` and `lseOn x A - lseOn x Aᶜ`, then L7 applied
  to `A` and to `Aᶜ` using `abs_le_linfNorm` (the hypothesis
  `|(x+δ) i - x i| = |δ i| ≤ linfNorm δ` holds for every `i`).

- **T1 `softmax_l1_lipschitz`** (contract)

  ```lean
  theorem softmax_l1_lipschitz (x δ : ι → ℝ) :
      ∑ i, |softmax (x + δ) i - softmax x i| ≤ linfNorm δ
  ```

  L10 with `p = softmax (x + δ)`, `q = softmax x` (both sums 1 by L2), then L11
  on the filter set and `two_mul` bookkeeping; `linfNorm δ ≥ 0` from L3.

### Layer 4 — companions

- **C1 `softmax_l1_lipschitz_ball`** : `(∀ i, |δ i| ≤ d) → ∑ |…| ≤ d`.  T1 + L5.
- **C2 `attention_weights_l1_le_mxfp8`** : given a score vector `s` and an
  approximate `s'` with `∀ i, |s' i - s i| ≤ peStepErr k Sa Sb Ma Mb εa εb εpe`,
  the weight vectors satisfy `∑ |softmax s' - softmax s| ≤ peStepErr …`.  C1,
  with `peStepErr` and the pointwise score bound supplied by
  `SilicaMine.Approx.MXFP8Systolic.mxfp8_pe_beat_error_uniform`
  (`peStepErr_nonneg` gives the sign side condition).
  This is the "本命" composition: an interface corollary, deliberately one line,
  whose value is that no factor is introduced.

### Layer 5 — sharpness 2 → 1

- **S1 `softmax_two_eq_sigmoid`** : for `Fin 2`,
  `softmax ![a, b] = ![σ (b - a), σ (a - b)]`; in particular
  `softmax ![-(r/2), r/2] = ![σ (-r), σ r]` and
  `softmax ![r/2, -(r/2)] = ![σ r, σ (-r)]`.
- **S2 `linfNorm_pair`** : `linfNorm ![r, -r] = |r|` (from L4/L5, no `sup'` unfolding).
- **S3 `softmax_l1_ratio_tendsto`** :

  ```lean
  theorem softmax_l1_ratio_tendsto :
      Filter.Tendsto
        (fun r : ℝ => (∑ i : Fin 2, |softmax (xOf r + dOf r) i - softmax (xOf r) i|)
          / linfNorm (dOf r)) (𝓝[>] 0) (𝓝 1)
  ```

  with `xOf r = ![-r/2, r/2]`, `dOf r = ![r, -r]`.  The numerator is
  `2 (σ r - σ (-r)) = 4 σ r - 2`; the limit is the slope of `σ` at `0`, i.e.
  `4 · σ'(0) = 4 · (1/4) = 1`, via `Real.hasDerivAt_sigmoid` and
  `HasDerivAt.tendsto_slope` (needs `open Filter`).
- **S4 `softmax_l1_bound_is_sharp`** : `∀ c < 1, ∃ x δ, 0 < linfNorm δ ∧
  c * linfNorm δ < ∑ |softmax (x+δ) - softmax x|`.  From S3 and
  `eventually_gt_of_tendsto`.

### Route A (independent cross-check, optional if C stalls)

Exactly the `rlib` template, so the analytic half is known to formalise:

- **A1 `softmax_hasDerivAt_dir`** :
  `HasDerivAt (fun t => softmax (x + t • δ) i)
    (softmax (x + t • δ) i * (δ i - ∑ j, softmax (x + t • δ) j * δ j)) t`.
  (`HasDerivAt.exp`, `HasDerivAt.div`, `HasDerivAt.fun_sum`.)
- **A2 `abs_cov_le`** : for `0 ≤ p`, `∑ p = 1`, `|σ i| ≤ 1`, `|δ i| ≤ d`,
  `|∑ i, σ i * p i * (δ i - ∑ j, p j * δ j)| ≤ d`.
- **A3 `mad_le`** : `∑ i, p i * |δ i - ∑ j, p j * δ j| ≤ d`
  (mean absolute deviation ≤ half the range).  Sharp step: split on the sign of
  `δ i - m`; with `S = ∑_{δ>m} p (δ - m)` one has
  `S ≤ P₊(d - m)` and `S ≤ P₋(d + m)`, hence `4S² ≤ (d² - m²) ≤ d²`
  (using `4 P₊ P₋ ≤ (P₊ + P₋)²`), so `2S ≤ d` and the sum is `2S`.
  This is precisely where `rlib`'s `≤ 2K` becomes `≤ K`.
- **A4**: MVT (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`) on `[0,1]`
  with `σ = sign (p - q)`, then L10-style bookkeeping.  Same conclusion as T1.

Do **not** write both routes into the build unless the second one is cheap; a
duplicate proof is an audit asset, not a deliverable.

## Acceptance

- `lake build` and `bash scripts/verify.sh` exit 0; no `sorry`/`admit`; axioms
  within `{propext, Classical.choice, Quot.sound}` (`#print axioms` for T1, C2, S4).
- **Vacuity** (`audit/vacuity.lean`): the instantiation must be non-trivial.
  - `∑ i : Fin 2, |softmax ![log 2, -log 2] i - softmax ![0,0] i| = 3/5`
    (checked to be provable by `simp` + `norm_num` with
    `Real.exp_log`, `Real.exp_neg`);
  - `linfNorm (![log 2, -log 2] : Fin 2 → ℝ) = log 2` (via L4/L5);
  - the contract theorem applied at that point (conclusion `3/5 ≤ log 2`, with
    the left side strictly positive — so neither side is degenerate);
  - the extremal family: `linfNorm (dOf r) = r` for `r > 0` and
    `softmax (xOf r + dOf r) = ![σ r, σ (-r)]`, showing S3 is about a real
    instance.
- **Mutation adequacy** (`audit/mutants/*.lean`, all must fail):
  1. `mutant_mixed_norm_half` — the "Nair 1/2 transfers to the mixed norm" bug:
     at `n = 2`, `x = (-1/2, 1/2)`, `δ = (1, -1)`, the claim
     `∑ |q - p| ≤ ‖δ‖∞ / 2` is false (`2 tanh(1/2) = 0.9242… > 0.5`).
  2. `mutant_covariance_without_two` — route A's covariance bound with the
     factor 2 dropped: at `p = (1/2, 1/2)`, `δ = (1, -1)` the covariance is `1`,
     so `≤ ‖δ‖∞ / 2` is false (`norm_num` refutes it directly).
  3. `mutant_tv_identity_unnormalized` — L10 without `∑ p = ∑ q`:
     for `p = (1, 0)`, `q = (0, 2)` the identity reads `3 = 4`, false
     (`norm_num`).
- **Budget**: 10 rounds, 60 minutes.  Escalation: three consecutive failed
  compile retries on one lemma → report `STUCK: <file> <lemma> <error>`; split
  the lemma (L9 and L10 are the two splittable ones).

## Honest scope

- Real-valued softmax; no floating-point evaluation, no max-shift, no overflow.
- One softmax row (one attention head, one query position); masking is a subset
  and is covered, but no end-to-end transformer error theorem is claimed.
- The MXFP8 composition uses the *certified score error* as a hypothesis; the
  dot-product error itself is `SilicaMine.Approx.MXFP8Systolic`'s theorem, not
  re-proved here.
- The constant 1 is a supremum, not a maximum: for `d > 0` the extremal family
  is strict.  Do not state "attained".
- No mathematical novelty is claimed: this is the sharp constant of the standard
  `LSE`-smoothness / dual-norm pair, machine-checked.  See `G0_novelty.md` §7.

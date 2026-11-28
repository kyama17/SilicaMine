# Blueprint: `mx-scale-policy`

## Goal

Formalize the cost of restricting an MX block scale to E8M0 (a power of two)
instead of the ideal real scale `amax / 448`, and propagate that cost through
the block-dot error budget.

Reference for the E8M0 interpretation and the block-dot bound:
`SilicaMine/Approx/MXFP8.lean`.  Reference for E4M3: `SilicaMine/Approx/FP8.lean`.
Reference for the empirical scale-selection gap: `mx-conformance` (Gap C),
not a formal source.

## Frozen definitions

```lean
def fp8Max : ℝ := 448
def alignedScale (amax : ℝ) : ℝ := amax / fp8Max
def CeilScale (amax S : ℝ) : Prop :=
  0 < S ∧ (∃ e : ℤ, S = 2^e) ∧ alignedScale amax ≤ S ∧ S < 2 * alignedScale amax
def ceilScale (amax : ℝ) : ℝ := 2 ^ Int.ceil (Real.logb 2 (alignedScale amax))
def mxStepR (S : ℝ) (e : Nat) : ℝ := S * fp8ULP e
def subnormalQuantize (S x : ℝ) : ℝ := S * roundToInt (x / (S / 512)) / 512
def mxDotBudget (k : Nat) (Sa Sb Ma Mb ea eb : ℝ) : ℝ :=
  k * Sa * Sb * (ea * Mb + Ma * eb + ea * eb)
```

`CeilScale` is the policy contract: a positive power of two at least
`amax/448` (so no element saturates) and below twice it (so the step is within
a factor 2 of the ideal).  The theorem `ceilScale_spec` shows the canonical
`ceilScale` satisfies it.

## Lemma DAG (leaf first)

- **L1 `ceilScale_spec`** (`0 < amax`): `CeilScale amax (ceilScale amax)`.
  - `e := Int.ceil (Real.logb 2 (alignedScale amax))`.
  - lower bound: `Int.le_ceil` gives `logb ≤ e`; `Real.logb_le_iff_le_rpow`
    converts it to `alignedScale amax ≤ 2^(e:ℝ)`; `Real.rpow_intCast`
    rewrites to the zpow `2^e`.
  - upper bound: `Int.ceil_lt_add_one` gives `e < logb + 1`;
    `Real.rpow_lt_rpow_left_iff` and
    `2^(logb+1) = 2 * 2^logb = 2 * alignedScale amax`
    (`Real.rpow_add`, `Real.rpow_one`, `Real.rpow_logb`).
  - positivity follows from `0 < amax` and `0 < fp8Max`.

- **L2 `ceilScale_no_saturation`**:
  `(∀ i, |x i| ≤ amax) → CeilScale amax S → ∀ i, |x i / S| ≤ fp8Max`.
  - `|x i| / S ≤ amax / S` (divide by `S > 0`), and
    `amax / S ≤ 448` from `amax / 448 ≤ S` (multiply by 448, divide by `S`).

- **T1 `ceilScale_step_lt_two`** (contract theorem):
  `CeilScale amax S → mxStepR S e < 2 * mxStepR (alignedScale amax) e`.
  - unfold `mxStepR`; use `S < 2 * alignedScale amax`, `0 < fp8ULP e`, and
    `0 < alignedScale amax` (from `0 < S < 2 * aligned`).

- **L3 `subnormalQuantize_error`** (`0 < S`):
  `|subnormalQuantize S x - x| ≤ S / 1024`.
  - rewrite the difference as `(S/512) * (roundToInt y - y)` with
    `y = x / (S/512)`, apply `roundToInt_error`, and use `S/512 * 1/2 = S/1024`.

- **T2 `scale_policy_separation`** (tightness):
  `∃ Sstar S x, 0 < Sstar ∧ Sstar = alignedScale 1 ∧ CeilScale 1 S ∧
   0 < x ∧ x ≤ 7*Sstar/512 ∧ |q Sstar x - x| < |q S x - x|`.
  - witness `Sstar = 1/448`, `S = 1/256 = 2^-8`, `x = (3/4) * Sstar / 512`.
  - `CeilScale 1 (1/256)` by `norm_num` (the power is `2^-8`).
  - `subnormalQuantize Sstar x` rounds `3/4` up to 1, error `Sstar/2048`;
    `subnormalQuantize S x` maps to `3/7 < 1/2`, rounds to 0, error
    `3*Sstar/2048`.  `norm_num` after unfolding `subnormalQuantize` and
    `roundToInt`.

- **T3 `ceilScale_dot_budget_lt_two`** (composition):
  for `k > 0`, `Sb > 0`, and a positive factor
  `ea*Mb + Ma*eb + ea*eb`,
  `mxDotBudget k Sa Sb ... < 2 * mxDotBudget k (alignedScale amax) Sb ...`.
  - factor `k * Sb * (ea*Mb + Ma*eb + ea*eb) > 0` and apply T1.

## Acceptance

- `lake build SilicaMine.Approx.MXScale` and `lake build` exit 0.
- `#print axioms` for T1, T2, T3 shows only
  `{propext, Classical.choice, Quot.sound}`.
- G4: `audit/vacuity.lean` compiles; three semantic mutants are rejected:
  drop the power-of-two condition, drop the lower scale bound (saturation),
  and replace the factor 2 by 1.

## Notes and limits

- This is a scale-policy analysis, not a total E4M3 quantizer.  The element
  rounding error is taken from `mx_block_quant_error_bound`; the new content is
  the policy spec, its safety/cost consequences, the tight separation witness,
  and the budget propagation.
- The separation is a statement about the subnormal grid.  For elements in a
  normal binade the per-element relative error is scale-independent (already
  proved in `MXFP8.lean`), so the E8M0 restriction does not change the 1/16
  bound there.  Say this explicitly in the paper.
- Do not claim that this reproduces the 18.9% figure of `mx-conformance`; that
  figure is for a 16-element E2M1 block, while this development is E4M3 and
  proves a worst-case factor and a tight witness, not an average.

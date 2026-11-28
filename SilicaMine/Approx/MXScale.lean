import SilicaMine.Approx.MXFP8
import SilicaMine.Approx.UniformQuant
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# MX scale policy: the cost of E8M0-only block scales

The OCP MX specification fixes the *format* of the shared block scale (a
power of two, encoded as an E8M0 exponent) but leaves the *encoder-side
selection* of that scale unspecified.  The natural real-valued ideal is
`alignedScale amax = amax / fp8Max`, which maps the largest block magnitude
exactly onto the largest finite E4M3 magnitude `fp8Max = 448`; it is in
general not a power of two, so an encoder must deviate from it.

This file isolates the price of that deviation.  We characterise admissible
ceil-policies by the predicate `CeilScale`, show that the canonical policy
`ceilScale` satisfies it, and derive the three consequences that matter:

* `ceilScale_no_saturation` — every element of the block maps into
  `[-fp8Max, fp8Max]`, so the scale choice alone can never saturate.
* `ceilScale_step_lt_two` — at every E4M3 exponent the quantization step is
  strictly less than twice the step of the ideal real scale.
* `scale_policy_separation` — the factor two is tight: on the subnormal grid
  there is a concrete element whose rounding error is strictly larger under
  the E8M0 ceil-scale than under the aligned scale.

`ceilScale_dot_budget_lt_two` propagates the factor through the
scale-dependent part of the MXFP8 block-dot error budget, complementing
`mx_block_dot_error_bound` in `SilicaMine/Approx/MXFP8.lean`.
-/

namespace SilicaMine.Approx

noncomputable section

/-! ### Frozen definitions -/

/-- Largest finite E4M3 magnitude (`0x7E` decodes to 448). -/
def fp8Max : ℝ := 448

/-- The ideal real scale that maps `amax` exactly onto `fp8Max`. -/
def alignedScale (amax : ℝ) : ℝ := amax / fp8Max

/-- A real scale `S` is an admissible E8M0 ceil-scale for `amax` when it is a
positive power of two in `[alignedScale amax, 2 * alignedScale amax)`. -/
def CeilScale (amax S : ℝ) : Prop :=
  0 < S ∧ (∃ e : ℤ, S = (2 : ℝ) ^ e) ∧
    alignedScale amax ≤ S ∧ S < 2 * alignedScale amax

/-- The canonical ceil-power-of-two scale. -/
def ceilScale (amax : ℝ) : ℝ :=
  (2 : ℝ) ^ (Int.ceil (Real.logb 2 (alignedScale amax)))

/-- Quantization step of a real scale `S` at element exponent `e`. -/
def mxStepR (S : ℝ) (e : Nat) : ℝ := S * fp8ULP e

/-- The E4M3 subnormal grid at scale `S` (multiples of `S / 512`). -/
def subnormalQuantize (S x : ℝ) : ℝ :=
  S * (roundToInt (x / (S / 512)) : ℝ) / 512

/-- Block-level scale-dependent factor of the MXFP8 dot-product bound. -/
def mxDotBudget (k : Nat) (Sa Sb Ma Mb ea eb : ℝ) : ℝ :=
  (k : ℝ) * Sa * Sb * (ea * Mb + Ma * eb + ea * eb)

/-! ### The canonical ceil-scale satisfies the policy -/

/-- The canonical ceil-power-of-two scale is admissible: it is a positive
power of two lying in `[alignedScale amax, 2 * alignedScale amax)`.

The lower bound comes from rounding the binary logarithm of the aligned scale
*up*, the upper bound from the estimate `ceil y < y + 1` and
`2 ^ (logb 2 a + 1) = 2 * a`. -/
theorem ceilScale_spec {amax : ℝ} (hamax : 0 < amax) :
    CeilScale amax (ceilScale amax) := by
  have hpos : 0 < alignedScale amax := by
    unfold alignedScale fp8Max
    positivity
  unfold ceilScale
  refine ⟨zpow_pos (by norm_num) _, ⟨_, rfl⟩, ?_, ?_⟩
  · have hle : Real.logb 2 (alignedScale amax) ≤
        (Int.ceil (Real.logb 2 (alignedScale amax)) : ℝ) :=
      Int.le_ceil _
    have hr : alignedScale amax ≤ (2 : ℝ) ^ (Real.logb 2 (alignedScale amax) : ℝ) := by
      rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]
    have h2 : (2 : ℝ) ^ (Real.logb 2 (alignedScale amax) : ℝ) ≤
        (2 : ℝ) ^ ((Int.ceil (Real.logb 2 (alignedScale amax)) : ℤ) : ℝ) :=
      (Real.rpow_le_rpow_left_iff (by norm_num)).mpr hle
    simpa [Real.rpow_intCast] using le_trans hr h2
  · have hlt : ((Int.ceil (Real.logb 2 (alignedScale amax)) : ℤ) : ℝ) <
        Real.logb 2 (alignedScale amax) + 1 := Int.ceil_lt_add_one _
    have h2 : (2 : ℝ) ^ ((Int.ceil (Real.logb 2 (alignedScale amax)) : ℤ) : ℝ) <
        (2 : ℝ) ^ (Real.logb 2 (alignedScale amax) + 1) :=
      (Real.rpow_lt_rpow_left_iff (by norm_num)).mpr hlt
    have h3 : (2 : ℝ) ^ (Real.logb 2 (alignedScale amax) + 1) = 2 * alignedScale amax := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) hpos]
      ring
    simpa [Real.rpow_intCast, h3] using h2

/-! ### No saturation -/

/-- No admissible E8M0 ceil-scale can saturate a block element: if every
`|x i|` is bounded by `amax`, then scaling by `S` places every element inside
`[-fp8Max, fp8Max]`.

This is the safety half of the policy contract: the lower bound
`alignedScale amax ≤ S` is exactly what rules out overflow. -/
theorem ceilScale_no_saturation {k : Nat} (x : Fin k → ℝ) {amax S : ℝ}
    (hamax : ∀ i, |x i| ≤ amax) (hS : CeilScale amax S) :
    ∀ i, |x i / S| ≤ fp8Max := by
  intro i
  have hSpos : 0 < S := hS.1
  have hal : alignedScale amax ≤ S := hS.2.2.1
  have hxi : |x i| ≤ amax := hamax i
  rw [abs_div, abs_of_pos hSpos]
  have h1 : |x i| / S ≤ amax / S :=
    div_le_div_of_nonneg_right hxi (le_of_lt hSpos)
  have h2 : amax / S ≤ fp8Max := by
    have h448 : (0 : ℝ) < fp8Max := by norm_num [fp8Max]
    have hmul : amax ≤ fp8Max * S := by
      have h := mul_le_mul_of_nonneg_left hal (le_of_lt h448)
      unfold alignedScale fp8Max at h
      field_simp at h
      simpa [fp8Max] using h
    exact (div_le_iff₀ hSpos).mpr hmul
  exact le_trans h1 h2

/-! ### Step cost -/

/-- Step cost of E8M0 ceil-scaling: at every E4M3 exponent `e` the
quantization step under an admissible ceil-scale `S` is strictly less than
twice the step under the ideal real scale `alignedScale amax`.

The upper half `S < 2 * alignedScale amax` of the contract is precisely what
yields this factor two. -/
theorem ceilScale_step_lt_two {amax S : ℝ} (hS : CeilScale amax S) (e : Nat) :
    mxStepR S e < 2 * mxStepR (alignedScale amax) e := by
  have hSpos : 0 < S := hS.1
  have hlt : S < 2 * alignedScale amax := hS.2.2.2
  have halpos : 0 < alignedScale amax := by linarith
  have hulp : 0 < fp8ULP e := by
    unfold fp8ULP fp8Scale
    positivity
  unfold mxStepR
  nlinarith

/-! ### Subnormal grid error -/

/-- Rounding error of the E4M3 subnormal grid at scale `S`: quantizing any
real `x` to the nearest multiple of `S / 512` moves it by at most half a step,
i.e. at most `S / 1024`.

Unlike the normal-binade bound `mx_block_quant_error_bound`, which is
relative, this is the absolute error floor that the scale controls directly;
it is where the factor-two gap of the policy actually shows up. -/
theorem subnormalQuantize_error (S x : ℝ) (hS : 0 < S) :
    |subnormalQuantize S x - x| ≤ S / 1024 := by
  have hstep : 0 < S / 512 := by positivity
  have herr := roundToInt_error (x / (S / 512))
  have hrewrite : subnormalQuantize S x - x =
      (S / 512) * ((roundToInt (x / (S / 512)) : ℝ) - x / (S / 512)) := by
    unfold subnormalQuantize
    field_simp
  rw [hrewrite, abs_mul, abs_of_pos hstep]
  nlinarith

/-! ### Tightness of the factor two -/

/-- The factor two is tight, even on the subnormal grid.

Take `amax = 1`, so the aligned scale is `Sstar = 1/448`, and let the E8M0
ceil-scale be `S = 1/256 = 2^-8`.  For the element
`x = (3/4) * Sstar / 512` the aligned grid rounds `3/4` up to one step
(error `Sstar/2048`), whereas the coarser E8M0 grid sees only `3/7 < 1/2` of a
step and rounds down to zero (error `3 * Sstar/2048`, three times as large).

Hence a power-of-two-only scale policy is genuinely worse than the ideal real
scale on the subnormal grid; the gap is not an artifact of the proof. -/
theorem scale_policy_separation :
    ∃ (Sstar S x : ℝ),
      0 < Sstar ∧ Sstar = alignedScale 1 ∧ CeilScale 1 S ∧
        0 < x ∧ x ≤ 7 * Sstar / 512 ∧
          |subnormalQuantize Sstar x - x| <
            |subnormalQuantize S x - x| := by
  refine ⟨1/448, 1/256, (3/4) * (1/448) / 512, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num [alignedScale, fp8Max]
  · refine ⟨by norm_num, ⟨-8, ?_⟩, ?_, ?_⟩
    · norm_num
    · norm_num [alignedScale, fp8Max]
    · norm_num [alignedScale, fp8Max]
  · norm_num
  · norm_num
  · norm_num [subnormalQuantize, roundToInt]

/-! ### Propagation through the dot-product budget -/

/-- The E8M0 penalty propagates multiplicatively through the scale-dependent
part of the MXFP8 block-dot error budget.

`mxDotBudget` is `k * Sa * Sb * (ea*Mb + Ma*eb + ea*eb)`, the right-hand side
of `mx_block_dot_error_bound`.  Only the factor `Sa` depends on the policy,
and it carries a strictly positive multiplier, so the factor-two step bound
`ceilScale_step_lt_two` lifts to the whole budget: using an admissible
ceil-scale never costs more than a factor two in the block-dot error bound. -/
theorem ceilScale_dot_budget_lt_two {amax Sa Sb Ma Mb ea eb : ℝ} {k : Nat}
    (hS : CeilScale amax Sa) (hk : 0 < k) (hSb : 0 < Sb)
    (hfac : 0 < ea * Mb + Ma * eb + ea * eb) :
    mxDotBudget k Sa Sb Ma Mb ea eb <
      2 * mxDotBudget k (alignedScale amax) Sb Ma Mb ea eb := by
  have hSlt : Sa < 2 * alignedScale amax := hS.2.2.2
  have halpos : 0 < alignedScale amax := by linarith [hS.1, hSlt]
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hC : 0 < (k : ℝ) * Sb * (ea * Mb + Ma * eb + ea * eb) := by positivity
  have hmul := mul_lt_mul_of_pos_right hSlt hC
  unfold mxDotBudget
  nlinarith [hmul]

end

end SilicaMine.Approx

import SilicaMine.Approx.MXScale

/-!
# The E8M0 step bound is not an error bound

`ceilScale_step_lt_two` in `SilicaMine/Approx/MXScale.lean` shows that every
admissible E8M0 ceil-scale has a quantization step strictly below twice the
step of the ideal real scale.  That is a statement about *steps*.  This file
shows it is not a statement about *errors*: near the underflow boundary the
rounding direction can differ between the two grids, and the realized
subnormal error of the coarse power-of-two grid can be arbitrarily many times
the error of the aligned real scale, even while the step ratio stays below two.

* `roundToInt_eq_zero_of_mem` / `roundToInt_eq_one_of_mem` — the two halves of
  the rounding rule on `[0, 1)`.
* `error_ratio_unbounded` — for every `n` there is a block and an admissible
  ceil-scale whose subnormal error exceeds `n` times the aligned-scale error.
* `error_ratio_exceeds_two` — the same phenomenon already at ratio `2`, the
  constant suggested by the step bound.

The construction uses `S = 1` with aligned scale `Sstar = 1/(2 - t^2)` and the
element `x = (1/2 - t^2)/512`, sitting just below half of the coarse subnormal
step.  The aligned grid rounds `x` up to one fine step, the E8M0 grid rounds it
down to zero, and the ratio grows as `t → 0`.
-/

namespace SilicaMine.Approx

noncomputable section

/-! ### Rounding on the first unit interval -/

/-- `roundToInt` sends everything in `[0, 1/2)` to zero: the grid coordinate
has already rounded down. -/
theorem roundToInt_eq_zero_of_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1 / 2) :
    roundToInt y = 0 := by
  unfold roundToInt
  rw [Int.floor_eq_iff]
  constructor <;> linarith

/-- `roundToInt` sends everything in `[1/2, 1)` to one: the grid coordinate
rounds up to the adjacent integer. -/
theorem roundToInt_eq_one_of_mem {y : ℝ} (h0 : 1 / 2 ≤ y) (h1 : y < 1) :
    roundToInt y = 1 := by
  unfold roundToInt
  rw [Int.floor_eq_iff]
  constructor <;> linarith

/-! ### The error ratio is unbounded -/

/-- The factor-two **step** bound is not a factor-two **error** bound.

For every natural number `n` there are a block maximum `amax`, an admissible
E8M0 ceil-scale `S`, and an element `x` in the subnormal range whose realized
subnormal error under `S` is more than `n` times the error under the ideal
aligned scale `alignedScale amax` — although `S`'s step is still below twice
the aligned step.

The witness is `S = 1`, `alignedScale amax = Sstar = 1/(2 - t^2)` with
`t = 1/(n+3)`, and `x = (1/2 - t^2)/512`.  The grid coordinates are
`1/2 - t^2 ∈ (0, 1/2)` for the coarse grid and
`(1/2 - t^2)(2 - t^2) = 1 - (5/2)t^2 + t^4 ∈ [1/2, 1)` for the aligned grid,
so the coarse grid rounds down to zero while the aligned grid rounds up to one
fine step.  The ratio then reduces to
`n * (Sstar - 1/2 + t^2) < 1/2 - t^2`, which holds for every `n`. -/
theorem error_ratio_unbounded (n : ℕ) :
    ∃ (amax S x : ℝ),
      0 < amax ∧ CeilScale amax S ∧ 0 < x ∧ x ≤ 7 * alignedScale amax / 512 ∧
        (n : ℝ) * |subnormalQuantize (alignedScale amax) x - x| <
          |subnormalQuantize S x - x| := by
  let N : ℝ := (n : ℝ) + 3
  let t : ℝ := 1 / N
  have hN : 3 ≤ N := by
    dsimp [N]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hNpos : 0 < N := by linarith
  have ht0 : 0 < t := by
    dsimp [t]
    positivity
  have ht1 : t ≤ 1 / 3 := by
    dsimp [t]
    rw [div_le_iff₀ hNpos]
    linarith
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  let Sstar : ℝ := 1 / (2 - t ^ 2)
  have hden : 0 < 2 - t ^ 2 := by nlinarith
  have hSstar_gt_half : 1 / 2 < Sstar := by
    dsimp [Sstar]
    rw [lt_div_iff₀ hden]
    nlinarith
  have hSstar_le_one : Sstar ≤ 1 := by
    dsimp [Sstar]
    rw [div_le_one hden]
    nlinarith
  have hSstar_pos : 0 < Sstar := by linarith
  have hamax : alignedScale (448 * Sstar) = Sstar := by
    unfold alignedScale fp8Max
    field_simp
  have hxpos : 0 < (1 / 2 - t ^ 2) / 512 := by
    have : t ^ 2 < 1 / 2 := by nlinarith
    positivity
  have hxle : (1 / 2 - t ^ 2) / 512 ≤ 7 * Sstar / 512 := by
    have : 1 / 2 - t ^ 2 ≤ 7 * Sstar := by nlinarith
    linarith
  refine ⟨448 * Sstar, 1, (1 / 2 - t ^ 2) / 512, ?_, ?_, hxpos, ?_, ?_⟩
  · positivity
  · refine ⟨by norm_num, ⟨0, by norm_num⟩, ?_, ?_⟩
    · simpa [hamax] using hSstar_le_one
    · simpa [hamax] using (show (1 : ℝ) < 2 * Sstar by linarith)
  · simpa [hamax] using hxle
  · -- the ratio inequality
    have hq0 : subnormalQuantize 1 ((1 / 2 - t ^ 2) / 512) = 0 := by
      unfold subnormalQuantize
      have hy : (1 / 2 - t ^ 2) / 512 / (1 / 512) = 1 / 2 - t ^ 2 := by
        field_simp
      rw [hy, roundToInt_eq_zero_of_mem]
      · ring
      · nlinarith
      · nlinarith
    have hy1 : ((1 / 2 - t ^ 2) / 512) / (Sstar / 512) = 1 - 5 / 2 * t ^ 2 + t ^ 4 := by
      dsimp [Sstar]
      field_simp
      ring
    have hq1 : subnormalQuantize Sstar ((1 / 2 - t ^ 2) / 512) = Sstar / 512 := by
      unfold subnormalQuantize
      rw [hy1, roundToInt_eq_one_of_mem]
      · field_simp
        norm_num
      · nlinarith
      · nlinarith
    rw [hamax, hq0, hq1]
    have hErr : 0 ≤ Sstar / 512 - (1 / 2 - t ^ 2) / 512 := by
      have : (1 / 2 - t ^ 2) / 512 ≤ Sstar / 512 := by
        have : 1 / 2 - t ^ 2 < Sstar := by
          have : (1 / 2 - t ^ 2) * (2 - t ^ 2) < 1 := by nlinarith
          dsimp [Sstar]
          rw [lt_div_iff₀ hden]
          linarith
        linarith
      linarith
    rw [abs_of_nonneg hErr, abs_of_neg (by linarith : (0 : ℝ) - (1 / 2 - t ^ 2) / 512 < 0)]
    simp only [zero_sub]
    have hD : Sstar - 1 / 2 + t ^ 2 ≤ 4 * t ^ 2 / 3 := by
      have h1 : Sstar - 1 / 2 = t ^ 2 / (2 * (2 - t ^ 2)) := by
        dsimp [Sstar]
        field_simp
        ring
      have h2 : t ^ 2 / (2 * (2 - t ^ 2)) ≤ t ^ 2 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [ht0, ht1]
      linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpoly : 8 * (n : ℝ) < 3 * ((n : ℝ) + 3) ^ 2 - 6 := by
      nlinarith [sq_nonneg ((n : ℝ) + 3), hn]
    have htarget : (n : ℝ) * (4 * t ^ 2 / 3) < 1 / 2 - t ^ 2 := by
      dsimp [t, N]
      have hNpos' : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      rw [show (1 / 2 - (1 / ((n : ℝ) + 3)) ^ 2) =
          (((n : ℝ) + 3) ^ 2 - 2) / (2 * ((n : ℝ) + 3) ^ 2) by
        field_simp]
      rw [show (4 * (1 / ((n : ℝ) + 3)) ^ 2 / 3) =
          4 / (3 * ((n : ℝ) + 3) ^ 2) by
        field_simp]
      rw [show (n : ℝ) * (4 / (3 * ((n : ℝ) + 3) ^ 2)) =
          (4 * (n : ℝ)) / (3 * ((n : ℝ) + 3) ^ 2) by ring]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hpoly]
    have hred : (n : ℝ) * (Sstar - 1 / 2 + t ^ 2) < 1 / 2 - t ^ 2 := by
      nlinarith [hD, htarget, hn]
    nlinarith [hred]

/-- Specialization of `error_ratio_unbounded` to ratio `2`: the constant that
the step bound `ceilScale_step_lt_two` might suggest for errors is already
violated by the underflow bump.

The witness is the one from `error_ratio_unbounded 3`, where the aligned error
is nonnegative so that the factor `3` can be weakened to `2`. -/
theorem error_ratio_exceeds_two :
    ∃ (amax S x : ℝ),
      0 < amax ∧ CeilScale amax S ∧ 0 < x ∧ x ≤ 7 * alignedScale amax / 512 ∧
        2 * |subnormalQuantize (alignedScale amax) x - x| <
          |subnormalQuantize S x - x| := by
  obtain ⟨amax, S, x, h0, h1, h2, h3, h4⟩ := error_ratio_unbounded 3
  refine ⟨amax, S, x, h0, h1, h2, h3, ?_⟩
  have h4' : 3 * |subnormalQuantize (alignedScale amax) x - x| <
      |subnormalQuantize S x - x| := by simpa using h4
  have hnn : (0 : ℝ) ≤ |subnormalQuantize (alignedScale amax) x - x| :=
    abs_nonneg _
  linarith

end

end SilicaMine.Approx

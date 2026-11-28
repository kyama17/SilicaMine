import SilicaMine.Approx.MXScaleGap

/-!
# Vacuity witnesses for `mx-scale-gap`

The gap theorem must be satisfiable and non-trivial: the rounding lemmas
compute, the ratio-2 corollary has a witness, and the unbounded family
instantiates at `n = 10`.
-/

namespace SilicaMine.Approx

/-- The zero half of the rounding rule computes. -/
example : roundToInt ((1 : ℝ) / 4) = 0 :=
  roundToInt_eq_zero_of_mem (by norm_num) (by norm_num)

/-- The one half of the rounding rule computes. -/
example : roundToInt ((2 : ℝ) / 3) = 1 :=
  roundToInt_eq_one_of_mem (by norm_num) (by norm_num)

/-- The ratio-2 corollary is non-vacuous. -/
example : ∃ (amax S x : ℝ),
    0 < amax ∧ CeilScale amax S ∧ 0 < x ∧
      x ≤ 7 * alignedScale amax / 512 ∧
        2 * |subnormalQuantize (alignedScale amax) x - x| <
          |subnormalQuantize S x - x| :=
  error_ratio_exceeds_two

/-- The unbounded family instantiates at `n = 10`. -/
example : ∃ (amax S x : ℝ),
    0 < amax ∧ CeilScale amax S ∧ 0 < x ∧
      x ≤ 7 * alignedScale amax / 512 ∧
        (10 : ℝ) * |subnormalQuantize (alignedScale amax) x - x| <
          |subnormalQuantize S x - x| :=
  error_ratio_unbounded 10

end SilicaMine.Approx

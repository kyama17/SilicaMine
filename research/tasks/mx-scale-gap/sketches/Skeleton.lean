import SilicaMine.Approx.MXScale

/-!
# G2 skeleton: `mx-scale-gap`

Frozen signatures for the step-versus-error gap.  Bodies are left open; this
file lives outside `SilicaMine/` so the production build never sees a
placeholder.  Typecheck with:

    lake env lean research/tasks/mx-scale-gap/sketches/Skeleton.lean
-/

namespace SilicaMine.Approx

theorem roundToInt_eq_zero_of_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1 / 2) :
    roundToInt y = 0 := by
  sorry

theorem roundToInt_eq_one_of_mem {y : ℝ} (h0 : 1 / 2 ≤ y) (h1 : y < 1) :
    roundToInt y = 1 := by
  sorry

theorem error_ratio_unbounded (n : ℕ) :
    ∃ (amax S x : ℝ),
      0 < amax ∧ CeilScale amax S ∧ 0 < x ∧ x ≤ 7 * alignedScale amax / 512 ∧
        (n : ℝ) * |subnormalQuantize (alignedScale amax) x - x| <
          |subnormalQuantize S x - x| := by
  sorry

end SilicaMine.Approx

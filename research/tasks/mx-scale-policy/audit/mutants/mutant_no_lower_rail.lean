/-
MUTANT (must be rejected): drop the lower rail of the ceil-scale policy.

Without `alignedScale amax ≤ S`, a power of two below `amax/448` is admitted
and the block saturates.  At amax = 1, S = 1/512 and x = 1, the quotient is
512 > 448.  The specification must reject the weakened policy.
-/
import SilicaMine.Approx.MXScale

namespace SilicaMine.Approx

/-- A weakened policy: positive power of two below twice the aligned scale. -/
def weakCeilScale (amax S : ℝ) : Prop :=
  0 < S ∧ (∃ e : ℤ, S = (2 : ℝ) ^ e) ∧ S < 2 * alignedScale amax

theorem mutant_no_lower_rail (h : weakCeilScale 1 (1 / 512)) :
    ∀ _i : Fin 1, |(1 : ℝ) / (1 / 512)| ≤ fp8Max := by
  intro i
  norm_num [fp8Max]

end SilicaMine.Approx

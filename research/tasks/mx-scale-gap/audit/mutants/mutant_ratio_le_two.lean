/-
MUTANT (must be rejected): the E8M0 error is claimed to stay within twice the
aligned error at the `n = 10` witness of the family.

The explicit values are S = 1, aligned scale 169/337, and
x = 167/173056; the coarse grid rounds x to zero while the aligned grid rounds
it up, so the ratio is far above two.  `norm_num` must refute the claim.
-/
import SilicaMine.Approx.MXScaleGap

namespace SilicaMine.Approx

theorem mutant_ratio_le_two :
    |subnormalQuantize 1 ((167 : ℝ) / 173056) - (167 : ℝ) / 173056| ≤
      2 * |subnormalQuantize ((169 : ℝ) / 337) ((167 : ℝ) / 173056) -
        (167 : ℝ) / 173056| := by
  norm_num [subnormalQuantize, roundToInt]

end SilicaMine.Approx

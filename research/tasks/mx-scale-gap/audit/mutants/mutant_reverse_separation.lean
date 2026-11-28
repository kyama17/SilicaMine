/-
MUTANT (must be rejected): the separation is claimed in the wrong direction,
with the aligned error larger than the E8M0 error at the family witness.
-/
import SilicaMine.Approx.MXScaleGap

namespace SilicaMine.Approx

theorem mutant_reverse_separation :
    |subnormalQuantize ((169 : ℝ) / 337) ((167 : ℝ) / 173056) -
        (167 : ℝ) / 173056| >
      |subnormalQuantize 1 ((167 : ℝ) / 173056) - (167 : ℝ) / 173056| := by
  norm_num [subnormalQuantize, roundToInt]

end SilicaMine.Approx

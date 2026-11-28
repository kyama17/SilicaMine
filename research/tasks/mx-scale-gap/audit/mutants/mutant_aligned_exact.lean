/-
MUTANT (must be rejected): the aligned grid is claimed to be exact at the
family witness, i.e. to quantize `x` to itself.

The grid coordinate is `1 - (5/2)t^2 + t^4`, which is strictly inside
`(1/2, 1)`, so the aligned grid rounds to one fine step, not to `x`.
-/
import SilicaMine.Approx.MXScaleGap

namespace SilicaMine.Approx

theorem mutant_aligned_exact :
    subnormalQuantize ((169 : ℝ) / 337) ((167 : ℝ) / 173056) =
      (167 : ℝ) / 173056 := by
  norm_num [subnormalQuantize, roundToInt]

end SilicaMine.Approx

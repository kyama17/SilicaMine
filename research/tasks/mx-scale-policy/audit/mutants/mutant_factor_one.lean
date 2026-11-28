/-
MUTANT (must be rejected): the E8M0 cost factor is claimed to be 1, not 2.

At amax = 1 and e = 0, the E8M0 scale 1/256 is larger than the aligned scale
1/448, so its step is strictly larger.  The specification must reject the
factor-1 claim.
-/
import SilicaMine.Approx.MXScale

namespace SilicaMine.Approx

theorem mutant_factor_one :
    mxStepR (1 / 256) 0 < mxStepR (alignedScale 1) 0 := by
  norm_num [mxStepR, alignedScale, fp8Max, fp8ULP, fp8Scale]

end SilicaMine.Approx

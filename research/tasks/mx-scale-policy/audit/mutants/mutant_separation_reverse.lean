/-
MUTANT (must be rejected): reverse the policy-separation inequality.

The aligned scale has the smaller error on the witness block (1/2048 of the
scale unit) and the E8M0 ceil scale the larger one (3/2048).  Claiming the
opposite must be rejected.
-/
import SilicaMine.Approx.MXScale

namespace SilicaMine.Approx

theorem mutant_separation_reverse :
    |subnormalQuantize (1 / 448) ((3 : ℝ) / 4 * (1 / 448) / 512) -
        (3 : ℝ) / 4 * (1 / 448) / 512| ≥
      |subnormalQuantize (1 / 256) ((3 : ℝ) / 4 * (1 / 448) / 512) -
        (3 : ℝ) / 4 * (1 / 448) / 512| := by
  norm_num [subnormalQuantize, roundToInt]

end SilicaMine.Approx

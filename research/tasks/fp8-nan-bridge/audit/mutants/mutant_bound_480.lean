/-
MUTANT (must be rejected): the maximum finite value is claimed to be `480`.

Mutation: the sharpness witness `0x7E ↦ 448` is replaced by `0x7E ↦ 480`, i.e.
the surrogate's out-of-format NaN value is taken as the format maximum.  This
is the "bound 480 instead of 448" mutation of the contract's risk table.

Refuting code: `0x7E` has `fp8ToReal 0x7E = 448`, not `480`; `norm_num` must
refute `448 = 480`.
-/
import SilicaMine.Approx.FP8Bridge

namespace SilicaMine.Approx

/-- The maximum finite code with the wrong value. -/
example : fp8ToReal (BitVec.ofNat 8 0x7E) = 480 := by
  rw [fp8ToReal_maxFinite]
  norm_num

end SilicaMine.Approx

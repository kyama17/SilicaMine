/-
MUTANT (must be rejected): the range bound is weakened to `440`.

Mutation: the contract's `|fp8ToReal x| ≤ 448` is stated with `440` instead of
`448`.  Nothing about the NaN hypothesis changes; the bound is simply wrong.

Refuting code: `0x7E` (exponent field `15`, mantissa field `6`, the largest
finite E4M3 code) has `fp8ToReal 0x7E = 448`, and `448 ≤ 440` is false.
`norm_num` must refute the claim.
-/
import SilicaMine.Approx.FP8Bridge

namespace SilicaMine.Approx

/-- The bound with the wrong constant: it is false at the sharpness witness. -/
example : |fp8ToReal (BitVec.ofNat 8 0x7E)| ≤ 440 := by
  rw [fp8ToReal_maxFinite]
  norm_num

end SilicaMine.Approx

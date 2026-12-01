/-
MUTANT (must be rejected): the subnormal grid is `m/256` instead of `m/512`.

Mutation: `fp8Mag`'s `e = 0` branch is `m / 256`, i.e. the smallest subnormal
step is doubled (`2^-8` instead of `2^-9`).  Normal codes are unaffected, so
the mutation is only visible below the first binade.

Refuting code: `0x01` (exponent field `0`, mantissa field `1`) decodes to
`1/512`, not `1/256`.  The equality `1/512 = 1/256` is false, so this file
must fail.
-/
import SilicaMine.Approx.FP8Bridge

namespace SilicaMine.Approx

/-- The subnormal grid with the wrong denominator. -/
example : fp8ToReal (BitVec.ofNat 8 0x01) = 1 / 256 := by
  have hsign : fp8Sign (BitVec.ofNat 8 0x01) = 1 := by
    unfold fp8Sign
    norm_num
  have hexp : fp8Exp (BitVec.ofNat 8 0x01) = 0 := by decide
  have hmant : fp8Mant (BitVec.ofNat 8 0x01) = 1 := by decide
  unfold fp8ToReal fp8Mag
  rw [hsign, hexp, hmant]
  norm_num

end SilicaMine.Approx

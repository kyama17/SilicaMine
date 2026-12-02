/-
MUTANT (must be rejected): `fp8IsNaN` excludes only the negative NaN code.

Mutation: `fp8IsNaN x := x.toNat == 255` instead of
`(fp8Exp x == 15) && (fp8Mant x == 7)`.  The frozen contract's predicate is
symmetric in the sign bit, so this mutant leaves `0x7F` on the bridged side.

Refuting code: `0x7F` (exponent field `15`, mantissa field `7`).  The mutated
predicate returns `false` there, and the headline would claim

    fp8ToReal 0x7F = Model.toReal (ofNatBits 0x7F),

i.e. `480 = 0`.  The equality is false, so this file must fail to elaborate.
-/
import SilicaMine.Approx.FP8Bridge

open FloatLib.Floats.Formats.BinaryInterchange

namespace SilicaMine.Approx

/-- Mutated NaN test: only `0xFF`. -/
def fp8IsNaN_mutant (x : BitVec 8) : Bool := x.toNat == 255

/-- The mutant really does admit `0x7F` as a non-NaN code. -/
example : fp8IsNaN_mutant (BitVec.ofNat 8 0x7F) = false := by decide

/-- The headline under the mutated predicate fails at `0x7F`: `480 ≠ 0`. -/
example : fp8ToReal (BitVec.ofNat 8 0x7F) =
    Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) 0x7F) := by
  rw [fp8ToReal_nanCode_pos, model_toReal_nanCode_pos]
  norm_num

end SilicaMine.Approx

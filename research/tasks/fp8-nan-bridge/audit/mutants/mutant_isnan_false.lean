/-
MUTANT (must be rejected): `fp8IsNaN` is the constant `false`.

Mutation: `fp8IsNaN x := false`, i.e. the surrogate claims to be total and
OCP-conformant on all 256 codes.  This is the most natural "simplification"
and it is exactly what the two NaN witnesses refute.

Refuting code: `0x7F` gives `480 ≠ 0` (and `0xFF` gives `-480 ≠ 0`).  The
headline instantiated at `0x7F` is false, so this file must fail.
-/
import SilicaMine.Approx.FP8Bridge

open FloatLib.Floats.Formats.BinaryInterchange

namespace SilicaMine.Approx

/-- Mutated NaN test: never NaN. -/
def fp8IsNaN_mutant (_x : BitVec 8) : Bool := false

/-- The mutant admits both NaN codes. -/
example : fp8IsNaN_mutant (BitVec.ofNat 8 0xFF) = false := by decide

/-- The headline under the mutated predicate fails at `0x7F`. -/
example : fp8ToReal (BitVec.ofNat 8 0x7F) =
    Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) 0x7F) := by
  rw [fp8ToReal_nanCode_pos, model_toReal_nanCode_pos]
  norm_num

end SilicaMine.Approx

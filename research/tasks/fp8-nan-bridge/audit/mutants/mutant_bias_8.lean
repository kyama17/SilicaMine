/-
MUTANT (must be rejected): the bridge uses exponent bias `8`.

Mutation: `fp8Scale e := 2^(e - 8)` instead of `2^(e - 7)`.  This is the
classic off-by-one bias error; it is invisible on the all-zero code and on
the NaN codes, so it must be refuted by a nonzero normal code.

Refuting code: `0x38` (exponent field `7`, mantissa field `0`) is `1` under
the real decoder and `2^(7-8) = 1/2` under the mutant.  The equality
`1 = 1/2` is false, so this file must fail.
-/
import SilicaMine.Approx.FP8Bridge

open FloatLib.Floats.Formats.BinaryInterchange

namespace SilicaMine.Approx

noncomputable section

/-- Mutated scale: bias `8`. -/
def fp8Scale_mutant (e : Nat) : ℝ := (2 : ℝ) ^ ((e : ℤ) - 8)

/-- The mutant bridge instantiated at `0x38` claims `1 = 1/2`. -/
example : fp8ToReal (BitVec.ofNat 8 0x38) =
    fp8Scale_mutant 7 * (1 + (0 : ℝ) / 8) := by
  have h := fp8ToReal_ofExpMant 7 0 (by norm_num) (by norm_num) (by norm_num)
  rw [show fp8OfExpMant 7 0 = (BitVec.ofNat 8 0x38) from by decide] at h
  rw [h]
  unfold fp8Scale_mutant
  norm_num [fp8Scale]

end

end SilicaMine.Approx

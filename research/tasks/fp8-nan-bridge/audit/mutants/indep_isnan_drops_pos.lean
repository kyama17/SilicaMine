/-
MUTANT (must be rejected), authored at Stage 4 from `contract.json` only.

Mutation: the NaN test is sign-asymmetric --- it keeps the exponent/mantissa
shape `(e, m) = (15, 7)` but exempts only the *negative* code, i.e. it returns
`true` just for `0xFF`.  The contract's `fp8IsNaN_iff` says the excluded set is
exactly `{0x7F, 0xFF}`, and `fp8IsNaN` is defined from the exponent and
mantissa fields alone, so the sign bit must not matter.

Refuting code: `0x7F` (positive NaN, exponent field `15`, mantissa field `7`).
The mutation reports `fp8IsNaN 0x7F = false`, so the headline's hypothesis
holds there and the mutated bridge would claim

    fp8ToReal 0x7F = Model.toReal (ofNatBits 0x7F),   i.e.   480 = 0,

which the contract lists as `fp8ToReal_nanCode_pos` and
`model_toReal_nanCode_pos`.  The last theorem below must fail.
-/
import SilicaMine.Approx.FP8Bridge

open FloatLib.Floats.Formats.BinaryInterchange

namespace SilicaMine.Approx

/-- Mutated NaN test: the contract's pair, but only with the sign bit set. -/
def fp8IsNaN_indep (x : BitVec 8) : Bool :=
  (fp8Exp x == 15) && (fp8Mant x == 7) && decide (128 ≤ x.toNat)

/-- The mutation really does leave the positive NaN code on the bridged side. -/
theorem indep_hypothesis_at_pos_nan :
    fp8IsNaN_indep (BitVec.ofNat 8 0x7F) = false := by
  decide

/-- The mutated headline at the code the mutation admits: `480 = 0`. -/
theorem indep_bridge_at_pos_nan :
    fp8ToReal (BitVec.ofNat 8 0x7F) =
      Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) 0x7F) := by
  rw [fp8ToReal_nanCode_pos, model_toReal_nanCode_pos]
  norm_num

end SilicaMine.Approx

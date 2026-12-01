/-
MUTANT (must be rejected), authored at Stage 4 from `contract.json` only.

Mutation: the range bound is stated for all 256 codes, i.e. the
`fp8IsNaN x = false` hypothesis of `abs_fp8ToReal_le_448` is dropped.  This is
the "the surrogate never leaves `[-448, 448]`" reading, which the contract
explicitly forbids as non-claim C3: "`448` is not a bound on NaN codes".

Refuting codes: `0x7F` and `0xFF`.  The contract fixes
`fp8ToReal 0x7F = 480` and `fp8ToReal 0xFF = -480`, so `|fp8ToReal 0xFF| = 480`
and `480 ≤ 448` is false.  This also shows the hypothesis is load-bearing: the
bound is not a theorem about all codes, only about the non-NaN ones.

No implementer mutant tests this direction (they all alter the decoder or the
NaN predicate); this one alters only the statement, which is where a silent
strengthening would hide.
-/
import SilicaMine.Approx.FP8Bridge

namespace SilicaMine.Approx

/-- The bound with the non-NaN hypothesis dropped, at the negative NaN code. -/
theorem indep_bound_at_neg_nan :
    |fp8ToReal (BitVec.ofNat 8 0xFF)| ≤ 448 := by
  rw [fp8ToReal_nanCode_neg]
  norm_num

end SilicaMine.Approx

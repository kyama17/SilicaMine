/-
MUTANT (must be rejected): the datapath model forgets the W-bit truncation, i.e.
divides the *full* shifted dividend `a * 2^k` instead of its low `W` bits.

If that were harmless, the worst-case witness of `width_div_worst` would survive:
at `W = 2`, `k = 2` and `a = b = 3` the untruncated datapath computes
`(3 * 4) / 3 = 4`, not `0`.  So the `% 2^W` is not cosmetic.
-/
import SilicaMine.Approx.WidthDivider

namespace SilicaMine.Approx

/-- The buggy model: shift and divide, but keep every bit. -/
def widthShiftDivNoTrunc (W k a b : Nat) : Nat := (a * 2 ^ k) / b

/-- The mutant's claim: the untruncated model still returns the truncated worst
case value `0` at `W = 2`, `a = b = 3`, `k = 2`. -/
theorem mutant_no_truncation : widthShiftDivNoTrunc 2 2 3 3 = 0 := by
  decide

end SilicaMine.Approx

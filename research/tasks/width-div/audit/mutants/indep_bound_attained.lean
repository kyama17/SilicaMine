/-
INDEPENDENT MUTANT (reviewer-authored from `contract.json` only; must be
rejected): the `2^-k` bound of `width_div_feasible` is claimed to be *attained*
on the feasible region, not merely approached — i.e. some fitting operand pair
has error exactly `2^-k`.

It is attained nowhere.  Inside the feasible region the error is
`s / (b * 2^k)` with `s = (a * 2^k) % b < b`, so it is always *strictly* below
`2^-k`; the supremum is approached as the residue tends to `b - 1` but never
reached.  The maximal-residue instance `W = 8`, `k = 4`, `a = 15`, `b = 7` has
`s = 6 = b - 1`, `q̂ = 34`, and error `15/7 - 17/8 = 1/56`, not `2^-4 = 1/16`.
-/
import SilicaMine.Approx.WidthDivider

namespace SilicaMine.Approx

/-- The mutant's claim: the feasible-region sup `2^-k` is attained at the
operand pair with the largest residue (`W = 8`, `k = 4`, `a = 15`, `b = 7`). -/
theorem indep_bound_attained :
    |(widthShiftDiv 8 4 15 7 : ℝ) / 2 ^ 4 - (15 : ℝ) / 7| = 1 / 2 ^ 4 := by
  norm_num [widthShiftDiv]

end SilicaMine.Approx

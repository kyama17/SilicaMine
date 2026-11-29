/-
MUTANT (must be rejected): the claim that `k` iterates give the error bound
`alpha^(k-1) * |x - x*|` (off by one in the geometric schedule).

For `f x = x/2 + 1`, `x = 0`, `x* = 2` and `k = 2`, the true error is `1/2`,
while `(1/2)^1 * 2 = 1`.
-/
import SilicaMine.Approx.AnytimeRefinement

namespace SilicaMine.Approx

theorem mutant_iterate_off_by_one :
    |iterate (affine (1 / 2) 1) 2 0 - 2| = (1 / 2 : ℝ) ^ 1 * |0 - 2| := by
  norm_num [iterate, affine]

end SilicaMine.Approx

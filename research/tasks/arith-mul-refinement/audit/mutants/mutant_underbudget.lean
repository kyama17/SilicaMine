/-
MUTANT (must be rejected): the budget is set to a constant that is too small
for the truncated datapath.

At `W = 4, K = 1` the actual error on `3 * 5` is 7, so a budget of 4 is
unsound.  The specification must reject the under-budget claim.
-/
import SilicaMine.Arithmetic.MulRefinement

namespace SilicaMine.Arithmetic

open SilicaMine.Core
open SilicaMine.Approx

theorem mutant_underbudget :
    |((approxMul 4 1 3#4 5#4).toNat : ℝ) -
      ((exactMul 4 3#4 5#4).toNat : ℝ)| ≤ 4 := by
  have h := truncMul_pointwise_error 4 1 3#4 5#4
  norm_num [approxMul, approxMulNat, exactMul] at h ⊢

end SilicaMine.Arithmetic

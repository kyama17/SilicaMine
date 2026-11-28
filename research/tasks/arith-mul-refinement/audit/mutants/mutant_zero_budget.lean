/-
MUTANT (must be rejected): the refinement is claimed with a zero budget.

The truncated datapath is not exact: at `W = 4, K = 1` the pointwise error on
`3 * 5` is 7, not 0.  The specification must reject the zero-budget claim.
-/
import SilicaMine.Arithmetic.MulRefinement

namespace SilicaMine.Arithmetic

open SilicaMine.Core
open SilicaMine.Approx

theorem mutant_zero_budget :
    |((approxMul 4 1 3#4 5#4).toNat : ℝ) -
      ((exactMul 4 3#4 5#4).toNat : ℝ)| ≤ 0 := by
  have h := truncMul_pointwise_error 4 1 3#4 5#4
  norm_num [approxMul, approxMulNat, exactMul] at h ⊢

end SilicaMine.Arithmetic

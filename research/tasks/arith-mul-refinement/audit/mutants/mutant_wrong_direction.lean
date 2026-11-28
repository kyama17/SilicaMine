/-
MUTANT (must be rejected): the refinement is claimed in the wrong direction.

The exact multiplier is not refined by the truncated one with zero error at
the same concrete instance; the error is 7.
-/
import SilicaMine.Arithmetic.MulRefinement

namespace SilicaMine.Arithmetic

open SilicaMine.Core
open SilicaMine.Approx

theorem mutant_wrong_direction :
    |((exactMul 4 3#4 5#4).toNat : ℝ) -
      ((approxMul 4 1 3#4 5#4).toNat : ℝ)| ≤ 0 := by
  have h := truncMul_pointwise_error 4 1 3#4 5#4
  norm_num [approxMul, approxMulNat, exactMul] at h ⊢

end SilicaMine.Arithmetic

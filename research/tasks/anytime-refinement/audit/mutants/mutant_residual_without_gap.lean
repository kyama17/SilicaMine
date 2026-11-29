/-
MUTANT (must be rejected): the claim that the residual test needs no
contraction gap, i.e. that `|f x - x| <= delta` already bounds the distance to
the fixed point by `delta`.

Take `f x = 3/4 x + 1` (fixed point 4), `x = 0`, `delta = 1`.  The step is
`|1 - 0| = 1 <= 1`, but the distance to the fixed point is `|1 - 4| = 3`.  The
factor `1 - alpha` is exactly what the mutant drops.
-/
import SilicaMine.Approx.AnytimeRefinement

namespace SilicaMine.Approx

theorem mutant_residual_without_gap :
    |affine (3 / 4) 1 0 - 4| ≤ (1 : ℝ) := by
  norm_num [affine]

end SilicaMine.Approx

/-
MUTANT (must be rejected): the claim that the early-exit loop always stops
after one step.

With `f x = x/2 + 1`, threshold `1/4`, fuel 4 and start 0, the loop needs
three steps (the residuals are `1`, `1/2`, `1/4`), not one.
-/
import SilicaMine.Approx.AnytimeRefinement

namespace SilicaMine.Approx

theorem mutant_early_exit_one_step :
    (runResidual (affine (1 / 2) 1) (1 / 4) 4 0).2 = 1 := by
  norm_num [runResidual, affine]

end SilicaMine.Approx

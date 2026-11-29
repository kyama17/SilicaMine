/-
MUTANT (must be rejected): `top2_mask_optimal` with `<` instead of `≤`.

The mutated headline claims that *every* 2:4 pruning strictly exceeds the
bottom-two squared mass.  It is killed by the all-tied group
`w = (1,1,1,1)` with `M = {2,3}`: there the claim reads `2 < 2`.
-/
import SilicaMine.Approx.SparseMask
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace SilicaMine.Approx

def w1111 : Fin 4 → ℝ := ![1, 1, 1, 1]

/-- The mutant's premise is satisfiable (ordering hypotheses hold). -/
example : |w1111 1| ≤ |w1111 0| ∧ |w1111 2| ≤ |w1111 1| ∧ |w1111 3| ≤ |w1111 2| := by
  norm_num [w1111]

/-- The mutated conclusion, instantiated at the killing witness: `2 < 2`. -/
example : w1111 2 ^ 2 + w1111 3 ^ 2 < pruneError w1111 ({2, 3} : Finset (Fin 4)) := by
  norm_num [pruneError, w1111]

end SilicaMine.Approx

/-
MUTANT (must be rejected): `top2_mask_optimal` without the smallest-pair
ordering hypothesis `h23 : |w 3| ≤ |w 2|`.

Only the top pair is assumed ordered.  The mutant is killed by
`w = (1,1,1,10)` with `M = {0,1}`: the claim reads `w 2² + w 3² = 101 ≤ 2`,
while `h01` and `h12` still hold.
-/
import SilicaMine.Approx.SparseMask
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace SilicaMine.Approx

def w11110 : Fin 4 → ℝ := ![1, 1, 1, 10]

/-- The mutant's remaining hypotheses are satisfiable: `|w 1| ≤ |w 0|` and
`|w 2| ≤ |w 1|` hold; only `h23` fails. -/
example : |w11110 1| ≤ |w11110 0| ∧ |w11110 2| ≤ |w11110 1| := by
  norm_num [w11110]

/-- The mutated conclusion, instantiated at the killing witness: `101 ≤ 2`. -/
example : w11110 2 ^ 2 + w11110 3 ^ 2 ≤ pruneError w11110 ({0, 1} : Finset (Fin 4)) := by
  norm_num [pruneError, w11110]

end SilicaMine.Approx

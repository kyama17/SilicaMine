/-
MUTANT (must be rejected): the separator of `top2_mask_optimal_iff` with its
orientation flipped, `|w j| ≤ |w i|` (the "kept ≤ dropped" misreading) instead
of `|w i| ≤ |w j|`.

The mutant is killed at `w = (3,2,2,2)`, `M = {1,2}`: the optimal value is
attained there (`8 = 8`), so the left-hand side holds, but the flipped
separator demands `|w 0| ≤ |w 1|`, i.e. `3 ≤ 2`.
-/
import SilicaMine.Approx.SparseMask
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace SilicaMine.Approx

def w3222 : Fin 4 → ℝ := ![3, 2, 2, 2]

/-- The killing witness really attains the optimal value: `8 = 8`. -/
example : pruneError w3222 ({1, 2} : Finset (Fin 4)) = w3222 2 ^ 2 + w3222 3 ^ 2 := by
  norm_num [pruneError, w3222]

/-- The mutated (flipped) separator, instantiated at the killing witness. -/
example : ∀ i ∈ ({1, 2} : Finset (Fin 4)), ∀ j, j ∉ ({1, 2} : Finset (Fin 4)) →
    |w3222 j| ≤ |w3222 i| := by
  intro i hi j hj
  fin_cases i <;> fin_cases j <;> simp_all [w3222]

end SilicaMine.Approx

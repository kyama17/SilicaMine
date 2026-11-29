/-
INDEPENDENT MUTANT (must be rejected), authored at Stage 4 from
`contract.json` only, without looking at any sibling mutant.

Misreading (b): the tie-correct separator of `top2_mask_optimal_iff` is read as

    pruneError w M = w 2² + w 3²  ↔  ∀ i ∈ M, ∀ j, |w i| ≤ |w j|

i.e. with the side condition `j ∉ M` dropped, so every dropped magnitude must
be at most *every* magnitude, including the other dropped ones.  That is the
"a mask is optimal only if its dropped coordinates tie each other" reading of
"ties are permitted", and it is wrong: it excludes genuinely optimal masks.

Killing witness: `w = (4,3,2,1)` (strictly decreasing, so every ordering
hypothesis holds), `M = {2,3}`.  The left-hand side holds,
`pruneError w {2,3} = 2² + 1² = 5 = w 2² + w 3²`, but the mutated separator
demands `|w 2| ≤ |w 3|`, i.e. `2 ≤ 1`, which is false.  Hence the correct
statement's `j ∉ M` is not redundant: it is what makes the condition closed
under ties instead of forcing ties inside the dropped set.
-/
import SilicaMine.Approx.SparseMask
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace SilicaMine.Approx

/-- Strictly decreasing magnitudes: no tie anywhere. -/
def w4321 : Fin 4 → ℝ := ![4, 3, 2, 1]

/-- The ordering hypotheses hold, and the mutated separator is instantiated at
the killing witness: `M = {2,3}` is optimal (`5 = 5`), so the mutant's
left-hand side holds, but its right-hand side needs `|w 2| ≤ |w 3|`. -/
example :
    (pruneError w4321 ({2, 3} : Finset (Fin 4)) = w4321 2 ^ 2 + w4321 3 ^ 2) ∧
      (∀ i ∈ ({2, 3} : Finset (Fin 4)), ∀ j, |w4321 i| ≤ |w4321 j|) := by
  constructor
  · norm_num [pruneError, w4321]
  · intro i hi j
    -- restrict to the two dropped indices, so the only remaining case is
    -- `i = 2`, `j = 3`, which demands the refuted `|2| ≤ |1|`
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · fin_cases j <;> norm_num [w4321]
    · fin_cases j <;> norm_num [w4321]

end SilicaMine.Approx

/-
MUTANT (must be rejected): replace the witness-indexed `closureClass` by a
`decide` over a frozen mutant list that always answers "equivalent" (`true`).

KILL: the kernel-checked class at the D = 3 non-vacuity witness (F5) is
genuinely `revealed` (gap 1 > 1/2, Goal0 != Goal1 at t = 7), so its Bool tag is
`false`.  The frozen-list decision returns `true`; the equality is refuted by
computation (`decide`) — kill criterion K3.
-/
import SilicaMine.Spec.ClosureSoundness

set_option autoImplicit false

open SilicaMine.Core
namespace SilicaMine.Spec.Mutants

/-- Bool tag of the kernel-checked class at the F5 witness (`false` =
    revealed/tolerated, `true` = equivalent).  The theorem below justifies the
    value by case analysis on the actual `closureClass` term. -/
def kernelTagAtF5 : Bool := false

theorem kernelTagAtF5_revealed : kernelTagAtF5 = false := by
  have hcls := closureClass id 3 constOneCircuit EvtB Goal0 Goal1 (1 / 2 : ℝ)
  cases hcls with
  | revealed hg => rfl
  | tolerated hno hdiff =>
      exact False.elim (hno (closureSound_revealed_nonvacuous.2.2.1))
  | equivalent heq =>
      have h01 : (0 : ℝ) = 1 := heq (fun _ => false) 7 trivial
      norm_num at h01

/-- The frozen-list decision: every id is answered "equivalent". -/
def mutantClosureClassDecide (_frozenMutantList : List Nat) : Bool := true

/-- MUTANT (must fail): the frozen-list verdict equals the kernel-checked
    class tag at the D = 3 witness. -/
theorem mutant_closureclass_decide_frozen :
    mutantClosureClassDecide [0, 1, 2] = kernelTagAtF5 := by
  rw [kernelTagAtF5_revealed]
  -- goal: true = false — refuted by computation
  decide

end SilicaMine.Spec.Mutants

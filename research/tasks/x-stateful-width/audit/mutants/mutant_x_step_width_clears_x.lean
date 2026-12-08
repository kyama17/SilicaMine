/-
MUTANT (must be rejected): `xStepW` clears `.x` to `.zero` instead of holding it.

The frozen width lift is `xStepW s i j := xStep (s j) (i j)` with the 1-bit
transition `if s.reg = .x then .x else i.inData`.  This mutant flips the
then-branch to `.zero`, so a component forgets its X after one cycle.  The kill
is `xHold_step_width` (and transitively `xSticky_until_clear_width`): at
`(s j).reg = .x` the mutant's result is `.zero`, so the theorem below cannot
elaborate.
-/
import SilicaMine.Spec.StatefulXDetectorWidth

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant width transition: an X component register is cleared, not held. -/
def xStepWMutClear {W : Nat} (s : XStateW W) (i : SkidInput4W W) (j : Fin W) : XState :=
  { reg := if (s j).reg = .x then .zero else (i j).inData
    underRst := false
    muxX := false }

/-- The kill: the frozen first lemma restated for the mutant at every component. -/
theorem mutant_x_step_width_clears_x (W : Nat) [NeZero W]
    (s : XStateW W) (i : SkidInput4W W) (j : Fin W) (h : (s j).reg = .x) :
    (xStepWMutClear s i j).reg = .x := by
  simp [xStepWMutClear, h]

/-- The kill at the concrete W = 2, j = 0 witness with a differing input. -/
def mut2State : XStateW 2 := fun j =>
  if j = 0 then { reg := .x, underRst := false, muxX := false }
  else { reg := .one, underRst := false, muxX := false }

def mut2Input : SkidInput4W 2 := fun _ =>
  { inValid := .one, inData := .one, outReady := .one }

example : (xStepWMutClear mut2State mut2Input 0).reg = .x := by
  simp [xStepWMutClear, mut2State, mut2Input]

end SilicaMine.Spec.Mutants

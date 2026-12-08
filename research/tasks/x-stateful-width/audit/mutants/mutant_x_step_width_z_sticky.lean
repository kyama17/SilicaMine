/-
MUTANT (must be rejected): `xStepW` also holds `.z` instead of overwriting it.

The frozen 1-bit `xStep` is `if s.reg = .x then .x else i.inData`, so `.z` is
overwritten by the sampled input (there is no `.z` stickiness).  This mutant
inserts a second sticky branch for `.z`.  The kill is the contract's W = 2
vacuity witness: component 1 holds `.z` while its input supplies `.zero`; the
frozen table gives `.zero` and the mutant gives `.z`, so the assertion below
cannot elaborate (kill criterion 2).
-/
import SilicaMine.Spec.StatefulXDetectorWidth

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant width transition: `.z` becomes absorbing as well as `.x`. -/
def xStepWMutZSticky {W : Nat} (s : XStateW W) (i : SkidInput4W W) (j : Fin W) : XState :=
  { reg := if (s j).reg = .x then .x
           else if (s j).reg = .z then .z else (i j).inData
    underRst := false
    muxX := false }

/-- W = 2, j = 1: a `.z` register with a `.zero` sampled input. -/
def zStickyState2 : XStateW 2 := fun j =>
  if j = 0 then { reg := .x, underRst := false, muxX := false }
  else { reg := .z, underRst := false, muxX := false }

def zeroInput2 : SkidInput4W 2 := fun _ =>
  { inValid := .one, inData := .zero, outReady := .one }

/-- The kill: the frozen table says `.z` is overwritten by `.zero`. -/
theorem mutant_x_step_width_z_sticky :
    (xStepWMutZSticky zStickyState2 zeroInput2 (1 : Fin 2)).reg = .zero := by
  simp [xStepWMutZSticky, zStickyState2, zeroInput2]

/-- A second kill: the frozen one-step transition at the same witness. -/
example : (xStepW zStickyState2 zeroInput2 (1 : Fin 2)).reg = .zero := by
  simp [xStepW, xStep, zStickyState2, zeroInput2]

end SilicaMine.Spec.Mutants

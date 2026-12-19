/-
INDEPENDENT MUTANT (Stage 4 reviewer; must be rejected): the `active, save`
branch of the power transition drops the retention installation (it only
changes the mode to `.save`, leaving `shadowValid`, `retMask`, and `shadow`
untouched).  The contract's positive retained recovery requires a save keeping
`j` to install `shadowValid = true`, `retMask j = true`, and the target shadow
known, so the retained `W = 2, j = 0` multi-phase witness must keep target cell
0 as known `.one` at evaluation cycle 4; under the mutant save the target is
tainted `.x` at power-off and not restored.  This is independent of the
implementer's off-branch inversion mutant: the save itself fails to install
retention.
-/
import SilicaMine.Spec.ScopedPowerRetained

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained.Indep

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant transition: active/save records the mode but installs no shadow,
no valid flag, and no retention mask. -/
def powerStepIndep (W : Nat) (s : PowerState W) (i : PowerInput W) : PowerState W :=
  match s.mode, i.cmd with
  | .active, .save => { s with mode := .save }
  | _, _ => powerStep W s i

def powerCircuitIndep (W : Nat) :
    SeqCircuit (PowerState W) (PowerInput W) (XStateW W) where
  init := powerInit W
  next s i := powerStepIndep W s i
  out s := s.live

/-- The kill: the contract's multi-phase non-vacuity witness requires target
cell 0 to remain known `.one` after save -> off -> restore, which the mutant
save cannot provide. -/
theorem indep_save_without_shadow_fails_retained_target :
    (((powerCircuitIndep 2).eval
        (powerRetainedTargetStream (0 : Fin 2)) 4) 0).reg = .one := by
  simp [powerCircuitIndep, SeqCircuit.eval, SeqCircuit.run, powerStepIndep,
    powerStep, powerRetainedTargetStream, powerInit, powerRetained]

end SilicaMine.Spec.ScopedPowerRetained.Indep

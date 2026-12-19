/-
MUTANT (must be rejected): `powerStep`'s off branch inverts the retention
condition (taints retained cells and preserves non-retained cells) instead of
tainting non-retained cells.  On the frozen W = 2 multi-phase retained-target
stream the non-retained neighbor cell 1 is no longer lost `.x` at cycle 4, so
the contract's non-vacuity witness and sharpness separation fail.  Killed by
`power_scoped_nonvacuous`, `powerScoped_retained_run_invariant` and
`power_scoped_retained_latencyRefines`.
-/
import SilicaMine.Spec.ScopedPowerRetained

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant transition: the `save -> off` branch taints retained cells and
preserves non-retained cells. -/
def powerStepMut (W : Nat) (s : PowerState W) (i : PowerInput W) : PowerState W :=
  match s.mode, i.cmd with
  | .active, .run =>
      { s with live := xStepW s.live (powerToSkidInput i) }
  | .active, .save =>
      { s with
        mode := .save
        shadowValid := true
        retMask := i.keep
        shadow := fun j => (s.live j).reg }
  | .save, .off =>
      { s with
        mode := .off
        live := fun j =>
          if powerRetained s j then
            { reg := .x, underRst := false, muxX := false }
          else s.live j }
  | .off, .restore =>
      { s with
        mode := .restore
        live := fun j =>
          if powerRetained s j then
            { reg := s.shadow j, underRst := false, muxX := false }
          else s.live j }
  | .restore, .run =>
      { s with
        mode := .active
        live := xStepW s.live (powerToSkidInput i) }
  | _, _ => s

def powerCircuitMut (W : Nat) :
    SeqCircuit (PowerState W) (PowerInput W) (XStateW W) where
  init := powerInit W
  next s i := powerStepMut W s i
  out s := s.live

/-- The kill: the contract requires non-retained neighbor cell 1 to be `.x`
at cycle 4 on `powerRetainedTargetStream 0`, which the mutant misses. -/
theorem mutant_powerStep_off_no_taint_or_retained_inversion :
    (((powerCircuitMut 2).eval
        (powerRetainedTargetStream (0 : Fin 2)) 4) 1).reg = .x := by
  simp [powerCircuitMut, SeqCircuit.eval, SeqCircuit.run, powerStepMut,
    powerRetainedTargetStream, powerInit, powerRetained, xStepW, xStep,
    powerToSkidInput]

end SilicaMine.Spec.ScopedPowerRetained.Mutants

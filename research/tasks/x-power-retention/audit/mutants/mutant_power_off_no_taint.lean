/-
MUTANT (must be rejected): `powerStepMut` on save+off leaves `live` unchanged
instead of tainting non-retained cells to `.x` (removes the known -> `.x`
power-off transition).  Killed by `powerOff_taints_known_to_x`,
`powerLostStream_x_at_eval` and `powerRetention_nonvacuous`: starting from a
known live `.one` cell without a retention backup, the frozen contract
requires `.x` after the off step, which the mutant (keeping `.one`) cannot
produce.
-/
import SilicaMine.Spec.XPowerRetention

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant transition: save+off leaves live untouched (no known -> .x taint). -/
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
      { s with mode := .off }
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

/-- Concrete save-phase state over W = 2 with known live `.one`. -/
def mutSaveState : PowerState 2 where
  mode := .save
  shadowValid := false
  retMask := fun _ => false
  live := fun _ => { reg := .one, underRst := false, muxX := false }
  shadow := fun _ => .zero

/-- Concrete off command with known `.one` data. -/
def mutOffInput : PowerInput 2 where
  cmd := .off
  keep := fun _ => false
  din := fun _ => .one

/-- The kill: contract requires known `.one` -> `.x` on non-retained off. -/
theorem mutant_power_off_no_taint :
    ((powerStepMut 2 mutSaveState mutOffInput).live 0).reg = .x := by
  simp [powerStepMut, mutSaveState, mutOffInput]

end SilicaMine.Spec.Mutants

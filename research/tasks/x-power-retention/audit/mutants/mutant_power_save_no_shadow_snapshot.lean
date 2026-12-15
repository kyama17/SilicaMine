/-
MUTANT (must be rejected): `powerStepMut` on active+save leaves `shadow`
unchanged instead of snapshotting live registers into shadow, so restore later
reloads stale `.zero` instead of the saved `.one`.  Killed by
`powerSave_sets_retention_and_shadow` and `powerRetention_nonvacuous`:
after save from active with live `.one` and stale shadow `.zero`, the contract
requires `shadow = fun j => (s.live j).reg`, which the mutant violates.
-/
import SilicaMine.Spec.XPowerRetention

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant transition: active+save records mask/flag but omits shadow snapshot. -/
def powerStepMut (W : Nat) (s : PowerState W) (i : PowerInput W) : PowerState W :=
  match s.mode, i.cmd with
  | .active, .run =>
      { s with live := xStepW s.live (powerToSkidInput i) }
  | .active, .save =>
      { s with
        mode := .save
        shadowValid := true
        retMask := i.keep }
  | .save, .off =>
      { s with
        mode := .off
        live := fun j =>
          if powerRetained s j then s.live j
          else { reg := .x, underRst := false, muxX := false } }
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

/-- Concrete active state over W = 2: live `.one`, stale shadow `.zero`. -/
def mutActiveState : PowerState 2 where
  mode := .active
  shadowValid := false
  retMask := fun _ => false
  live := fun _ => { reg := .one, underRst := false, muxX := false }
  shadow := fun _ => .zero

/-- Concrete save command retaining every cell except cell 0. -/
def mutSaveInput : PowerInput 2 where
  cmd := .save
  keep := fun k => decide (k = 1)
  din := fun _ => .one

/-- The kill: save must snapshot live registers into shadow. -/
theorem mutant_power_save_no_shadow_snapshot :
    (powerStepMut 2 mutActiveState mutSaveInput).shadow =
      (fun j => (mutActiveState.live j).reg) := by
  simp [powerStepMut, mutActiveState, mutSaveInput]

end SilicaMine.Spec.Mutants

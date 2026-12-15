/-
MUTANT (must be rejected): `powerStepMut` on save+off ignores
`powerRetained` and taints every live cell to `.x`, dropping retained-neighbour
separation.  Killed by `powerOff_preserves_retained_neighbour` and
`powerRetention_nonvacuous`: a retained cell must be preserved cell-for-cell
at power-off, whereas the mutant sets the retained neighbour to `.x`.
-/
import SilicaMine.Spec.XPowerRetention

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant transition: save+off taints every live cell, retained or not. -/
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
        live := fun _ => { reg := .x, underRst := false, muxX := false } }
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

/-- Concrete save-phase state over W = 2 with both cells retained, live `.one`. -/
def mutRetainedState : PowerState 2 where
  mode := .save
  shadowValid := true
  retMask := fun _ => true
  live := fun _ => { reg := .one, underRst := false, muxX := false }
  shadow := fun _ => .one

/-- Concrete off command. -/
def mutOffInput : PowerInput 2 where
  cmd := .off
  keep := fun _ => false
  din := fun _ => .one

/-- The kill: a retained neighbour must stay `.one`, not be tainted. -/
theorem mutant_power_off_taints_retained :
    (powerStepMut 2 mutRetainedState mutOffInput).live 1 =
      mutRetainedState.live 1 := by
  simp [powerStepMut, mutRetainedState, mutOffInput]

end SilicaMine.Spec.Mutants

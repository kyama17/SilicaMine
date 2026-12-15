/-
INDEPENDENT MUTANT (Stage 4, authored from contract.json `nl_spec` /
`frozen_definitions` only; not copied from the implementer mutants): the
contract's `off + restore` branch must reload only retention-valid cells from
shadow and leave non-retained lost cells unchanged.  This mutant drops the
`powerRetained` guard on restore, reloading shadow into every cell.  On a
concrete off state with `shadowValid = true` and an all-false retention mask,
cell 0 is non-retained (lost), so the contract's `powerRestore_retained_only`
requires its live cell to remain unchanged (`.x`), whereas the mutant
overwrites it with the shadow `.one`.  The contract assertion below therefore
cannot elaborate.
-/
import SilicaMine.Spec.XPowerRetention

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant transition: `off + restore` reloads shadow into all cells,
ignoring `powerRetained`. -/
def powerStepMutRestoreAll (W : Nat) (s : PowerState W)
    (i : PowerInput W) : PowerState W :=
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
          if powerRetained s j then s.live j
          else { reg := .x, underRst := false, muxX := false } }
  | .off, .restore =>
      { s with
        mode := .restore
        live := fun j =>
          { reg := s.shadow j, underRst := false, muxX := false } }
  | .restore, .run =>
      { s with
        mode := .active
        live := xStepW s.live (powerToSkidInput i) }
  | _, _ => s

/-- Concrete off state at `W = 2`: shadow valid, no retained cells, both
live cells lost (`.x`), shadow `.one`. -/
def indepOffLostState : PowerState 2 where
  mode := .off
  shadowValid := true
  retMask := fun _ => false
  live := fun _ => { reg := .x, underRst := false, muxX := false }
  shadow := fun _ => .one

/-- Concrete restore command. -/
def indepRestoreInput : PowerInput 2 where
  cmd := .restore
  keep := fun _ => false
  din := fun _ => .one

/-- Contract kill: a lost non-retained cell must stay `.x` on restore, not
be reloaded from shadow `.one`. -/
theorem indep_restore_reloads_lost_kill :
    (powerStepMutRestoreAll 2 indepOffLostState indepRestoreInput).live 0 =
      indepOffLostState.live 0 := by
  simp [powerStepMutRestoreAll, indepOffLostState, indepRestoreInput]

end SilicaMine.Spec.Mutants

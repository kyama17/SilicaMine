/-
MUTANT (must be rejected): `PowerTargetInv` drops the target-shadow-known
disjunct (`s.shadow j = .zero ∨ s.shadow j = .one`).  The weakened invariant
is satisfied by a state in mode `.off` with stored shadow `.x`, yet a
`.restore` step reloads the retained target cell from that shadow and yields
`.x`, so the contract's target-live-known consequence no longer follows.  The
proof attempt closes the one-step/invariant step for save/off/restore branches
and fails.  Killed by `powerScoped_retained_run_invariant`,
`power_scoped_retained_latencyRefines` and `power_scoped_nonvacuous`.
-/
import SilicaMine.Spec.ScopedPowerRetained

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedPowerRetained.Mutants

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant invariant: target shadow known disjunct dropped. -/
def PowerTargetInvMut {W : Nat} (j : Fin W) (s : PowerState W) : Prop :=
  ((s.live j).reg = .zero ∨ (s.live j).reg = .one) ∧
  (s.live j).underRst = false ∧
  (s.live j).muxX = false ∧
  (s.shadowValid = true → s.retMask j = true) ∧
  (s.mode = .save → s.shadowValid = true)

/-- A concrete `.off` state satisfying the mutated invariant with `.x` stored
in the target shadow. -/
def powerTargetInvMutState : PowerState 1 where
  mode := .off
  shadowValid := true
  retMask := fun _ => true
  live := fun _ => { reg := .one, underRst := false, muxX := false }
  shadow := fun _ => .x

example : PowerTargetInvMut (0 : Fin 1) powerTargetInvMutState := by
  simp [PowerTargetInvMut, powerTargetInvMutState]

/-- The kill: after a `.restore` step from that mutated-invariant state the
target live cell is `.x`, not known. -/
theorem mutant_powerTargetInv_drops_shadow_known_or_retMask_implication :
    ((powerStep 1 powerTargetInvMutState
        { cmd := .restore, keep := fun _ => false, din := fun _ => .one }).live
          (0 : Fin 1)).reg = .zero ∨
      ((powerStep 1 powerTargetInvMutState
        { cmd := .restore, keep := fun _ => false, din := fun _ => .one }).live
          (0 : Fin 1)).reg = .one := by
  simp [powerStep, powerTargetInvMutState, powerRetained]

end SilicaMine.Spec.ScopedPowerRetained.Mutants

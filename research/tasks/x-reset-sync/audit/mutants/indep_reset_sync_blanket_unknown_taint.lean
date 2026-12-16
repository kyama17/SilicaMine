/-
MUTANT (must be rejected): independent Stage 4 mutant authored from
`contract.json` alone.  Misreading under test: on an unknown final release
stage (`.x`/`.z`) the contract requires a per-lane `mux4 .x (i.din j) .zero`
merge, so a target lane with `din j = .one` becomes `.x` while a distinct
clean neighbour lane `k` whose old value and `din k` are both `.zero` stays
known `.zero` (`resetSync_unknown_release_clean_neighbour`).  This mutant
instead blanket-taints every non-`.x` live lane to `.x` whenever the final
release stage is unknown, destroying the clean-neighbour preservation.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.XResetSync

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant live update: old `.x` still holds, known release still samples via
`xStep`, but any unknown release blanket-taints every live lane to `.x`. -/
def resetSyncLiveFromRelIndepBlanket {W S : Nat} (s : ResetSyncState W S)
    (i : ResetSyncInput W) (rel : FourState) : XStateW W :=
  fun j =>
    if (s.live j).reg = .x then
      { reg := .x, underRst := false, muxX := false }
    else
      match rel with
      | .zero => { reg := .zero, underRst := false, muxX := false }
      | .one => xStep (s.live j) (resetSyncToSkidInput i j)
      | _ => { reg := .x, underRst := false, muxX := false }

/-- Mutant transition using the blanket unknown-release live update. -/
def resetSyncStepIndepBlanket {W S : Nat} [NeZero S] (s : ResetSyncState W S)
    (i : ResetSyncInput W) : ResetSyncState W S :=
  if i.arstN = .zero then
    { recoveryPending := false
      released := false
      sync := fun _ => .zero
      live := resetSyncLiveFromRelIndepBlanket s i .zero }
  else if i.arstN = .one then
    if s.released then
      let stage0Next : FourState :=
        if s.recoveryPending then
          mux4 (if i.nearEdge then .x else .one) .one (s.sync 0)
        else .one
      { recoveryPending := false
        released := true
        sync := resetSyncShift stage0Next s.sync
        live := resetSyncLiveFromRelIndepBlanket s i (s.sync (resetSync_lastStage S)) }
    else
      { recoveryPending := true
        released := true
        sync := s.sync
        live := resetSyncLiveFromRelIndepBlanket s i .zero }
  else
    { recoveryPending := true
      released := true
      sync := resetSyncShift .x s.sync
      live := resetSyncLiveFromRelIndepBlanket s i .x }

/-- `W = 2`, `S = 2` unknown-release state: final stage `.x`, live lanes known
`.zero`. -/
def indepBlanketState : ResetSyncState 2 2 where
  recoveryPending := false
  released := true
  sync := fun k => if k.val = 1 then .x else .zero
  live := fun _ => { reg := .zero, underRst := false, muxX := false }

/-- Input with target lane 0 functional `.one` and clean neighbour lane 1
`.zero`. -/
def indepBlanketInput : ResetSyncInput 2 where
  arstN := .one
  nearEdge := false
  din := fun k => if k = (0 : Fin 2) then .one else .zero

/-- The kill: the contract requires the clean neighbour lane 1 to stay known
`.zero` under the unknown-release merge, while the blanket-taint mutant turns
it into `.x`. -/
theorem indep_reset_sync_blanket_unknown_taint :
    ((resetSyncStepIndepBlanket (W := 2) (S := 2)
      indepBlanketState indepBlanketInput).live 1).reg = .zero := by
  simp [resetSyncStepIndepBlanket, resetSyncLiveFromRelIndepBlanket,
    indepBlanketState, indepBlanketInput, resetSync_lastStage, mux4]

end SilicaMine.Spec.Mutants

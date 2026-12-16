/-
MUTANT (must be rejected): an unknown final release stage (`.x` / `.z`) is
mapped to the known release branch (`xStep` sampling `din`) instead of
merging the reset-held `.zero` branch with functional `din` via
`mux4 .x din .zero`.  Killed by `resetSync_unknown_release_taints_live` and
`resetSyncWindowStream_x_at_eval` / `resetSync_blocks_latencyRefines`: on a
known `.zero` live lane with functional `din = .one` and final release stage
`.x`, the contract requires `.x` while the mutant samples known `.one`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.XResetSync

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant live update: unknown release is optimistically sampled through
frozen `xStep` (like known release), dropping the reset/din merge. -/
def resetSyncLiveFromRelMut {W S : Nat} (s : ResetSyncState W S)
    (i : ResetSyncInput W) (rel : FourState) : XStateW W :=
  fun j =>
    if (s.live j).reg = .x then
      { reg := .x, underRst := false, muxX := false }
    else
      match rel with
      | .zero => { reg := .zero, underRst := false, muxX := false }
      | .one => xStep (s.live j) (resetSyncToSkidInput i j)
      | _ => xStep (s.live j) (resetSyncToSkidInput i j)

/-- Mutant transition using the optimistic unknown-release live update. -/
def resetSyncStepMut {W S : Nat} [NeZero S] (s : ResetSyncState W S)
    (i : ResetSyncInput W) : ResetSyncState W S :=
  if i.arstN = .zero then
    { recoveryPending := false
      released := false
      sync := fun _ => .zero
      live := resetSyncLiveFromRelMut s i .zero }
  else if i.arstN = .one then
    if s.released then
      let stage0Next : FourState :=
        if s.recoveryPending then
          mux4 (if i.nearEdge then .x else .one) .one (s.sync 0)
        else .one
      { recoveryPending := false
        released := true
        sync := resetSyncShift stage0Next s.sync
        live := resetSyncLiveFromRelMut s i (s.sync (resetSync_lastStage S)) }
    else
      { recoveryPending := true
        released := true
        sync := s.sync
        live := resetSyncLiveFromRelMut s i .zero }
  else
    { recoveryPending := true
      released := true
      sync := resetSyncShift .x s.sync
      live := resetSyncLiveFromRelMut s i .x }

/-- Contract-required unknown-release live taint on target lane `j` with old
live `.zero` and functional `din = .one`. -/
theorem mutant_reset_sync_unknown_release_optimistic_kill
    (W S : Nat) [NeZero W] [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W) (j : Fin W)
    (harst : i.arstN = .one) (hreleased : s.released = true)
    (hrel : s.sync (resetSync_lastStage S) = .x)
    (hold : (s.live j).reg = .zero) (hdin : i.din j = .one) :
    ((resetSyncStepMut s i).live j).reg = .x := by
  simp [resetSyncStepMut, harst, hreleased, hrel, resetSyncLiveFromRelMut,
    hold, hdin, xStep, resetSyncToSkidInput]

end SilicaMine.Spec.Mutants

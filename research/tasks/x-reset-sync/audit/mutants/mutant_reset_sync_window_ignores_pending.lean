/-
MUTANT (must be rejected): the pending-resolution branch drops the
`s.recoveryPending` guard and always merges
`mux4 (if i.nearEdge then .x else .one) .one (s.sync 0)` on a released tick,
so `nearEdge` alone taints stage 0 even when no recovery resolution is pending.
Killed by `resetSync_window_requires_pending`: with `recoveryPending = false`
and `nearEdge = true` the contract requires next stage 0 = known `.one`, while
the mutant yields `.x`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.XResetSync

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant transition: pending guard on the window merge is dropped. -/
def resetSyncStepMut {W S : Nat} [NeZero S] (s : ResetSyncState W S)
    (i : ResetSyncInput W) : ResetSyncState W S :=
  if i.arstN = .zero then
    { recoveryPending := false
      released := false
      sync := fun _ => .zero
      live := resetSyncLiveFromRel s i .zero }
  else if i.arstN = .one then
    if s.released then
      let stage0Next : FourState :=
        mux4 (if i.nearEdge then .x else .one) .one (s.sync 0)
      { recoveryPending := false
        released := true
        sync := resetSyncShift stage0Next s.sync
        live := resetSyncLiveFromRel s i (s.sync (resetSync_lastStage S)) }
    else
      { recoveryPending := true
        released := true
        sync := s.sync
        live := resetSyncLiveFromRel s i .zero }
  else
    { recoveryPending := true
      released := true
      sync := resetSyncShift .x s.sync
      live := resetSyncLiveFromRel s i .x }

/-- Contract-required pending dependence on a non-pending released state:
`nearEdge = true` must not taint stage 0, which stays known `.one`. -/
theorem mutant_reset_sync_window_ignores_pending_kill (W S : Nat) [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W)
    (harst : i.arstN = .one) (hreleased : s.released = true)
    (hpend : s.recoveryPending = false) (hwin : i.nearEdge = true)
    (h0 : s.sync 0 = .zero) :
    (resetSyncStepMut s i).sync 0 = .one := by
  simp [resetSyncStepMut, harst, hreleased, hpend, hwin, h0,
    resetSyncShift, mux4]

end SilicaMine.Spec.Mutants

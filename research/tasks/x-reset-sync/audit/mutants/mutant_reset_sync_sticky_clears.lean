/-
MUTANT (must be rejected): `resetSyncLiveFromRel` drops the old-register
`.x` hold branch, so an already-`.x` downstream live lane takes the reset
value `.zero` / sampled input instead of persisting.  Killed by
`reset_x_sticky_persistence`, `resetSync_x_unbounded_persistence`,
`resetSync_pending_separation`, `resetSyncWindowStream_x_at_eval` (at later
cycles) and `resetSync_blocks_latencyRefines`: on an asynchronous assertion
(`arstN = .zero`) an already-`.x` live lane must remain `.x`, while the
mutant overwrites it with known `.zero`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.XResetSync

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant live update: no old-`.x` hold; every lane is reassigned from `rel`. -/
def resetSyncLiveFromRelMut {W S : Nat} (s : ResetSyncState W S)
    (i : ResetSyncInput W) (rel : FourState) : XStateW W :=
  fun j =>
    match rel with
    | .zero => { reg := .zero, underRst := false, muxX := false }
    | .one => xStep (s.live j) (resetSyncToSkidInput i j)
    | _ =>
        { reg := mux4 .x (i.din j) .zero,
          underRst := false,
          muxX := false }

/-- Mutant transition using the non-sticky live update. -/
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

/-- Contract-required one-step `.x` persistence under asynchronous assertion:
an already-`.x` live lane must stay `.x` while flags and chain reset. -/
theorem mutant_reset_sync_sticky_clears_kill (W S : Nat) [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W) (j : Fin W)
    (harst : i.arstN = .zero) (hx : (s.live j).reg = .x) :
    ((resetSyncStepMut s i).live j).reg = .x := by
  simp [resetSyncStepMut, resetSyncLiveFromRelMut, harst, hx]

end SilicaMine.Spec.Mutants

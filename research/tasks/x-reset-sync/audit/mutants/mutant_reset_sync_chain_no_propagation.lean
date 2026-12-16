/-
MUTANT (must be rejected): the synchronizer shift inserts `stage0` at index 0
but overwrites every later stage with known `.zero`, discarding the previous
chain shift, so a stage-0 window `.x` never propagates to the final release
stage and downstream live is never tainted.  Killed by
`resetSyncWindowStream_x_at_eval`, `resetSync_x_unbounded_persistence`,
`resetSync_nonvacuous` and `resetSync_blocks_latencyRefines`: on a clean
release tick with `s.sync 0 = .x`, the contract requires next stage 1 = `.x`
(the old stage 0 shifts forward), while the mutant writes `.zero`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.XResetSync

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant shift: stage 0 only, all later stages overwritten with `.zero`. -/
def resetSyncShiftMut {S : Nat} (stage0 : FourState)
    (_sync : Fin S → FourState) : Fin S → FourState :=
  fun k => if k.val = 0 then stage0 else .zero

/-- Mutant transition using the non-propagating chain shift. -/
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
        if s.recoveryPending then
          mux4 (if i.nearEdge then .x else .one) .one (s.sync 0)
        else .one
      { recoveryPending := false
        released := true
        sync := resetSyncShiftMut stage0Next s.sync
        live := resetSyncLiveFromRel s i (s.sync (resetSync_lastStage S)) }
    else
      { recoveryPending := true
        released := true
        sync := s.sync
        live := resetSyncLiveFromRel s i .zero }
  else
    { recoveryPending := true
      released := true
      sync := resetSyncShiftMut .x s.sync
      live := resetSyncLiveFromRel s i .x }

/-- Concrete `W = 2`, `S = 2` state with stage 0 `.x` and clean stage 1. -/
def mutChainState : ResetSyncState 2 2 where
  recoveryPending := false
  released := true
  sync := fun k => if k.val = 0 then .x else .zero
  live := fun _ => { reg := .zero, underRst := false, muxX := false }

/-- Known clean release input. -/
def mutChainInput : ResetSyncInput 2 where
  arstN := .one
  nearEdge := false
  din := fun _ => .zero

/-- Contract-required chain propagation: on a clean release tick old stage 0
`.x` shifts to stage 1 (the final stage for `S = 2`). -/
theorem mutant_reset_sync_chain_no_propagation_kill :
    ((resetSyncStepMut (W := 2) (S := 2) mutChainState mutChainInput).sync 1) = .x := by
  simp [resetSyncStepMut, resetSyncShiftMut, mutChainState, mutChainInput,
    mux4]

end SilicaMine.Spec.Mutants

import SilicaMine.Spec.XResetSync

/-!
# Vacuity witnesses for `x-reset-sync` (issue #100)

Concrete `W = 2`, `S = 2` instantiations of the frozen reset-synchronizer
recovery/removal-boundary theorems.  The witness stream
`resetSyncWindowStream 0` has known `arstN` and known `din` at every cycle;
only the discrete cycle-2 `nearEdge` event is true.  Cycle 0 asserts reset,
cycle 1 clean-deasserts latching `recoveryPending`, cycle 2 resolves pending
with the window event and taints stage 0 to `.x`, the two-stage chain shifts
the unknown value to the final stage, and cycle 4 (`S + 2`) supplies known
`.one` at target lane 0 so the unknown final release stage merges
`.zero` / `.one` to `.x` at target lane 0 while clean neighbour lane 1
merges equal `.zero` / `.zero` and stays known `.zero`; cycle 5 (`S + 3`)
observes the taint with `recoveryPending = false`, `released = true`.

These are concrete instantiations, not replacements for the proofs.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-- Clean known live vector used by the leaf witnesses. -/
def vacResetCleanLive : XStateW 2 :=
  fun _ => { reg := .zero, underRst := false, muxX := false }

/-- Zero synchronizer chain for `S = 2`. -/
def vacResetZeroSync : Fin 2 → FourState := fun _ => .zero

/-- Pending release-resolution state (`released = true`, `recoveryPending =
true`) with a reset-active zero chain and clean known live lanes. -/
def vacResetPendingState : ResetSyncState 2 2 where
  recoveryPending := true
  released := true
  sync := vacResetZeroSync
  live := vacResetCleanLive

/-- Released state with no pending resolution and a reset-active zero chain. -/
def vacResetNoPendingState : ResetSyncState 2 2 where
  recoveryPending := false
  released := true
  sync := vacResetZeroSync
  live := vacResetCleanLive

/-- Input with known release `arstN = .one` and the discrete window event. -/
def vacResetWindowInput : ResetSyncInput 2 where
  arstN := .one
  nearEdge := true
  din := fun _ => .zero

/-- State whose final release stage is unknown `.x` while both live lanes are
known `.zero`. -/
def vacResetUnknownRelState : ResetSyncState 2 2 where
  recoveryPending := false
  released := true
  sync := fun k => if k.val = 1 then .x else .zero
  live := vacResetCleanLive

/-- Input with known `.one` at target lane 0 and known `.zero` at lane 1. -/
def vacResetUnknownRelInput : ResetSyncInput 2 where
  arstN := .one
  nearEdge := false
  din := fun k => if k = (0 : Fin 2) then .one else .zero

/-- State with an already-`.x` live lane 0 and non-reset chain/pending fields,
used to witness asynchronous assertion state separation. -/
def vacResetAssertState : ResetSyncState 2 2 where
  recoveryPending := true
  released := true
  sync := fun _ => .one
  live := fun k =>
    if k = (0 : Fin 2) then { reg := .x, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

/-- Known active-low assertion input. -/
def vacResetAssertInput : ResetSyncInput 2 where
  arstN := .zero
  nearEdge := false
  din := fun _ => .zero

/-- All-known clean release stream for fixed clean pipeline latency. -/
def vacResetCleanStream : Nat → ResetSyncInput 2 :=
  fun _ => { arstN := .one, nearEdge := false, din := fun _ => .zero }

/-! ## `W = 2`, `S = 2` non-vacuity witness from the frozen theorem -/

example : ∃ inp : Nat → ResetSyncInput 2,
      (((resetSyncCircuit 2 2).eval inp 5) 0).reg = .x ∧
      (((resetSyncCircuit 2 2).eval inp 5) 1).reg = .zero ∧
      ((resetSyncCircuit 2 2).run inp 5).recoveryPending = false ∧
      ((resetSyncCircuit 2 2).run inp 5).released = true ∧
      xTopObs 0 (resetSyncFreeStreamSpec 0 false inp 5) = 0 ∧
      xTopObs 0 ((resetSyncCircuit 2 2).eval inp 5) = 1 ∧
      xTopObs 1 ((resetSyncCircuit 2 2).eval inp 5) = 0 :=
  resetSync_nonvacuous

/-- Witness-stream target persistence at every evaluation cycle `5 + l`. -/
example (l : Nat) :
    (((resetSyncCircuit 2 2).eval
      (resetSyncWindowStream (W := 2) (S := 2) (0 : Fin 2)) (5 + l)) 0).reg = .x := by
  simpa using resetSyncWindowStream_x_at_eval (W := 2) (S := 2)
    (0 : Fin 2) l

/-- On the witness stream at cycle 5 the pending/released flags are known:
`recoveryPending = false`, `released = true`. -/
example :
    ((resetSyncCircuit 2 2).run
      (resetSyncWindowStream (W := 2) (S := 2) (0 : Fin 2)) 5).recoveryPending = false ∧
    ((resetSyncCircuit 2 2).run
      (resetSyncWindowStream (W := 2) (S := 2) (0 : Fin 2)) 5).released = true := by
  simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
    resetSyncWindowStream, resetSyncShift, resetSyncLiveFromRel, resetSync_lastStage, xStep, mux4]

/-- On the witness stream at cycle 5, clean neighbour lane 1 stays known
`.zero` while target lane 0 is `.x`. -/
example :
    (((resetSyncCircuit 2 2).eval
      (resetSyncWindowStream (W := 2) (S := 2) (0 : Fin 2)) 5) 0).reg = .x ∧
    (((resetSyncCircuit 2 2).eval
      (resetSyncWindowStream (W := 2) (S := 2) (0 : Fin 2)) 5) 1).reg = .zero ∧
    (((resetSyncCircuit 2 2).eval
      (resetSyncWindowStream (W := 2) (S := 2) (0 : Fin 2)) 5) 1).underRst = false ∧
    (((resetSyncCircuit 2 2).eval
      (resetSyncWindowStream (W := 2) (S := 2) (0 : Fin 2)) 5) 1).muxX = false := by
  simp [SeqCircuit.eval, SeqCircuit.run, resetSyncCircuit, resetSyncStep,
    resetSyncInit, resetSyncWindowStream, resetSyncShift, resetSyncLiveFromRel,
    resetSync_lastStage, xStep, mux4]

/-- Ideal observation is 0 at cycle 5 while circuit top observation is 1 at
target lane 0 (gap exactly 1). -/
example : xTopObs 0 (resetSyncFreeStreamSpec 0 false
      (resetSyncWindowStream (W := 2) (S := 2) (0 : Fin 2)) 5) = 0 ∧
    xTopObs 0 ((resetSyncCircuit 2 2).eval
      (resetSyncWindowStream (W := 2) (S := 2) (0 : Fin 2)) 5) = 1 := by
  constructor
  · simpa using resetSyncWindowStream_spec_zero 2 2 (0 : Fin 2)
  · apply xTopObs_reg_x_eq_one
    simpa using resetSyncWindowStream_x_at_eval (W := 2) (S := 2)
      (0 : Fin 2) 0

/-! ## Concrete new-transition leaves on non-vacuous `W = 2` states -/

/-- Pending release-resolution tick with the discrete window event taints stage
0 known `.zero` -> `.x` via the frozen `mux4` merge. -/
example :
    (resetSyncStep vacResetPendingState vacResetWindowInput).sync 0 = .x :=
  resetSync_window_taints_sync0 2 2 vacResetPendingState vacResetWindowInput
    rfl rfl rfl rfl (by simp [vacResetPendingState, vacResetZeroSync])

/-- `nearEdge` alone without a pending resolution does not taint stage 0: the
next stage-0 value is known release `.one`. -/
example :
    (resetSyncStep vacResetNoPendingState vacResetWindowInput).sync 0 = .one :=
  resetSync_window_requires_pending 2 2 vacResetNoPendingState vacResetWindowInput
    rfl rfl rfl rfl (by simp [vacResetNoPendingState, vacResetZeroSync])

/-- Unknown final release stage `.x` merges known `.zero` live target with
known `.one` functional data to taint lane 0 to `.x`. -/
example : ((resetSyncStep vacResetUnknownRelState vacResetUnknownRelInput).live 0).reg = .x :=
  resetSync_unknown_release_taints_live 2 2 vacResetUnknownRelState
    vacResetUnknownRelInput 0
    rfl rfl
    (by simp [vacResetUnknownRelState, resetSync_lastStage])
    (by simp [vacResetUnknownRelState, vacResetCleanLive])
    (by simp [vacResetUnknownRelInput])

/-- The same unknown-release merge preserves clean neighbour lane 1 at known
`.zero` while target lane 0 taints to `.x`. -/
example :
    ((resetSyncStep vacResetUnknownRelState vacResetUnknownRelInput).live 0).reg = .x ∧
    ((resetSyncStep vacResetUnknownRelState vacResetUnknownRelInput).live 1).reg = .zero :=
  resetSync_unknown_release_clean_neighbour 2 2 vacResetUnknownRelState
    vacResetUnknownRelInput 0 1
    rfl rfl
    (by simp [vacResetUnknownRelState, resetSync_lastStage])
    (by decide)
    (by simp [vacResetUnknownRelState, vacResetCleanLive])
    (by simp [vacResetUnknownRelInput])
    (by simp [vacResetUnknownRelState, vacResetCleanLive])
    (by simp [vacResetUnknownRelInput])

/-! ## State separation, clean release, and fixed release-pipeline latency -/

/-- Asynchronous assertion resets pending/released flags and all chain stages
to known reset values while already-`.x` live lane 0 stays `.x`. -/
example :
    (resetSyncStep vacResetAssertState vacResetAssertInput).recoveryPending = false ∧
    (resetSyncStep vacResetAssertState vacResetAssertInput).released = false ∧
    (∀ k : Fin 2, (resetSyncStep vacResetAssertState vacResetAssertInput).sync k = .zero) ∧
    ((resetSyncStep vacResetAssertState vacResetAssertInput).live 0).reg = .x :=
  resetSync_pending_separation 2 2 vacResetAssertState vacResetAssertInput 0
    rfl (by simp [vacResetAssertState])

/-- Fixed clean release-pipeline latency at `W = 2`, `S = 2`: last stage is
still reset-active `.zero` at cycle 2 and becomes known `.one` at cycle 3. -/
example :
    ((resetSyncCircuit 2 2).run vacResetCleanStream 2).sync
        (resetSync_lastStage 2) = .zero ∧
    ((resetSyncCircuit 2 2).run vacResetCleanStream 3).sync
        (resetSync_lastStage 2) = .one :=
  resetSync_release_pipeline_latency 2 2 vacResetCleanStream
    (fun _ => rfl) (fun _ => rfl)

/-- Clean release stream with known functional `din` keeps every live register
known `.zero` or `.one` at every cycle. -/
example (t : Nat) (j : Fin 2) :
    (((resetSyncCircuit 2 2).eval vacResetCleanStream t) j).reg = .zero ∨
    (((resetSyncCircuit 2 2).eval vacResetCleanStream t) j).reg = .one :=
  resetSync_clean_release_known 2 2 vacResetCleanStream
    (fun _ => rfl) (fun _ => rfl)
    (fun _ k => Or.inl rfl) t j

/-- Seed first lemma forall-input multi-cycle persistence instantiated at
`W = 2`, `S = 2`. -/
example (inp : Nat → ResetSyncInput 2) (t k : Nat) (j : Fin 2)
    (h : (((resetSyncCircuit 2 2).eval inp t) j).reg = .x) :
    (((resetSyncCircuit 2 2).eval inp (t + k)) j).reg = .x :=
  reset_x_sticky_persistence 2 2 inp t k j h

/-- Definitional transport certificate at `W = 2`. -/
example (inp : Nat → ResetSyncInput 2) (t : Nat) :
    resetSyncFreeStreamSpec 0 false inp t =
      xFreeStreamSpec 0 false (fun n => resetSyncToSkidInput (inp n)) t :=
  resetSyncFreeStreamSpec_apply 2 0 false inp t

/-- The headline blind spot instantiates at `W = 2`, `S = 2`, `ε = 1 / 2`,
shift 3. -/
example : ¬ LatencyRefines (xTopObs 0) (1 / 2 : ℝ) 3
    (resetSyncCircuit 2 2) (resetSyncFreeStreamSpec 0 false) :=
  resetSync_blocks_latencyRefines 2 2 0 3 (by norm_num)

end SilicaMine.Spec

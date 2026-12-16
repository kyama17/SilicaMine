/-
MUTANT (must be rejected): independent Stage 4 mutant authored from
`contract.json` alone.  Misreading under test: asynchronous reset assertion
(`arstN = .zero`) resets `recoveryPending`/`released` and drives live via
`rel = .zero`, but fails to clear the `S`-stage synchronizer chain `sync` to
known `.zero`.  The contract (`resetSync_pending_separation`) explicitly
requires every next sync stage to be `.zero` on assertion while an already
`.x` live lane remains `.x`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.XResetSync

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant transition: async assert keeps the old synchronizer chain instead
of resetting every stage to `.zero`. -/
def resetSyncStepIndepAssertKeepsChain {W S : Nat} [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W) : ResetSyncState W S :=
  if i.arstN = .zero then
    { recoveryPending := false
      released := false
      sync := s.sync
      live := resetSyncLiveFromRel s i .zero }
  else if i.arstN = .one then
    if s.released then
      let stage0Next : FourState :=
        if s.recoveryPending then
          mux4 (if i.nearEdge then .x else .one) .one (s.sync 0)
        else .one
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

/-- `W = 2`, `S = 2` state with stale non-reset `.one` chain stages and an
already-`.x` live target lane 0. -/
def indepAssertChainState : ResetSyncState 2 2 where
  recoveryPending := true
  released := true
  sync := fun _ => .one
  live := fun k =>
    if k = (0 : Fin 2) then { reg := .x, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

/-- Known active-low assertion input. -/
def indepAssertChainInput : ResetSyncInput 2 where
  arstN := .zero
  nearEdge := false
  din := fun _ => .zero

/-- The kill: the contract requires async assertion to reset every sync stage
to known `.zero` (and preserve live `.x`), while this mutant leaves stale
`.one` in the chain. -/
theorem indep_reset_sync_assert_keeps_chain :
    (resetSyncStepIndepAssertKeepsChain (W := 2) (S := 2)
      indepAssertChainState indepAssertChainInput).sync 0 = .zero ∧
    ((resetSyncStepIndepAssertKeepsChain (W := 2) (S := 2)
      indepAssertChainState indepAssertChainInput).live 0).reg = .x := by
  simp [resetSyncStepIndepAssertKeepsChain, indepAssertChainState,
    indepAssertChainInput, resetSyncLiveFromRel]

end SilicaMine.Spec.Mutants

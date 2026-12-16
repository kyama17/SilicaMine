import SilicaMine.Spec.XStickyLatency

/-!
# G2 skeleton for `x-reset-sync` (issue #100, async-assert / sync-deassert reset
synchronizer recovery/removal boundary × X)

Status: **G2 typecheck sketch only — no G3 proof exists yet.** The frozen
signatures from `contract.json` are reproduced verbatim with intentionally
open `by sorry` bodies. This file lives outside `SilicaMine/` in
`research/tasks/x-reset-sync/sketches/` so an open proof never pollutes the
production build; the closed module will be `SilicaMine.Spec.XResetSync`
(Stage 3).

Frozen imports reused verbatim (never redefined): `FourState`, `mux4`,
`SkidInput4` from `SilicaMine.Spec.XFreeRefinement` (via `XStickyLatency`);
`XState`, `xStep`, `xDet` from `StatefulXDetector`; `XStateW`, `SkidInput4W`,
`xStepW` from `StatefulXDetectorWidth`; `xTopObs`, `xFreeStreamSpec`,
`xTopObs_reg_x_eq_one` from `XStickyLatency` (#73); and
`SeqCircuit` / `LatencyRefines` / `StreamSpec` from `SilicaMine.Core`.

This is NOT a re-skin of #85 `x-reset-sticky` (single reset-seeded register
with a flag/reg split and no reset synchronizer pipeline), NOT a pointwise
frozen `xStepW` re-application, and NOT a #73/#90/#95/#96/#99 boundary rename.
The new module freezes an async-assert / sync-deassert reset-synchronizer
boundary state machine with independent state variables: the pending release
state `recoveryPending : Bool`, the release-seen marker `released : Bool`,
the N-stage four-state synchronizer chain `sync : Fin S → FourState`, and the
downstream data registers `live : XStateW W`.  A recovery/removal window event
at the pending stage-0 resolution merges the reset-active `.zero` branch and
the release `.one` branch via frozen `mux4` (known -> `.x` taint), the unknown
stage propagates through the chain, and an unknown final release stage merges
the reset-held `.zero` branch with functional `din` at the downstream `live`
registers via `mux4` (known -> `.x` taint on differing lanes, clean-neighbour
preservation).  Clean release has fixed pipeline latency `S + 1` cycles and
leaves all `live` lanes known; already-`.x` `live` lanes persist for every
input stream and every later cycle (`∀ inp t k`).  An explicit witness stream
`resetSyncWindowStream` (all `arstN`/`din` known; only the discrete resolution
cycle has `nearEdge = true`) yields a sub-unity `LatencyRefines` obstruction
against the frozen transported X-free ideal with observation gap exactly 1.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.Skeleton

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-! ## Inputs, state, and helper functions -/

/-- Inputs to the reset boundary: active-low asynchronous reset pin `arstN`
(`.zero` = assert, `.one` = release, `.x/.z` conservatively unknown), a
discrete recovery/removal window event on the pending release-resolution tick
(no analog slack/MTBF physics), and known functional data per downstream lane. -/
structure ResetSyncInput (W : Nat) where
  arstN : FourState
  nearEdge : Bool
  din : Fin W → FourState

/-- Reset-boundary state with independent state-variable groups: the pending
release flag `recoveryPending`, the release-seen marker `released`, the
N-stage four-state synchronizer chain `sync : Fin S → FourState`, and the
downstream data registers `live : XStateW W`. -/
structure ResetSyncState (W S : Nat) where
  recoveryPending : Bool
  released : Bool
  sync : Fin S → FourState
  live : XStateW W

/-- Last synchronizer stage index (`S - 1`) for positive stage count `S`. -/
def resetSync_lastStage (S : Nat) [NeZero S] : Fin S :=
  ⟨S - 1, by
    have h : 0 < S := Nat.pos_of_ne_zero (NeZero.ne S)
    omega⟩

/-- Shift a synchronizer chain by one stage, inserting `stage0` at index 0. -/
def resetSyncShift {S : Nat} (stage0 : FourState)
    (sync : Fin S → FourState) : Fin S → FourState :=
  fun k =>
    if hk : k.val = 0 then stage0
    else sync ⟨k.val - 1, by omega⟩

/-- Definitional transport of a reset-boundary input into the frozen width
input type, used only by the frozen X-free ideal spec transport. -/
def resetSyncToSkidInput {W : Nat} (i : ResetSyncInput W) : SkidInput4W W :=
  fun j => { inValid := .one, inData := i.din j, outReady := .one }

/-- Downstream live-register update parameterised by the final release-stage
value `rel`:
* an already-`.x` live lane is always held `.x` (absorbing X, no
  resolution-after-window claim);
* `rel = .zero` (reset held) writes the known reset value `.zero`;
* `rel = .one` (known release) samples the functional input via frozen `xStep`;
* `rel = .x`/`.z` (unknown release) merges reset-held `.zero` and functional
  `din` via `mux4 .x din .zero`, tainting only differing known lanes `.one`
  to `.x` and preserving clean equal `.zero` lanes. -/
def resetSyncLiveFromRel {W S : Nat} (s : ResetSyncState W S)
    (i : ResetSyncInput W) (rel : FourState) : XStateW W :=
  fun j =>
    if (s.live j).reg = .x then
      { reg := .x, underRst := false, muxX := false }
    else
      match rel with
      | .zero => { reg := .zero, underRst := false, muxX := false }
      | .one => xStep (s.live j) (resetSyncToSkidInput i j)
      | _ =>
          { reg := mux4 .x (i.din j) .zero,
            underRst := false,
            muxX := false }

/-- Async-assert / sync-deassert reset-synchronizer boundary transition.

* `arstN = .zero` (asynchronous assert): the whole chain and pending/released
  state are immediately reset to known reset-active values; an already-`.x`
  live lane stays `.x`, a known live lane takes the reset value `.zero`.
* `arstN = .one` (release):
  * first release tick (`released = false`): latch `released = true` and
    `recoveryPending = true`, holding the reset-active chain and reset-held
    live values;
  * next tick (`released = true`): resolve the pending stage-0 value.  When
    `recoveryPending` is true, the reset-active `.zero` branch and release
    `.one` branch are merged via frozen `mux4` with select `.x` when
    `nearEdge` and `.one` otherwise, so a recovery/removal window event yields
    known -> `.x` at stage 0 (while `nearEdge` without pending does not).
    Otherwise stage 0 samples the known release `.one`.  The chain shifts one
    stage and `recoveryPending` clears to `false`; downstream `live` updates
    from the previous final stage `s.sync last` via `resetSyncLiveFromRel`.
* `arstN` unknown (`.x`/`.z`): conservative release-chain taint with `.x` into
  stage 0, pending set, and `.x` release merge at `live`; already-`.x` live
  lanes remain `.x`. -/
def resetSyncStep {W S : Nat} [NeZero S] (s : ResetSyncState W S)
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

/-- Initial reset-boundary state: asserted reset, no pending release, every
synchronizer stage known `.zero`, every downstream live lane known `.zero`. -/
def resetSyncInit (W S : Nat) : ResetSyncState W S where
  recoveryPending := false
  released := false
  sync := fun _ => .zero
  live := fun _ => { reg := .zero, underRst := false, muxX := false }

/-- The reset-synchronizer sequential circuit; the observed output is the
downstream live data register vector (`out s := s.live`), compatible with
frozen `xTopObs`. -/
def resetSyncCircuit (W S : Nat) [NeZero S] :
    SeqCircuit (ResetSyncState W S) (ResetSyncInput W) (XStateW W) where
  init := resetSyncInit W S
  next := fun s i => resetSyncStep s i
  out := fun s => s.live

/-- Frozen X-free ideal transported along `resetSyncToSkidInput`; never a
redefinition or weakening of `xFreeStreamSpec`. -/
def resetSyncFreeStreamSpec {W : Nat} (j : Fin W) (d : Bool) :
    StreamSpec (ResetSyncInput W) (XStateW W) :=
  fun inp t => xFreeStreamSpec j d (fun n => resetSyncToSkidInput (inp n)) t

/-- Explicit witness stream for target lane `j` with `S` stages:
* cycle 0: assert reset (`arstN = .zero`, `nearEdge = false`, all `din = .zero`);
* cycle 1: clean deassert (`arstN = .one`, `nearEdge = false`, all `din = .zero`)
  latching `recoveryPending = true` while the chain holds reset-active values;
* cycle 2: pending resolution tick with the recovery/removal window event
  (`arstN = .one`, `nearEdge = true`, all `din = .zero`), producing known ->
  `.x` at stage 0 via the `mux4` merge while all other stages remain `.zero`;
* cycles `3 ≤ n ≠ S + 2`: clean release (`arstN = .one`, `nearEdge = false`,
  all `din = .zero`), shifting the unknown stage through the chain;
* cycle `n = S + 2`: clean release with `arstN = .one`, `nearEdge = false`,
  `din j = .one` and other `din = .zero`; at this tick the previous final stage
  is `.x`, so the downstream merge taints only target lane `j` to `.x` while
  every clean neighbour sees equal `.zero` branches and stays `.zero`;
* all later cycles are clean release with all `din = .zero`; the target lane
  remains `.x` and clean neighbours remain `.zero`. -/
def resetSyncWindowStream {W S : Nat} (j : Fin W) : Nat → ResetSyncInput W :=
  fun n =>
    if n = 0 then
      { arstN := .zero, nearEdge := false, din := fun _ => .zero }
    else if n = 1 then
      { arstN := .one, nearEdge := false, din := fun _ => .zero }
    else if n = 2 then
      { arstN := .one, nearEdge := true, din := fun _ => .zero }
    else if n = S + 2 then
      { arstN := .one, nearEdge := false,
        din := fun k => if k = j then .one else .zero }
    else
      { arstN := .one, nearEdge := false, din := fun _ => .zero }

/-! ## Frozen theorem signatures (bodies open at Stage 2) -/

-- L1: recovery/removal window stage-0 taint and pending dependence ----------

/-- A pending release-resolution tick with the discrete recovery/removal
window event merges the reset-active `.zero` stage-0 branch and the release
`.one` branch via frozen `mux4`, tainting stage 0 known -> `.x`. -/
theorem resetSync_window_taints_sync0 (W S : Nat) [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W)
    (harst : i.arstN = .one) (hreleased : s.released = true)
    (hpend : s.recoveryPending = true) (hwin : i.nearEdge = true)
    (h0 : s.sync 0 = .zero) :
    (resetSyncStep s i).sync 0 = .x := by
  sorry

/-- `nearEdge` alone does not taint stage 0: when no release resolution is
pending (`recoveryPending = false`), the step takes the known release branch
`.one` even if `nearEdge = true`. -/
theorem resetSync_window_requires_pending (W S : Nat) [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W)
    (harst : i.arstN = .one) (hreleased : s.released = true)
    (hpend : s.recoveryPending = false) (hwin : i.nearEdge = true)
    (h0 : s.sync 0 = .zero) :
    (resetSyncStep s i).sync 0 = .one := by
  sorry

-- L2: unknown release downstream taint and clean-neighbour separation -------

/-- An unknown final release stage (`.x`) merges the reset-held `.zero` branch
and the sampled functional `din = .one` branch at a known `.zero` live lane via
frozen `mux4`, producing a known -> `.x` transition absent from frozen
absorbing `xStep`/`xStepW`. -/
theorem resetSync_unknown_release_taints_live (W S : Nat) [NeZero W] [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W) (j : Fin W)
    (harst : i.arstN = .one) (hreleased : s.released = true)
    (hrel : s.sync (resetSync_lastStage S) = .x)
    (hold : (s.live j).reg = .zero) (hdin : i.din j = .one) :
    ((resetSyncStep s i).live j).reg = .x := by
  sorry

/-- On the same unknown-release merge, a distinct clean neighbour lane whose
old value and functional input both equal the reset-held `.zero` stays known
`.zero` (target / clean-neighbour separation, no blanket taint). -/
theorem resetSync_unknown_release_clean_neighbour (W S : Nat) [NeZero W] [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W) (j k : Fin W)
    (harst : i.arstN = .one) (hreleased : s.released = true)
    (hrel : s.sync (resetSync_lastStage S) = .x)
    (hjk : j ≠ k)
    (hjold : (s.live j).reg = .zero) (hjnew : i.din j = .one)
    (hkold : (s.live k).reg = .zero) (hknew : i.din k = .zero) :
    ((resetSyncStep s i).live j).reg = .x ∧
    ((resetSyncStep s i).live k).reg = .zero := by
  sorry

-- L3: state separation, clean release, and fixed release-pipeline latency ----

/-- Pending/chain/live state separation: asynchronous assertion resets
`recoveryPending` to `false`, `released` to `false`, and every synchronizer
stage to known `.zero` while an already-`.x` downstream live lane remains `.x`. -/
theorem resetSync_pending_separation (W S : Nat) [NeZero W] [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W) (j : Fin W)
    (hassert : i.arstN = .zero)
    (hx : (s.live j).reg = .x) :
    (resetSyncStep s i).recoveryPending = false ∧
    (resetSyncStep s i).released = false ∧
    (∀ k : Fin S, (resetSyncStep s i).sync k = .zero) ∧
    ((resetSyncStep s i).live j).reg = .x := by
  sorry

/-- A clean release stream (`arstN = .one`, `nearEdge = false`, known
functional `din`) never taints downstream live lanes: every live register is
known `.zero` or `.one` at every cycle. -/
theorem resetSync_clean_release_known (W S : Nat) [NeZero W] [NeZero S]
    (inp : Nat → ResetSyncInput W)
    (hrel : ∀ t, (inp t).arstN = .one)
    (hclean : ∀ t, (inp t).nearEdge = false)
    (hdin : ∀ t j, (inp t).din j = .zero ∨ (inp t).din j = .one) :
    ∀ t j, (((resetSyncCircuit W S).eval inp t) j).reg = .zero ∨
           (((resetSyncCircuit W S).eval inp t) j).reg = .one := by
  sorry

/-- Fixed clean release-pipeline latency: starting from the asserted initial
state, the last synchronizer stage is still reset-active `.zero` at cycle `S`
and becomes known release `.one` at cycle `S + 1` on any clean release stream,
independently of `din`. -/
theorem resetSync_release_pipeline_latency (W S : Nat) [NeZero S]
    (inp : Nat → ResetSyncInput W)
    (hrel : ∀ t, (inp t).arstN = .one)
    (hclean : ∀ t, (inp t).nearEdge = false) :
    ((resetSyncCircuit W S).run inp S).sync (resetSync_lastStage S) = .zero ∧
    ((resetSyncCircuit W S).run inp (S + 1)).sync (resetSync_lastStage S) = .one := by
  sorry

-- L4: seed first lemma — forall-input multi-cycle X persistence -------------

/-- **Seed first lemma `reset_x_sticky_persistence`.**  Once a downstream live
lane `j` holds `.x` at any cycle of any run of the reset-synchronizer circuit,
it still holds `.x` for every input stream and every `k` cycles later.  Proved
via the new reset-boundary one-step hold across async-assert, first-release,
pending-resolution/window, normal-release and unknown-release branches and
induction on `k`, not by pointwise frozen `xStepW` re-application. -/
theorem reset_x_sticky_persistence (W S : Nat) [NeZero W] [NeZero S]
    (inp : Nat → ResetSyncInput W) (t k : Nat) (j : Fin W)
    (h : (((resetSyncCircuit W S).eval inp t) j).reg = .x) :
    (((resetSyncCircuit W S).eval inp (t + k)) j).reg = .x := by
  sorry

-- L5: unbounded persistence contrast ----------------------------------------

/-- For every bound `B` there is an input stream and a cycle beyond `B` at
which the target live lane `j` is still `.x` (at evaluation cycle `S + 3 + k`). -/
theorem resetSync_x_unbounded_persistence (W S : Nat) [NeZero W] [NeZero S]
    (j : Fin W) (B : Nat) :
    ∃ (inp : Nat → ResetSyncInput W) (k : Nat), B < k ∧
      (((resetSyncCircuit W S).eval inp (S + 3 + k)) j).reg = .x := by
  sorry

-- L6: witness stream persistence, ideal-spec companion, and transport ------

/-- On the explicit witness stream `resetSyncWindowStream j`, target live lane
`j` is `.x` at every evaluation cycle `S + 3 + l` (engineered by the cycle-2
pending recovery/removal window event, propagated through the `S`-stage chain,
and tainting only target lane `j` at cycle `S + 2` via the unknown-release
merge). -/
theorem resetSyncWindowStream_x_at_eval (W S : Nat) [NeZero W] [NeZero S]
    (j : Fin W) (l : Nat) :
    (((resetSyncCircuit W S).eval
        (resetSyncWindowStream (W := W) (S := S) j) (S + 3 + l)) j).reg = .x := by
  sorry

/-- The frozen transported X-free ideal observes a known bit (observation 0)
at lane `j` at cycle `S + 3` on the witness stream. -/
theorem resetSyncWindowStream_spec_zero (W S : Nat) (j : Fin W) :
    xTopObs j (resetSyncFreeStreamSpec j false
      (resetSyncWindowStream (W := W) (S := S) j) (S + 3)) = 0 := by
  sorry

/-- `resetSyncFreeStreamSpec` is the definitional transport of frozen
`xFreeStreamSpec` along `resetSyncToSkidInput` (never a redefinition). -/
theorem resetSyncFreeStreamSpec_apply (W : Nat) (j : Fin W) (d : Bool)
    (inp : Nat → ResetSyncInput W) (t : Nat) :
    resetSyncFreeStreamSpec j d inp t =
      xFreeStreamSpec j d (fun n => resetSyncToSkidInput (inp n)) t := by
  sorry

-- L7: W = 2 vacuity / non-vacuity witness -----------------------------------

/-- G4/F2 witness at `W = 2`, `S = 2`: on `resetSyncWindowStream 0`, target
live lane 0 is `.x` at cycle 5; neighbour lane 1 is `.zero`; the pending and
released state is known (`recoveryPending = false`, `released = true`); the
ideal observes 0 while circuit top observations are 1 at target lane 0 and 0
at clean neighbour lane 1. -/
theorem resetSync_nonvacuous :
    ∃ inp : Nat → ResetSyncInput 2,
      (((resetSyncCircuit 2 2).eval inp 5) 0).reg = .x ∧
      (((resetSyncCircuit 2 2).eval inp 5) 1).reg = .zero ∧
      ((resetSyncCircuit 2 2).run inp 5).recoveryPending = false ∧
      ((resetSyncCircuit 2 2).run inp 5).released = true ∧
      xTopObs 0 (resetSyncFreeStreamSpec 0 false inp 5) = 0 ∧
      xTopObs 0 ((resetSyncCircuit 2 2).eval inp 5) = 1 ∧
      xTopObs 1 ((resetSyncCircuit 2 2).eval inp 5) = 0 := by
  sorry

-- L8: headline latency obstruction ------------------------------------------

/-- **Reset-boundary blind spot.**  For every positive width `W >= 1`, positive
stage count `S >= 1`, target live lane `j`, shift `l` and `ε < 1`,
`LatencyRefines` fails against the frozen transported X-free ideal: on the
explicit witness stream `resetSyncWindowStream j` the circuit observes 1 at
`S + 3 + l` while the ideal observes 0 at cycle `S + 3`, so the gap is exactly
1 and `1 <= ε` contradicts `hε`. -/
theorem resetSync_blocks_latencyRefines (W S : Nat) [NeZero W] [NeZero S]
    (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs j) ε l (resetSyncCircuit W S)
      (resetSyncFreeStreamSpec j false) := by
  sorry

end SilicaMine.Spec.Skeleton

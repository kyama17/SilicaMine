import SilicaMine.Spec.XStickyLatency

/-!
# Async-assert / sync-deassert reset-synchronizer recovery/removal boundary × X
(`x-reset-sync`, issue #100)

Additive artifact extension of the frozen stateful X carrier and the frozen
#73 latency blind-spot module.  A new async-assert / sync-deassert
reset-synchronizer boundary finite-state machine separates independent state
variables: the pending release flag `recoveryPending`, the release-seen marker
`released`, the `S`-stage four-state synchronizer chain `sync`, and the
downstream data registers `live : XStateW W`.

On a pending release-resolution tick with the discrete recovery/removal window
event `nearEdge = true`, the reset-active `.zero` stage-0 branch and the
release `.one` branch are merged via frozen `mux4`, generating known -> `.x`
taint at stage 0 (while `nearEdge` without a pending release does not taint).
The unknown stage propagates through the chain, and an unknown final release
stage merges the reset-held `.zero` branch with functional `din` at the
downstream `live` registers via restrained `mux4 .x din .zero` (differing
known lanes taint to `.x`, equal clean `.zero` neighbours stay known).
Asynchronous assertion immediately resets the pending/released flags and all
chain stages to known reset values while an already-`.x` live lane remains
`.x`, so the state groups are separated.  Clean release keeps every live lane
known and has fixed pipeline latency `S + 1` cycles at the last stage.

Once a downstream live lane is `.x`, it persists for every input stream and
every later cycle (`forall inp t k`) via the internal reset-boundary one-step
hold across assert/first-release/pending-window/normal-release/unknown-release
branches, not by pointwise frozen `xStepW` re-application.  On the explicit
witness stream `resetSyncWindowStream j` (all `arstN` and `din` known; only the
discrete cycle-2 `nearEdge` event is true), the circuit observes 1 at `S + 3 + l`
while the frozen transported X-free ideal observes 0 at cycle `S + 3`, a gap of
exactly 1 blocking every sub-unity `LatencyRefines` claim.

`xTopObs`, `xFreeStreamSpec` and `xTopObs_reg_x_eq_one` are frozen #73
declarations imported verbatim and never redefined; `resetSyncFreeStreamSpec`
is only the definitional transport along `resetSyncToSkidInput` (`rfl`).  No
frozen definition or theorem is edited, weakened or restated.  This is a
REFORMALIZATION / artifact-library extension, not a mathematical novelty
claim, not a #85 single-register re-skin, and makes no resolution-after-window,
analog recovery/removal slack/MTBF physics, real RTL, fairness/liveness or full
Verilog X semantics claim.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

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


/-! ## Internal helper lemmas -/

private theorem resetSync_liveFromRel_known {W S : Nat}
    (s : ResetSyncState W S) (i : ResetSyncInput W) (rel : FourState) (j : Fin W)
    (hrel : rel = .zero ∨ rel = .one)
    (hold : (s.live j).reg = .zero ∨ (s.live j).reg = .one)
    (hdin : i.din j = .zero ∨ i.din j = .one) :
    (resetSyncLiveFromRel s i rel j).reg = .zero ∨
    (resetSyncLiveFromRel s i rel j).reg = .one := by
  rcases hold with h0 | h1
  · rcases hrel with hr | hr
    · rcases hdin with hd | hd <;> simp [resetSyncLiveFromRel, hr, h0, hd]
    · rcases hdin with hd | hd <;> simp [resetSyncLiveFromRel, hr, h0, hd, xStep, resetSyncToSkidInput]
  · rcases hrel with hr | hr
    · rcases hdin with hd | hd <;> simp [resetSyncLiveFromRel, hr, h1, hd]
    · rcases hdin with hd | hd <;> simp [resetSyncLiveFromRel, hr, h1, hd, xStep, resetSyncToSkidInput]

private theorem resetSync_liveFromRel_x_hold {W S : Nat}
    (s : ResetSyncState W S) (i : ResetSyncInput W) (rel : FourState) (j : Fin W)
    (h : (s.live j).reg = .x) :
    (resetSyncLiveFromRel s i rel j).reg = .x := by
  simp [resetSyncLiveFromRel, h]

private theorem resetSync_step_live_x_hold {W S : Nat} [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W) (j : Fin W)
    (h : (s.live j).reg = .x) :
    ((resetSyncStep s i).live j).reg = .x := by
  by_cases h0 : i.arstN = .zero
  · simp [resetSyncStep, h0, resetSyncLiveFromRel, h]
  · by_cases h1 : i.arstN = .one
    · by_cases hs : s.released = true
      · simp [resetSyncStep, h0, h1, hs, resetSyncLiveFromRel, h]
      · simp [resetSyncStep, h0, h1, hs, resetSyncLiveFromRel, h]
    · simp [resetSyncStep, h0, h1, resetSyncLiveFromRel, h]

private theorem resetSync_clean_step_known (W S : Nat) [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W)
    (harst : i.arstN = .one) (hclean : i.nearEdge = false)
    (hdin : ∀ j, i.din j = .zero ∨ i.din j = .one)
    (hsync : ∀ k : Fin S, s.sync k = .zero ∨ s.sync k = .one)
    (hlive : ∀ j : Fin W, (s.live j).reg = .zero ∨ (s.live j).reg = .one) :
    (∀ k : Fin S, (resetSyncStep s i).sync k = .zero ∨
      (resetSyncStep s i).sync k = .one) ∧
    (∀ j : Fin W, ((resetSyncStep s i).live j).reg = .zero ∨
      ((resetSyncStep s i).live j).reg = .one) := by
  have hstage0 : (if s.recoveryPending then
        mux4 (if i.nearEdge then .x else .one) .one (s.sync 0)
      else .one) = .one := by
    cases s.recoveryPending
    · rfl
    · simp [hclean, mux4]
  by_cases hrel : s.released = true
  · constructor
    · intro k
      rw [show (resetSyncStep s i).sync k =
          resetSyncShift (if s.recoveryPending then
            mux4 (if i.nearEdge then .x else .one) .one (s.sync 0)
          else .one) s.sync k by
        simp [resetSyncStep, harst, hrel]]
      rw [hstage0]
      unfold resetSyncShift
      by_cases hk : k.val = 0
      · simp [hk]
      · simp only [hk, ↓reduceDIte]
        exact hsync ⟨k.val - 1, by omega⟩
    · intro j
      rw [show ((resetSyncStep s i).live j).reg =
          (resetSyncLiveFromRel s i (s.sync (resetSync_lastStage S)) j).reg by
        simp [resetSyncStep, harst, hrel]]
      exact resetSync_liveFromRel_known s i _ j
        (hsync (resetSync_lastStage S)) (hlive j) (hdin j)
  · constructor
    · intro k
      rw [show (resetSyncStep s i).sync k = s.sync k by
        simp [resetSyncStep, harst, hrel]]
      exact hsync k
    · intro j
      rw [show ((resetSyncStep s i).live j).reg =
          (resetSyncLiveFromRel s i .zero j).reg by
        simp [resetSyncStep, harst, hrel]]
      exact resetSync_liveFromRel_known s i .zero j
        (Or.inl rfl) (hlive j) (hdin j)

private theorem resetSync_clean_release_run_sync (W S : Nat) [NeZero S]
    (inp : Nat → ResetSyncInput W)
    (hrel : ∀ t, (inp t).arstN = .one)
    (hclean : ∀ t, (inp t).nearEdge = false) :
    ∀ n : Nat, 1 ≤ n →
      ((resetSyncCircuit W S).run inp n).released = true ∧
      (n = 1 → ((resetSyncCircuit W S).run inp n).recoveryPending = true) ∧
      (∀ k : Fin S, ((resetSyncCircuit W S).run inp n).sync k =
        if k.val < n - 1 then .one else .zero) := by
  intro n
  induction n with
  | zero =>
      intro h
      omega
  | succ n ih =>
      intro hn
      by_cases hn0 : n = 0
      · subst hn0
        constructor
        · simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit, hrel 0]
        constructor
        · intro _
          simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit, hrel 0]
        · intro k
          simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit, hrel 0]
      · have hn1 : 1 ≤ n := by omega
        rcases ih hn1 with ⟨hreln, hpends, hsyncn⟩
        let s := (resetSyncCircuit W S).run inp n
        have hsrel : s.released = true := hreln
        have hi : (inp n).arstN = .one := hrel n
        have hic : (inp n).nearEdge = false := hclean n
        have hstage0 : (if s.recoveryPending then
              mux4 (if (inp n).nearEdge then .x else .one) .one (s.sync 0)
            else .one) = .one := by
          cases s.recoveryPending
          · rfl
          · simp [hic, mux4]
        constructor
        · show (resetSyncStep s (inp n)).released = true
          simp [resetSyncStep, hi, hsrel]
        constructor
        · intro h1
          omega
        · intro k
          have hrun : (resetSyncCircuit W S).run inp (n + 1) =
              resetSyncStep s (inp n) := rfl
          rw [hrun]
          have hstep_sync : (resetSyncStep s (inp n)).sync k =
              resetSyncShift (if s.recoveryPending then
                mux4 (if (inp n).nearEdge then .x else .one) .one (s.sync 0)
              else .one) s.sync k := by
            simp [resetSyncStep, hi, hsrel]
          rw [hstep_sync, hstage0]
          have hsub : n + 1 - 1 = n := by omega
          rw [hsub]
          unfold resetSyncShift
          by_cases hk : k.val = 0
          · have h0n : 0 < n := by omega
            simp [hk, h0n]
          · simp only [hk, ↓reduceDIte]
            have hpred : k.val - 1 < n - 1 ↔ k.val < n := by omega
            have hs := hsyncn ⟨k.val - 1, by omega⟩
            dsimp only [s] at hs ⊢
            simp only [hs, hpred]
private theorem resetSyncWindowStream_run1 (W S : Nat) [NeZero S] (j : Fin W) :
    let inp := resetSyncWindowStream (W := W) (S := S) j
    let s := (resetSyncCircuit W S).run inp 1
    s.recoveryPending = false ∧ s.released = false ∧
    (∀ k : Fin S, s.sync k = .zero) ∧
    (∀ k : Fin W, (s.live k).reg = .zero) := by
  dsimp only
  constructor
  · simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream]
  constructor
  · simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream]
  constructor
  · intro k
    simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream]
  · intro k
    simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream, resetSyncLiveFromRel]

private theorem resetSyncWindowStream_run2 (W S : Nat) [NeZero S] (j : Fin W) :
    let inp := resetSyncWindowStream (W := W) (S := S) j
    let s := (resetSyncCircuit W S).run inp 2
    s.recoveryPending = true ∧ s.released = true ∧
    (∀ k : Fin S, s.sync k = .zero) ∧
    (∀ k : Fin W, (s.live k).reg = .zero) := by
  dsimp only
  constructor
  · simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream]
  constructor
  · simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream]
  constructor
  · intro k
    simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream]
  · intro k
    simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream, resetSyncLiveFromRel]

private theorem resetSyncWindowStream_run3 (W S : Nat) [NeZero S] (j : Fin W) :
    let inp := resetSyncWindowStream (W := W) (S := S) j
    let s := (resetSyncCircuit W S).run inp 3
    s.recoveryPending = false ∧ s.released = true ∧
    s.sync 0 = .x ∧
    (∀ k : Fin S, k.val ≠ 0 → s.sync k = .zero) ∧
    (∀ k : Fin W, (s.live k).reg = .zero) := by
  dsimp only
  constructor
  · simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream, mux4]
  constructor
  · simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream, mux4]
  constructor
  · simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream, resetSyncShift, mux4]
  constructor
  · intro k hk
    simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream, resetSyncShift, mux4, hk]
  · intro k
    simp [SeqCircuit.run, resetSyncCircuit, resetSyncStep, resetSyncInit,
      resetSyncWindowStream, resetSyncLiveFromRel, mux4]

private theorem resetSyncWindowStream_clean_of_ne (W S : Nat) (j : Fin W) (n : Nat)
    (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) (hsp : n ≠ S + 2) :
    resetSyncWindowStream (W := W) (S := S) j n =
      { arstN := .one, nearEdge := false, din := fun _ => .zero } := by
  simp [resetSyncWindowStream, h0, h1, h2, hsp]

private theorem resetSync_trace_step (W S : Nat) [NeZero S] (j : Fin W)
    (s : ResetSyncState W S) (i : ResetSyncInput W) (r : Nat)
    (hr : r + 1 < S)
    (hpend : s.recoveryPending = false) (hrel : s.released = true)
    (hi : i.arstN = .one) (hic : i.nearEdge = false)
    (hdin : ∀ k : Fin W, i.din k = .zero)
    (hx : s.sync ⟨r, by omega⟩ = .x)
    (hbelow : ∀ k : Fin S, k.val < r → s.sync k = .one)
    (habove : ∀ k : Fin S, r < k.val → s.sync k = .zero)
    (hlive : ∀ k : Fin W, (s.live k).reg = .zero) :
    (resetSyncStep s i).recoveryPending = false ∧
    (resetSyncStep s i).released = true ∧
    (resetSyncStep s i).sync ⟨r + 1, hr⟩ = .x ∧
    (∀ k : Fin S, k.val < r + 1 → (resetSyncStep s i).sync k = .one) ∧
    (∀ k : Fin S, r + 1 < k.val → (resetSyncStep s i).sync k = .zero) ∧
    (∀ k : Fin W, ((resetSyncStep s i).live k).reg = .zero) := by
  have hlast : s.sync (resetSync_lastStage S) = .zero := by
    apply habove
    simp [resetSync_lastStage]
    omega
  constructor
  · simp [resetSyncStep, hi, hrel, hpend]
  constructor
  · simp [resetSyncStep, hi, hrel, hpend]
  constructor
  · have hpred : (⟨r + 1 - 1, by omega⟩ : Fin S) = ⟨r, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    have hx' : s.sync ⟨r + 1 - 1, by omega⟩ = .x := by
      rw [hpred]
      exact hx
    simpa [resetSyncStep, hi, hrel, hpend, resetSyncShift] using hx'
  constructor
  · intro k hk
    by_cases hk0 : k.val = 0
    · simp [resetSyncStep, hi, hrel, hpend, resetSyncShift, hk0]
    · have hpredval : k.val - 1 < r := by omega
      have hbelow' := hbelow ⟨k.val - 1, by omega⟩ hpredval
      simpa [resetSyncStep, hi, hrel, hpend, resetSyncShift, hk0] using hbelow'
  constructor
  · intro k hk
    have hk0 : k.val ≠ 0 := by omega
    have hpredval : r < k.val - 1 := by omega
    have habove' := habove ⟨k.val - 1, by omega⟩ hpredval
    simpa [resetSyncStep, hi, hrel, hpend, resetSyncShift, hk0] using habove'
  · intro k
    simp [resetSyncStep, hi, hrel, hpend, resetSyncLiveFromRel, hlast, hlive k]

private theorem resetSyncWindowStream_special (W S : Nat) [NeZero S] (j : Fin W) :
    resetSyncWindowStream (W := W) (S := S) j (S + 2) =
      { arstN := .one, nearEdge := false,
        din := fun k => if k = j then .one else .zero } := by
  have hpos : 0 < S := Nat.pos_of_ne_zero (NeZero.ne S)
  have h0 : S + 2 ≠ 0 := by omega
  have h1 : S + 2 ≠ 1 := by omega
  have h2 : S + 2 ≠ 2 := by omega
  have hS0 : S ≠ 0 := NeZero.ne S
  simp [resetSyncWindowStream, h0, h1, h2, hS0]

private theorem resetSyncWindowStream_shift_trace (W S : Nat) [NeZero W] [NeZero S]
    (j : Fin W) :
    ∀ r : Nat, ∀ hr : r < S,
      ((resetSyncCircuit W S).run
        (resetSyncWindowStream (W := W) (S := S) j) (3 + r)).recoveryPending = false ∧
      ((resetSyncCircuit W S).run
        (resetSyncWindowStream (W := W) (S := S) j) (3 + r)).released = true ∧
      ((resetSyncCircuit W S).run
        (resetSyncWindowStream (W := W) (S := S) j) (3 + r)).sync ⟨r, hr⟩ = .x ∧
      (∀ k : Fin S, k.val < r →
        ((resetSyncCircuit W S).run
          (resetSyncWindowStream (W := W) (S := S) j) (3 + r)).sync k = .one) ∧
      (∀ k : Fin S, r < k.val →
        ((resetSyncCircuit W S).run
          (resetSyncWindowStream (W := W) (S := S) j) (3 + r)).sync k = .zero) ∧
      (∀ k : Fin W,
        (((resetSyncCircuit W S).run
          (resetSyncWindowStream (W := W) (S := S) j) (3 + r)).live k).reg = .zero) := by
  intro r
  induction r with
  | zero =>
      intro hr
      have h3 := resetSyncWindowStream_run3 (W := W) (S := S) j
      dsimp only at h3
      rcases h3 with ⟨hp, hrel, hs0, hsnz, hlive⟩
      constructor
      · simpa using hp
      constructor
      · simpa using hrel
      constructor
      · simpa using hs0
      constructor
      · intro k hk
        omega
      constructor
      · intro k hk
        simpa using hsnz k (by omega)
      · intro k
        simpa using hlive k
  | succ r ih =>
      intro hr
      have hrlt : r < S := by omega
      have hprev := ih hrlt
      rcases hprev with ⟨hp, hrel, hsx, hbelow, habove, hlive⟩
      have h00 : 3 + r ≠ 0 := by omega
      have h11 : 3 + r ≠ 1 := by omega
      have h22 : 3 + r ≠ 2 := by omega
      have hsp : 3 + r ≠ S + 2 := by omega
      have hinp := resetSyncWindowStream_clean_of_ne (W := W) (S := S) j
        (3 + r) h00 h11 h22 hsp
      have hi : (resetSyncWindowStream (W := W) (S := S) j (3 + r)).arstN = .one := by
        rw [hinp]
      have hic : (resetSyncWindowStream (W := W) (S := S) j (3 + r)).nearEdge = false := by
        rw [hinp]
      have hdin : ∀ k : Fin W,
          (resetSyncWindowStream (W := W) (S := S) j (3 + r)).din k = .zero := by
        intro k
        rw [hinp]
      have hnext := resetSync_trace_step (W := W) (S := S) j
        ((resetSyncCircuit W S).run
          (resetSyncWindowStream (W := W) (S := S) j) (3 + r))
        (resetSyncWindowStream (W := W) (S := S) j (3 + r))
        r hr hp hrel hi hic hdin hsx hbelow habove hlive
      rw [show 3 + (r + 1) = (3 + r) + 1 by omega]
      simpa [SeqCircuit.run_succ, resetSyncCircuit] using hnext

private theorem resetSyncWindowStream_run_S2 (W S : Nat) [NeZero W] [NeZero S]
    (j : Fin W) :
    (((resetSyncCircuit W S).run
      (resetSyncWindowStream (W := W) (S := S) j) (S + 2)).recoveryPending = false) ∧
    (((resetSyncCircuit W S).run
      (resetSyncWindowStream (W := W) (S := S) j) (S + 2)).released = true) ∧
    (((resetSyncCircuit W S).run
      (resetSyncWindowStream (W := W) (S := S) j) (S + 2)).sync
        (resetSync_lastStage S) = .x) ∧
    (∀ k : Fin W,
      (((resetSyncCircuit W S).run
        (resetSyncWindowStream (W := W) (S := S) j) (S + 2)).live k).reg = .zero) := by
  have hpos : 0 < S := Nat.pos_of_ne_zero (NeZero.ne S)
  have htrace := resetSyncWindowStream_shift_trace (W := W) (S := S) j
    (S - 1) (by omega)
  rw [show 3 + (S - 1) = S + 2 by omega] at htrace
  rcases htrace with ⟨hp, hrel, hsx, hbelow, habove, hlive⟩
  constructor
  · exact hp
  constructor
  · exact hrel
  constructor
  · have hlastEq : (⟨S - 1, by omega⟩ : Fin S) = resetSync_lastStage S := by
      apply Fin.ext
      simp [resetSync_lastStage]
    simpa [hlastEq] using hsx
  · exact hlive

private theorem resetSync_special_step (W S : Nat) [NeZero S] (j : Fin W)
    (s : ResetSyncState W S) (i : ResetSyncInput W)
    (hpend : s.recoveryPending = false) (hrel : s.released = true)
    (hi : i.arstN = .one) (hic : i.nearEdge = false)
    (hdin : ∀ k : Fin W, i.din k = if k = j then .one else .zero)
    (hx : s.sync (resetSync_lastStage S) = .x)
    (hlive : ∀ k : Fin W, (s.live k).reg = .zero) :
    (resetSyncStep s i).recoveryPending = false ∧
    (resetSyncStep s i).released = true ∧
    ((resetSyncStep s i).live j).reg = .x ∧
    (∀ k : Fin W, k ≠ j → ((resetSyncStep s i).live k).reg = .zero) := by
  have hdinj : i.din j = .one := by
    simpa using hdin j
  constructor
  · simp [resetSyncStep, hi, hrel, hpend]
  constructor
  · simp [resetSyncStep, hi, hrel, hpend]
  constructor
  · simp [resetSyncStep, hi, hrel, hpend, resetSyncLiveFromRel, hx, hlive j,
      hdinj, mux4]
  · intro k hk
    have hdink : i.din k = .zero := by
      rw [hdin k]
      simp [hk]
    simp [resetSyncStep, hi, hrel, hpend, resetSyncLiveFromRel, hx, hlive k,
      hdink, mux4]

private theorem resetSyncWindowStream_run_S3_taint (W S : Nat) [NeZero W] [NeZero S]
    (j : Fin W) :
    (((resetSyncCircuit W S).run
      (resetSyncWindowStream (W := W) (S := S) j) (S + 3)).recoveryPending = false) ∧
    (((resetSyncCircuit W S).run
      (resetSyncWindowStream (W := W) (S := S) j) (S + 3)).released = true) ∧
    ((((resetSyncCircuit W S).run
      (resetSyncWindowStream (W := W) (S := S) j) (S + 3)).live j).reg = .x) ∧
    (∀ k : Fin W, k ≠ j →
      ((((resetSyncCircuit W S).run
        (resetSyncWindowStream (W := W) (S := S) j) (S + 3)).live k).reg = .zero)) := by
  have h2 := resetSyncWindowStream_run_S2 (W := W) (S := S) j
  rcases h2 with ⟨hp2, hr2, hsx, hlive⟩
  have hspecial := resetSyncWindowStream_special (W := W) (S := S) j
  have hi : (resetSyncWindowStream (W := W) (S := S) j (S + 2)).arstN = .one := by
    rw [hspecial]
  have hic : (resetSyncWindowStream (W := W) (S := S) j (S + 2)).nearEdge = false := by
    rw [hspecial]
  have hdin : ∀ k : Fin W,
      (resetSyncWindowStream (W := W) (S := S) j (S + 2)).din k =
        if k = j then .one else .zero := by
    intro k
    rw [hspecial]
  have hstep := resetSync_special_step (W := W) (S := S) j
    ((resetSyncCircuit W S).run
      (resetSyncWindowStream (W := W) (S := S) j) (S + 2))
    (resetSyncWindowStream (W := W) (S := S) j (S + 2))
    hp2 hr2 hi hic hdin hsx hlive
  rw [show S + 3 = (S + 2) + 1 by omega]
  simpa [SeqCircuit.run_succ, resetSyncCircuit] using hstep

private theorem resetSyncLiveFromRel_flags (W S : Nat)
    (s : ResetSyncState W S) (i : ResetSyncInput W) (rel : FourState) (j : Fin W) :
    (resetSyncLiveFromRel s i rel j).underRst = false ∧
    (resetSyncLiveFromRel s i rel j).muxX = false := by
  unfold resetSyncLiveFromRel
  by_cases hx : (s.live j).reg = .x
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    cases rel <;> simp [xStep]

private theorem resetSync_step_live_flags (W S : Nat) [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W) (j : Fin W) :
    ((resetSyncStep s i).live j).underRst = false ∧
    ((resetSyncStep s i).live j).muxX = false := by
  unfold resetSyncStep
  split_ifs <;> exact resetSyncLiveFromRel_flags W S s i _ j

private theorem resetSync_run_live_flags (W S : Nat) [NeZero S]
    (inp : Nat → ResetSyncInput W) (t : Nat) (j : Fin W) :
    (((resetSyncCircuit W S).run inp (t + 1)).live j).underRst = false ∧
    (((resetSyncCircuit W S).run inp (t + 1)).live j).muxX = false := by
  have h := resetSync_step_live_flags (W := W) (S := S)
    ((resetSyncCircuit W S).run inp t) (inp t) j
  simpa [SeqCircuit.run, resetSyncCircuit] using h

/-! ## Frozen theorem signatures -/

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
  simp [resetSyncStep, harst, hreleased, hpend, hwin, h0, resetSyncShift, mux4]

/-- `nearEdge` alone does not taint stage 0: when no release resolution is
pending (`recoveryPending = false`), the step takes the known release branch
`.one` even if `nearEdge = true`. -/
theorem resetSync_window_requires_pending (W S : Nat) [NeZero S]
    (s : ResetSyncState W S) (i : ResetSyncInput W)
    (harst : i.arstN = .one) (hreleased : s.released = true)
    (hpend : s.recoveryPending = false) (hwin : i.nearEdge = true)
    (h0 : s.sync 0 = .zero) :
    (resetSyncStep s i).sync 0 = .one := by
  simp [resetSyncStep, harst, hreleased, hpend, hwin, h0, resetSyncShift]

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
  simp [resetSyncStep, harst, hreleased, hrel, resetSyncLiveFromRel, hold, hdin, mux4]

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
  constructor
  · simp [resetSyncStep, harst, hreleased, hrel, resetSyncLiveFromRel, hjold, hjnew, mux4]
  · simp [resetSyncStep, harst, hreleased, hrel, resetSyncLiveFromRel, hkold, hknew, mux4]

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
  simp [resetSyncStep, hassert, resetSyncLiveFromRel, hx]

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
  have hinv : ∀ t : Nat,
      (∀ k : Fin S, ((resetSyncCircuit W S).run inp t).sync k = .zero ∨
        ((resetSyncCircuit W S).run inp t).sync k = .one) ∧
      (∀ j : Fin W, (((resetSyncCircuit W S).run inp t).live j).reg = .zero ∨
        (((resetSyncCircuit W S).run inp t).live j).reg = .one) := by
    intro t
    induction t with
    | zero =>
        constructor
        · intro k
          left
          simp [resetSyncCircuit, resetSyncInit]
        · intro j
          left
          simp [resetSyncCircuit, resetSyncInit]
    | succ t ih =>
        exact resetSync_clean_step_known W S
          ((resetSyncCircuit W S).run inp t) (inp t)
          (hrel t) (hclean t) (hdin t) ih.1 ih.2
  intro t j
  have h := (hinv t).2 j
  simpa [SeqCircuit.eval, resetSyncCircuit] using h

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
  have hpos : 0 < S := Nat.pos_of_ne_zero (NeZero.ne S)
  have hS : 1 ≤ S := by omega
  have h1 := (resetSync_clean_release_run_sync W S inp hrel hclean S hS).2.2
    (resetSync_lastStage S)
  have h2 := (resetSync_clean_release_run_sync W S inp hrel hclean (S + 1)
    (by omega)).2.2 (resetSync_lastStage S)
  have hnot : ¬ (resetSync_lastStage S).val < S - 1 := by
    simp [resetSync_lastStage]
  have hyes : (resetSync_lastStage S).val < S + 1 - 1 := by
    simp [resetSync_lastStage]
    omega
  constructor
  · simpa [hnot] using h1
  · simpa [hyes] using h2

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
  have step : ∀ (u : Nat),
      (((resetSyncCircuit W S).eval inp u) j).reg = .x →
      (((resetSyncCircuit W S).eval inp (u + 1)) j).reg = .x := by
    intro u hu
    have hu' : (((resetSyncCircuit W S).run inp u).live j).reg = .x := hu
    have hnext := resetSync_step_live_x_hold (W := W) (S := S)
      ((resetSyncCircuit W S).run inp u) (inp u) j hu'
    simpa [SeqCircuit.eval, SeqCircuit.run, resetSyncCircuit] using hnext
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have h1 : (((resetSyncCircuit W S).eval inp (t + k + 1)) j).reg = .x :=
        step (t + k) ih
      simpa [Nat.add_assoc] using h1

private theorem resetSyncWindowStream_x_at_eval_aux
    (W S : Nat) [NeZero W] [NeZero S] (j : Fin W) (l : Nat) :
    (((resetSyncCircuit W S).eval
        (resetSyncWindowStream (W := W) (S := S) j) (S + 3 + l)) j).reg = .x := by
  have hbase : (((resetSyncCircuit W S).eval
      (resetSyncWindowStream (W := W) (S := S) j) (S + 3)) j).reg = .x := by
    have h := (resetSyncWindowStream_run_S3_taint (W := W) (S := S) j).2.2.1
    simpa [SeqCircuit.eval, resetSyncCircuit] using h
  exact reset_x_sticky_persistence W S
    (resetSyncWindowStream (W := W) (S := S) j) (S + 3) l j hbase

-- L5: unbounded persistence contrast ----------------------------------------

/-- For every bound `B` there is an input stream and a cycle beyond `B` at
which the target live lane `j` is still `.x` (at evaluation cycle `S + 3 + k`). -/
theorem resetSync_x_unbounded_persistence (W S : Nat) [NeZero W] [NeZero S]
    (j : Fin W) (B : Nat) :
    ∃ (inp : Nat → ResetSyncInput W) (k : Nat), B < k ∧
      (((resetSyncCircuit W S).eval inp (S + 3 + k)) j).reg = .x := by
  refine ⟨resetSyncWindowStream (W := W) (S := S) j, B + 1, by omega, ?_⟩
  exact resetSyncWindowStream_x_at_eval_aux W S j (B + 1)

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
  exact resetSyncWindowStream_x_at_eval_aux W S j l

/-- The frozen transported X-free ideal observes a known bit (observation 0)
at lane `j` at cycle `S + 3` on the witness stream. -/
theorem resetSyncWindowStream_spec_zero (W S : Nat) (j : Fin W) :
    xTopObs j (resetSyncFreeStreamSpec j false
      (resetSyncWindowStream (W := W) (S := S) j) (S + 3)) = 0 := by
  have h0 : S + 3 ≠ 0 := by omega
  have h1 : S + 3 ≠ 1 := by omega
  have h2 : S + 3 ≠ 2 := by omega
  have hsp : S + 3 ≠ S + 2 := by omega
  have hstream := resetSyncWindowStream_clean_of_ne (W := W) (S := S) j
    (S + 3) h0 h1 h2 hsp
  simp [resetSyncFreeStreamSpec, xFreeStreamSpec, xTopObs, xDet,
    resetSyncToSkidInput, hstream]

/-- `resetSyncFreeStreamSpec` is the definitional transport of frozen
`xFreeStreamSpec` along `resetSyncToSkidInput` (never a redefinition). -/
theorem resetSyncFreeStreamSpec_apply (W : Nat) (j : Fin W) (d : Bool)
    (inp : Nat → ResetSyncInput W) (t : Nat) :
    resetSyncFreeStreamSpec j d inp t =
      xFreeStreamSpec j d (fun n => resetSyncToSkidInput (inp n)) t := by
  rfl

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
  let inp : Nat → ResetSyncInput 2 :=
    resetSyncWindowStream (W := 2) (S := 2) (0 : Fin 2)
  have ht := resetSyncWindowStream_run_S3_taint (W := 2) (S := 2) (0 : Fin 2)
  rcases ht with ⟨hp, hrel, hx, hne⟩
  have hx_eval : (((resetSyncCircuit 2 2).eval inp 5) 0).reg = .x := by
    simpa [inp, SeqCircuit.eval, resetSyncCircuit] using hx
  have hz_reg : (((resetSyncCircuit 2 2).eval inp 5) 1).reg = .zero := by
    have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    have h := hne (1 : Fin 2) h10
    simpa [inp, SeqCircuit.eval, resetSyncCircuit] using h
  have hflags := resetSync_run_live_flags (W := 2) (S := 2) inp 4 (1 : Fin 2)
  have hp_run : ((resetSyncCircuit 2 2).run inp 5).recoveryPending = false := by
    simpa [inp] using hp
  have hrel_run : ((resetSyncCircuit 2 2).run inp 5).released = true := by
    simpa [inp] using hrel
  have hspec : xTopObs 0 (resetSyncFreeStreamSpec 0 false inp 5) = 0 := by
    simpa [inp] using resetSyncWindowStream_spec_zero 2 2 (0 : Fin 2)
  refine ⟨inp, hx_eval, hz_reg, hp_run, hrel_run, hspec, ?_, ?_⟩
  · exact xTopObs_reg_x_eq_one 0 _ hx_eval
  · have hflags' : (((resetSyncCircuit 2 2).eval inp 5) 1).underRst = false ∧
        (((resetSyncCircuit 2 2).eval inp 5) 1).muxX = false := by
      simpa [SeqCircuit.eval, resetSyncCircuit] using hflags
    simp [xTopObs, xDet, hz_reg, hflags'.1, hflags'.2]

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
  intro h
  have hcirc : xTopObs j
      ((resetSyncCircuit W S).eval
        (resetSyncWindowStream (W := W) (S := S) j) (S + 3 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _
      (resetSyncWindowStream_x_at_eval W S j l)
  have hspec : xTopObs j (resetSyncFreeStreamSpec j false
      (resetSyncWindowStream (W := W) (S := S) j) (S + 3)) = 0 :=
    resetSyncWindowStream_spec_zero W S j
  have hle := h (resetSyncWindowStream (W := W) (S := S) j) (S + 3)
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

end SilicaMine.Spec

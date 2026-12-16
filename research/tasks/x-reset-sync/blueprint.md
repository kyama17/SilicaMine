# Blueprint — `x-reset-sync` (issue #100, async-assert / sync-deassert reset synchronizer recovery/removal boundary × X)

Status: Stage 2 (G0–G2 document + typecheck sketch). Classification:
**REFORMALIZATION / artifact extension** (library / benchmark / engineering).
No mathematical novelty claimed. The frozen signatures in
`research/tasks/x-reset-sync/sketches/Skeleton.lean` typecheck with
`lake env lean` exit 0 (`sorry` warnings only); the definitional transport
`resetSyncFreeStreamSpec_apply` was additionally checked closed by `rfl`
(exit 0).

## Public claim

An async-assert / sync-deassert reset-synchronizer boundary finite-state
machine over frozen `XStateW W` separates the pending/release flags
(`recoveryPending`, `released`), the `S`-stage synchronizer chain
`sync : Fin S → FourState`, and the downstream data registers
`live : XStateW W`; it realises immediate asynchronous reset assert, a
pending resolution step whose discrete recovery/removal window event merges
reset-active `.zero` and release `.one` via frozen `mux4` to taint stage 0
known→`.x` only when `recoveryPending` is set (not `nearEdge` alone), an
`S`-stage chain shift with fixed clean release latency `S + 1`, and an unknown
final release stage that merges reset-held `.zero` with functional `din` at
`live` via `mux4 .x din .zero` (only differing known lanes become `.x`, clean
equal `.zero` neighbours stay known); every live-lane `.x` persists for every
input stream and every later cycle (`∀ inp t k`); and on the explicit witness
stream `resetSyncWindowStream j` (all `arstN`/`din` known; only the cycle-2
discrete `nearEdge` event) the frozen transported X-free ideal observes 0 at
cycle `S + 3` while the circuit observes 1 at `S + 3 + l`, blocking every
sub-unity `LatencyRefines` claim with observation gap exactly 1.

## Frozen new definitions (new module `SilicaMine.Spec.XResetSync` only)

```
structure ResetSyncInput (W : Nat) where
  arstN    : FourState         -- active-low async reset (.zero assert, .one release, .x/.z conservative)
  nearEdge : Bool              -- discrete recovery/removal window event at pending resolution tick
  din      : Fin W → FourState -- functional data per downstream lane

structure ResetSyncState (W S : Nat) where
  recoveryPending : Bool              -- pending release-resolution flag
  released        : Bool              -- release-seen marker
  sync            : Fin S → FourState -- N-stage synchronizer chain
  live            : XStateW W         -- downstream data registers

def resetSync_lastStage (S : Nat) [NeZero S] : Fin S := ⟨S - 1, ...⟩

def resetSyncShift {S : Nat} (stage0 : FourState)
    (sync : Fin S → FourState) : Fin S → FourState :=
  fun k => if k.val = 0 then stage0 else sync ⟨k.val - 1, ...⟩

def resetSyncToSkidInput {W : Nat} (i : ResetSyncInput W) : SkidInput4W W :=
  fun j => { inValid := .one, inData := i.din j, outReady := .one }

def resetSyncLiveFromRel {W S : Nat} (s : ResetSyncState W S)
    (i : ResetSyncInput W) (rel : FourState) : XStateW W :=
  fun j =>
    if (s.live j).reg = .x then
      { reg := .x, underRst := false, muxX := false }
    else
      match rel with
      | .zero => { reg := .zero, underRst := false, muxX := false }
      | .one  => xStep (s.live j) (resetSyncToSkidInput i j)
      | _     => { reg := mux4 .x (i.din j) .zero, underRst := false, muxX := false }

def resetSyncStep {W S : Nat} [NeZero S] (s : ResetSyncState W S)
    (i : ResetSyncInput W) : ResetSyncState W S :=
  if i.arstN = .zero then
    { recoveryPending := false, released := false,
      sync := fun _ => .zero,
      live := resetSyncLiveFromRel s i .zero }
  else if i.arstN = .one then
    if s.released then
      let stage0Next : FourState :=
        if s.recoveryPending then
          mux4 (if i.nearEdge then .x else .one) .one (s.sync 0)
        else .one
      { recoveryPending := false, released := true,
        sync := resetSyncShift stage0Next s.sync,
        live := resetSyncLiveFromRel s i (s.sync (resetSync_lastStage S)) }
    else
      { recoveryPending := true, released := true,
        sync := s.sync,
        live := resetSyncLiveFromRel s i .zero }
  else
    { recoveryPending := true, released := true,
      sync := resetSyncShift .x s.sync,
      live := resetSyncLiveFromRel s i .x }

def resetSyncInit (W S : Nat) : ResetSyncState W S where
  recoveryPending := false
  released := false
  sync := fun _ => .zero
  live := fun _ => { reg := .zero, underRst := false, muxX := false }

def resetSyncCircuit (W S : Nat) [NeZero S] :
    SeqCircuit (ResetSyncState W S) (ResetSyncInput W) (XStateW W) where
  init := resetSyncInit W S
  next := fun s i => resetSyncStep s i
  out := fun s => s.live

def resetSyncFreeStreamSpec {W : Nat} (j : Fin W) (d : Bool) :
    StreamSpec (ResetSyncInput W) (XStateW W) :=
  fun inp t => xFreeStreamSpec j d (fun n => resetSyncToSkidInput (inp n)) t

def resetSyncWindowStream {W S : Nat} (j : Fin W) : Nat → ResetSyncInput W
  | n => if n = 0 then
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
```

Why this is not a one-step / frozen-wrapper / #85 re-skin:

1. `resetSyncState`/`resetSyncStep` has independent state-variable groups:
   pending/release flags `recoveryPending`/`released`, the `S`-stage four-state
   chain `sync`, and the `W`-lane downstream registers `live`. Async assertion
   overwrites the flags and chain to known reset-active values while an
   already-`.x` `live` lane persists (state separation).
2. Two new reset-boundary-specific known→`.x` transitions do not exist in
   frozen absorbing `xStep`/`xStepW`: (a) pending-resolution window `mux4`
   merge at stage 0, gated by `recoveryPending` (with `nearEdge` alone not
   tainting); (b) unknown final release stage `mux4 .x din .zero` merge at
   `live`, tainting only differing known lanes and preserving clean `.zero`
   neighbours.
3. Persistence is a forall-input multi-cycle statement over this
   pending/chain/live FSM, with `.x` preserved across async-assert,
   first-release, pending-resolution/window, normal-release and unknown-release
   branches; not pointwise `xStepW` re-application and not #85's single
   reset-seeded register (`xResetInitCircuit` has no chain/pending/window).
4. Clean release has fixed pipeline latency `S + 1` (`run S` last `.zero`,
   `run (S+1)` last `.one`) and leaves every `live` lane known; `nearEdge`
   without pending does not taint.
5. The headline witness uses an all-known control/data stream: only the
   discrete cycle-2 `nearEdge` event is true. Stage 0 is tainted `.x` at the
   pending resolution, shifts through the chain, and at cycle `S+2` the
   unknown final release merges target `.zero`/`.one` to `.x` while clean
   neighbours `.zero`/`.zero` stay known `.zero`; `recoveryPending`/`released`
   are known and the ideal observes 0.

## Witness trajectory (key calculation; general S, target j)

Let `inp = resetSyncWindowStream (W := W) (S := S) j`, `run t = (resetSyncCircuit W S).run inp t`, `eval t = out (run t)`.

- `run 0 = resetSyncInit W S`: `recoveryPending=false`, `released=false`,
  all `sync k=.zero`, all `live j reg=.zero`.
- input 0 (`arstN=.zero`, `nearEdge=false`, all `din=.zero`): assert branch
  → `run 1` same known asserted state (`recoveryPending=false`,
  `released=false`, chain all `.zero`, live all `.zero`).
- input 1 (`arstN=.one`, `nearEdge=false`, all `din=.zero`): first release
  tick (`released=false`) → `run 2` has `recoveryPending=true`,
  `released=true`, chain holds all `.zero`, live all `.zero`.
- input 2 (`arstN=.one`, `nearEdge=true`, all `din=.zero`): pending
  resolution (`released=true`, `recoveryPending=true`) →
  `stage0Next = mux4 .x .one .zero = .x`; `run 3` has
  `recoveryPending=false`, `released=true`, `sync 0=.x`, `sync k=.zero` for
  `k ≥ 1`, live all `.zero` (previous last stage was `.zero`).
- inputs `3 ≤ n ≠ S+2` (`arstN=.one`, `nearEdge=false`, all `din=.zero`):
  normal release shifts `.x` one stage per tick; `stage0Next=.one`.
  Inductively `sync` at `run (3 + m)` (`0 ≤ m ≤ S-1`) has `sync m=.x` and
  all other stages `.zero` (with `sync k=.one` for `k < m` after the pulse
  moves right). In particular at `run (S+2)` the last stage `S-1` is `.x`.
- input `n = S+2` (`arstN=.one`, `nearEdge=false`, `din j=.one`,
  `din k=.zero` for `k ≠ j`): normal release tick, `live` updates from the
  previous final stage `s.sync (resetSync_lastStage S)=.x`. Target lane `j`
  has old `.zero` and `din j=.one`, so `mux4 .x .one .zero = .x`; every
  other lane `k ≠ j` has old `.zero` and `din k=.zero`, so
  `mux4 .x .zero .zero = .zero`. At `run (S+3)`:
  `recoveryPending=false`, `released=true`, chain all `.one` (X has shifted
  out / stage0 now known release), `live j reg=.x`, `live k reg=.zero` for
  `k ≠ j`.
- all inputs `n > S+2`: clean release `arstN=.one`, `nearEdge=false`, all
  `din=.zero`; old last stage `.one` samples known `din`, but the old
  `.x` target lane is held by `resetSyncLiveFromRel`'s absorbing `.x` branch
  and clean neighbour `.zero` stays `.zero`. Thus `eval` at `S + 3 + l` has
  target `.x` for all `l`.
- Ideal spec: `resetSyncFreeStreamSpec j false inp (S+3)` transports
  `xFreeStreamSpec` along `resetSyncToSkidInput`; at cycle `S+3` all `din`
  are known (`.zero`), so `xTopObs j (...) = 0` (known bit). Circuit at
  `S + 3 + l` has `xTopObs j = 1` via frozen `xTopObs_reg_x_eq_one`;
  observation gap exactly 1.

## Lemma DAG (leaf-first)

```
L0  defs (new module only, importing XStickyLatency; frozen names verbatim)
      ResetSyncInput / ResetSyncState / resetSync_lastStage / resetSyncShift /
      resetSyncToSkidInput / resetSyncLiveFromRel / resetSyncStep /
      resetSyncInit / resetSyncCircuit / resetSyncFreeStreamSpec /
      resetSyncWindowStream
      (frozen reused: FourState / mux4 / SkidInput4 / XState / XStateW /
       SkidInput4W / xStep / xStepW / xDet / xTopObs / xFreeStreamSpec /
       xTopObs_reg_x_eq_one / SeqCircuit / LatencyRefines / StreamSpec)
    |
L1  resetSync_window_taints_sync0                    (pending-window leaf)
      arstN=.one → released=true → recoveryPending=true → nearEdge=true →
      sync 0=.zero → next sync 0=.x
      proof: unfold resetSyncStep release branch; mux4 .x .one .zero = .x.
      New known→.x transition absent from frozen absorbing xStep.
    |
L1b resetSync_window_requires_pending                (pending-dependence leaf)
      arstN=.one → released=true → recoveryPending=false → nearEdge=true →
      sync 0=.zero → next sync 0=.one
      proof: pending=false selects .one branch; mux4 not used for taint.
      Defeats bare if-nearEdge-then-.x collapse (F2).
    |
L2  resetSync_unknown_release_taints_live            (unknown-release leaf)
      arstN=.one → released=true → sync last=.x → old live j=.zero →
      din j=.one → next live j reg=.x
      proof: unfold release branch live from previous last; old non-.x,
      rel=.x/_. case; mux4 .x .one .zero = .x.
    |
L2b resetSync_unknown_release_clean_neighbour        (target/clean separation)
      same unknown release, j≠k, old j=.zero, din j=.one,
      old k=.zero, din k=.zero → next live j reg=.x ∧ next live k reg=.zero
      proof: mux4 differing vs equal .zero branches.
    |
L3  resetSync_pending_separation                     (state separation)
      arstN=.zero → old live j reg=.x →
      next recoveryPending=false ∧ next released=false ∧
      (∀ k, next sync k=.zero) ∧ next live j reg=.x
      proof: unfold assert branch; old .x hold branch in live.
    |
L3b resetSync_clean_release_known                    (clean non-taint)
      all t arstN=.one, nearEdge=false, din j known (.zero∨.one) →
      ∀ t j, eval inp t j reg = .zero ∨ = .one
      proof: induction on t with stronger sync-chain-known invariant.
    |
L3c resetSync_release_pipeline_latency               (fixed pipeline latency)
      all t arstN=.one, nearEdge=false →
      run inp S last sync = .zero ∧ run inp (S+1) last sync = .one
      proof: first release tick holds chain; resolution sets stage0=.one;
      subsequent normal ticks shift .one through S stages; induction on t
      with per-stage known/one invariant (S=1 base covered).
    |
L4  internal one-step preservation
      resetSyncStep_preserves_x : old live j reg=.x → next live j reg=.x
      proof: case split on arstN=.zero / arstN=.one released=false /
      arstN=.one released=true (pending or not; live uses old last) /
      unknown arstN; resetSyncLiveFromRel old-.x hold branch in every case.
    |
L5  reset_x_sticky_persistence                       (seed first lemma)
      ∀ inp t k j, eval inp t j reg=.x → eval inp (t+k) j reg=.x
      proof: induction on k using L4; Nat.add_assoc.
    |
L6  internal witness base at cycle S+3
      run 1 asserted known zero; run 2 pending true chain zero;
      run 3 sync 0=.x rest zero; induction through chain ticks:
      run (S+2) last sync=.x; taint tick input S+2 gives
      run (S+3): recoveryPending=false, released=true, live j=.x,
      live k=.zero for k≠j, chain all known .one.
    |
L7  resetSyncWindowStream_x_at_eval
      ∀ l, eval (resetSyncWindowStream j) (S + 3 + l) j reg = .x
      proof: L6 base at cycle S+3 + L5 persistence k=l.
    |
L7b resetSyncWindowStream_spec_zero
      xTopObs j (resetSyncFreeStreamSpec j false (resetSyncWindowStream j) (S+3)) = 0
      proof: unfold transport; witness input at cycle S+3 has known din;
      xFreeStreamSpec known zero, xDet cst false, xTopObs 0.
    |
L8  resetSyncFreeStreamSpec_apply
      resetSyncFreeStreamSpec j d inp t =
        xFreeStreamSpec j d (fun n => resetSyncToSkidInput (inp n)) t
      proof: rfl (definitional transport, never a weakening).
    |
L9  resetSync_nonvacuous                              (G4/F3 witness, W=2, S=2)
      ∃ inp : Nat → ResetSyncInput 2,
        eval inp 5 0 reg = .x ∧ eval inp 5 1 reg = .zero ∧
        run inp 5 recoveryPending = false ∧ run inp 5 released = true ∧
        xTopObs 0 (resetSyncFreeStreamSpec 0 false inp 5) = 0 ∧
        xTopObs 0 (eval inp 5) = 1 ∧ xTopObs 1 (eval inp 5) = 0
      proof: witness resetSyncWindowStream 0; L7 at l=0; L6 for clean
      neighbour; L7b for ideal; frozen xTopObs_reg_x_eq_one for target;
      clean full state gives xTopObs 1 = 0.
    |
L10 resetSync_x_unbounded_persistence
      ∀ B, ∃ inp k, B < k ∧ eval inp (S + 3 + k) j reg = .x
      proof: inp := resetSyncWindowStream j, k := B + 1, L7 at l = B + 1.
    |
L11 resetSync_blocks_latencyRefines                    (headline)
      ∀ W S [NeZero W] [NeZero S] j l ε<1, ¬ LatencyRefines (xTopObs j) ε l
        (resetSyncCircuit W S) (resetSyncFreeStreamSpec j false)
      proof: bound at (resetSyncWindowStream j, t=S+3): circuit obs at
      S+3+l is 1 (xTopObs_reg_x_eq_one + L7), ideal obs at cycle S+3 is 0
      (L7b); gap 1 <= ε contradicts hε by norm_num + linarith.
```

Frozen lemmas consumed (source-grep verified): `xTopObs` / `xFreeStreamSpec`
/ `xTopObs_reg_x_eq_one` (XStickyLatency:54,60,102), `XState` / `xStep` /
`xDet` (StatefulXDetector:28,52,76), `XStateW` / `SkidInput4W` / `xStepW`
(StatefulXDetectorWidth:28-32), `SeqCircuit.eval` / `run` /
`invariant_holds` (Core/Circuit:12-34), `LatencyRefines` / `StreamSpec`
(Core/LatencyRefinement:44,52), `FourState` / `mux4` / `SkidInput4`
(XFreeRefinement:24,64,157). Frozen `xStep` is `.x`-absorbing and never
generates `.x` from a known input, so it is used only for ordinary downstream
capture on a known release `.one`; the pending-window stage-0 taint and
unknown-release live merge live in the new `resetSyncStep` /
`resetSyncLiveFromRel` definitions. Any Stage 3 attempt to route those
transitions through frozen `xStepW` pointwise or to collapse them to #85
triggers F1/F2.

## Decision nodes (falsifier-tied)

- **After L1–L4 (G3 mid-check):** do at least two of the standalone F1
  contents survive: state separation / clean pipeline latency
  (`resetSync_pending_separation`, `resetSync_release_pipeline_latency`,
  `resetSync_clean_release_known`), pending-window stage-0 taint +
  unknown-release live taint with clean-neighbour save
  (`resetSync_window_taints_sync0`, `resetSync_window_requires_pending`,
  `resetSync_unknown_release_taints_live`,
  `resetSync_unknown_release_clean_neighbour`), forall-input/unbounded
  persistence (`reset_x_sticky_persistence`,
  `resetSync_x_unbounded_persistence`)? If the model collapses to one-step
  mux unfolding / pointwise frozen `xStepW` re-application / #85 single-register
  re-skin / fewer than two survive → F1 kill/escalate. If window taint is
  independent of `recoveryPending` or bare `if nearEdge then .x` → F2 kill.
- **After L9:** faithfulness/vacuity self-check at W=2, S=2 — target lane 0
  `.x` at cycle 5 via cycle-2 pending window event propagated through the
  `S=2`-stage chain and cycle-4 unknown-release merge, clean neighbour lane 1
  `.zero`, `recoveryPending=false`, `released=true`, ideal 0, circuit top 1/0;
  low/no-window pending dependence leaf satisfiable; missing witness or
  non-definitional spec transport → F3 stop.
- **After L11:** headline witness must be the explicit `resetSyncWindowStream j`
  (all `arstN`/`din` known; only discrete cycle-2 `nearEdge` event); gap 1 at
  t=S+3; no #85/#87/#89/#90/#95/#96/#99 re-skin, no #73 pointwise re-skin; no
  full Verilog X/reset physics, analog slack/MTBF, real RTL, fairness/liveness,
  or resolution-after-window claim. Else escalate (F4) or abort on live-found
  duplicate.
- **Any point:** if a step needs an off-limits edit, a redefinition of
  `xTopObs` / `xFreeStreamSpec`, a new pin/cost API, a non-definitional
  weakening of `resetSyncFreeStreamSpec`, or full Verilog X / reset timing
  semantics → F4 stop and escalate.

## G3 plan

1. Create `SilicaMine/Spec/XResetSync.lean` with L0–L11 in DAG order; close
   each lemma before moving up (leaf-first; module-level `lake build
   SilicaMine.Spec.XResetSync` per layer; never full `lake build`; sequential
   rebuild if memory pressure requires). The G2 skeleton typechecks exit 0 and
   `resetSyncFreeStreamSpec_apply` already closes by `rfl`.
2. Zero `sorry`/`admit`/custom axiom; escalation after 3 stalled retries on
   one lemma (`STUCK: <file> <lemma> <error>`).
3. Wire anchors: one import line at EOF of `SilicaMine.lean`, one
   `#print axioms` block at EOF of `scripts/check_axioms.lean` (append
   sequentially after any other task anchor). No frozen file edited.

## G4 plan

1. `audit/vacuity.lean`: instantiate W=2, S=2 via `resetSync_nonvacuous` /
   `resetSyncWindowStream 0` showing cycle-5 target `.x`, clean neighbour
   `.zero`, `recoveryPending=false`, `released=true`, ideal observation 0, top
   observations 1/0; also instantiate `resetSync_window_taints_sync0`,
   `resetSync_window_requires_pending`, `resetSync_unknown_release_taints_live`,
   `resetSync_unknown_release_clean_neighbour`, `resetSync_pending_separation`,
   `resetSync_release_pipeline_latency`, `resetSync_clean_release_known` on
   non-vacuous W=2, S=2 states, and multi-cycle persistence at S+3+l beyond a
   bound B.
2. Mutants (4 targets in contract.json): window ignores pending, unknown
   release optimistic, sticky clears, chain no propagation — each must FAIL
   `lake env lean`; plus ≥1 reviewer `indep_*.lean` mutant authored from the
   contract only.
3. `scripts/crosscheck/x-reset-sync.py`: exact-arithmetic Python standard
   library re-implementation of FourState / XState / ResetSyncInput /
   ResetSyncState / resetSyncStep FSM at W=2,3 and S=1,2,3 over
   all-known/adversarial streams, pending/window taint, pending-only
   dependence, chain propagation, unknown-release target/clean-neighbour merge,
   assert separation, clean release known/pipeline latency S/S+1, unbounded
   persistence checkpoints, observation gap 1 for ε=1/2, 9/10; sabotage
   variants corresponding to all four mutants must fail; ends with
   `Checker.finish()` emitting JSON report.
4. Axiom audit vs `[propext, Classical.choice, Quot.sound]`; independent
   faithfulness review (reset-synchronizer FSM genuine, pending-window
   mux4 merge gated by recoveryPending not bare nearEdge if, unknown-release
   downstream merge not absorbing `xStep` re-skin, state separation, warn: no
   #73/#85/#87/#89/#90/#95/#96/#99 re-skin, no #85 single-register re-skin, no
   full Verilog X/reset/fairness/resolution-after-window/physics/RTL claims).

## G5 plan

Merge to main; `bash scripts/verify.sh` exit 0; record module SHA-256 in
`research/logs/proof_log.jsonl`; refresh indexes/dashboard via controller
(this Stage 2 task builds no index and does not touch the other process's
uncommitted `docs/paper_radar.md`, `research/seeds.jsonl`,
`research/logs/auto_refill.jsonl`, nor any other task's branch/worktree).
Keep corpus counts 972/1629/90 and Paper 9 / artifact-v1.6 intact.

# Blueprint — `x-clock-gate` (issue #99, ICG / gated-clock / glitch boundary × X)

Status: Stage 2 (G0–G2 document + typecheck sketch). Classification:
**REFORMALIZATION / artifact extension** (library / benchmark / engineering).
No mathematical novelty claimed. The frozen signatures in
`research/tasks/x-clock-gate/sketches/Skeleton.lean` typecheck with
`lake env lean` exit 0 (`sorry` warnings only). A Stage 2 feasibility probe
`/tmp/opencode/clock-probe/ClockProbe.lean` (not committed) closed all fifteen
frozen statements including the headline with exit 0 using only frozen imports
and new-module definitions.

## Public claim

An ICG / gated-clock boundary finite-state machine over frozen `XStateW W`
separates the level-sensitive enable latch `enQ`, the previous gated-clock
level `clkQ`, and the gated-domain data registers `data`; it realises
transparent-low / hold-high / merged-unknown latch phases, an `and4` gated
clock with known-low masking of unknown enable, rising-edge frozen-`xStep`
capture, and ambiguous old/new `mux4` merge on unknown gated clock or glitch
that taints only differing lanes known→`.x` (a new known→`.x` transition
absent from frozen absorbing `xStep`); a known latch clear leaves already-`.x`
data registers `.x`, every data-lane `.x` persists for every input stream and
every later cycle (`∀ inp t k`); and on the explicit witness stream
`clockXStream j` (all `din` known; only the cycle-0 low-phase enable sample
`.x`, causing an unknown gated clock in cycle 1) the frozen transported X-free
ideal observes 0 at cycle 3 while the circuit observes 1 at `3 + l`, blocking
every sub-unity `LatencyRefines` claim with observation gap exactly 1.

## Frozen new definitions (new module `SilicaMine.Spec.XClockGate` only)

```
structure ClockInput (W : Nat) where
  clk    : FourState            -- current clock pin level sample
  en     : FourState            -- functional enable request
  glitch : Bool                 -- discrete gated-clock glitch event (no pulse-width/delay physics)
  din    : Fin W → FourState    -- functional data per gated-domain lane

structure ClockState (W : Nat) where
  enQ  : FourState              -- level-sensitive ICG enable latch output
  clkQ : FourState              -- previous sampled gated clock level (edge/glitch history)
  data : XStateW W              -- gated-domain data registers

inductive ClockEdgeKind where
  | none
  | rise
  | unknown
  deriving DecidableEq, Repr

def clockLatchNext (clk en enQ : FourState) : FourState :=
  if clk = .zero then en
  else if clk = .one then enQ
  else if en = enQ then en
  else .x

def clockGatedClk (clk enQ : FourState) : FourState := and4 clk enQ

def clockEdgeKind (oldGated newGated : FourState) (glitch : Bool) : ClockEdgeKind :=
  if glitch then .unknown
  else
    if newGated = .zero then .none
    else if newGated = .one then
      if oldGated = .zero then .rise
      else if oldGated = .one then .none
      else .unknown
    else .unknown

def clockToSkidInput {W : Nat} (i : ClockInput W) : SkidInput4W W :=
  fun j => { inValid := .one, inData := i.din j, outReady := .one }

def clockDataNext {W : Nat} (s : ClockState W) (i : ClockInput W)
    (kind : ClockEdgeKind) : XStateW W :=
  match kind with
  | .none => s.data
  | .rise => fun j => xStep (s.data j) (clockToSkidInput i j)
  | .unknown =>
      fun j =>
        { reg := mux4 .x (i.din j) (s.data j).reg,
          underRst := false,
          muxX := false }

def clockStep {W : Nat} (s : ClockState W) (i : ClockInput W) : ClockState W :=
  let gclk := clockGatedClk i.clk s.enQ
  { enQ := clockLatchNext i.clk i.en s.enQ
    clkQ := gclk
    data := clockDataNext s i (clockEdgeKind s.clkQ gclk i.glitch) }

def clockInit (W : Nat) : ClockState W where
  enQ := .zero
  clkQ := .zero
  data := fun _ => { reg := .zero, underRst := false, muxX := false }

def clockCircuit (W : Nat) : SeqCircuit (ClockState W) (ClockInput W) (XStateW W) where
  init := clockInit W
  next := fun s i => clockStep s i
  out := fun s => s.data

def clockFreeStreamSpec {W : Nat} (j : Fin W) (d : Bool) :
    StreamSpec (ClockInput W) (XStateW W) :=
  fun inp t => xFreeStreamSpec j d (fun n => clockToSkidInput (inp n)) t

def clockXStream {W : Nat} (j : Fin W) : Nat → ClockInput W
  | 0 =>
      { clk := .zero, en := .x, glitch := false, din := fun _ => .zero }
  | n + 1 =>
      if n = 0 then
        { clk := .one, en := .zero, glitch := false,
          din := fun k => if k = j then .one else .zero }
      else
        { clk := .zero, en := .zero, glitch := false, din := fun _ => .zero }
```

Why this is not a one-step / frozen-wrapper re-skin:

1. `clockStep` has independent state-variable groups: enable latch `enQ`,
   previous gated-clock level `clkQ`, and the `W`-lane data vector `data`.
   `enQ` updates from the latch phase of `(clk, en, enQ)`; `data` updates from
   the registered edge classification `clockEdgeKind s.clkQ gclk glitch` using
   the *previous* state `s.enQ` and `s.clkQ`; `clkQ` records the current gated
   clock level.
2. Two new clock-boundary-specific known→`.x` transitions do not exist in
   frozen absorbing `xStep`: (a) ICG latch transparency/unknown-phase known→`.x`
   in `clockLatchNext`; (b) unknown gated clock or glitch old/new merge
   `mux4 .x new old` in `clockDataNext` tainting only differing known lanes.
3. Persistence is a forall-input multi-cycle statement over this latch /
   edge-history / data FSM, with `.x` preserved across no-edge hold, rising
   `xStep` capture, and unknown/glitch `mux4` merge branches; not pointwise
   `xStepW` re-application and not the #87 Stage 0 unadopted 1-step ICG
   proposal.
4. Low-phase masking uses frozen `and4 .zero .x = .zero` (no blanket taint on
   unknown enable when clock is known low); high phase holds the latch; a known
   low-phase enable clear leaves already-`.x` data `.x`.
5. The headline witness uses only a single cycle-0 low-phase enable `.x`
   sample (all `din` known); the latch becomes unknown, the gated clock becomes
   unknown in cycle 1, and the unknown-edge merge produces target `.x` at
   cycle 2 while the latch clears to known at cycle 3 and the target persists.

## Witness trajectory (key calculation)

For `inp = clockXStream j` (trace `run` / `eval`; `eval t = out (run t)`):

- `run 0 = clockInit W`: `enQ = .zero`, `clkQ = .zero`, every lane `.zero`.
- `run 1 = clockStep (clockInit W) (inp 0)` (`clk=.zero, en=.x,
  glitch=false, din all .zero`):
  `gclk = and4 .zero .zero = .zero`; `enQ := clockLatchNext .zero .x .zero
  = .x`; `edgeKind (.zero, .zero, false) = .none`; data holds all `.zero`;
  state 1 has `enQ = .x`, `clkQ = .zero`, all lanes `.zero`.
- `run 2 = clockStep (run 1) (inp 1)` (`clk=.one, en=.zero, glitch=false,
  din j=.one, other din=.zero`):
  `gclk = and4 .one .x = .x`; `edgeKind (.zero, .x, false) = .unknown`;
  `enQ := clockLatchNext .one .zero .x = .x` (high hold);
  target lane `j`: old `.zero`, new `.one`, `mux4 .x .one .zero = .x`;
  every other lane `k ≠ j`: old `.zero`, new `.zero`,
  `mux4 .x .zero .zero = .zero`; `clkQ := .x`.
- `run 3 = clockStep (run 2) (inp 2)` (`clk=.zero, en=.zero, glitch=false,
  din all .zero`):
  `gclk = and4 .zero .x = .zero`; `edgeKind (.x, .zero, false) = .none`;
  `enQ := clockLatchNext .zero .zero .x = .zero`; data holds (target `.x`,
  clean lanes `.zero`); `clkQ := .zero`.
- Cycles `≥ 2` inputs are all known low with `en=.zero`, `glitch=false`,
  `din=.zero`; from `run 3` the state has `enQ=.zero, clkQ=.zero, data target
  .x/others .zero`, so `gclk=.zero`, edge `.none`, data holds inductively.
  `eval inp (3 + l)` at target `j` is `.x` for all `l`; clean neighbour lanes
  remain known `.zero` throughout the witness.
- Ideal spec: `clockFreeStreamSpec j false inp 3` transports
  `xFreeStreamSpec` along `clockToSkidInput`; at cycle 3 `din j = .zero`
  (known), so `xTopObs j (...) = 0`. Circuit at `3 + l` has `xTopObs j = 1`
  (`xTopObs_reg_x_eq_one`). Gap exactly 1.

## Lemma DAG (leaf-first)

```
L0  defs (new module only, importing XStickyLatency; frozen names verbatim)
      ClockInput / ClockState / ClockEdgeKind / clockLatchNext /
      clockGatedClk / clockEdgeKind / clockToSkidInput / clockDataNext /
      clockStep / clockInit / clockCircuit / clockFreeStreamSpec /
      clockXStream
      (frozen reused: FourState / and4 / mux4 / SkidInput4 / XState /
       XStateW / SkidInput4W / xStep / xStepW / xDet / xTopObs /
       xFreeStreamSpec / xTopObs_reg_x_eq_one / SeqCircuit / LatencyRefines /
       StreamSpec)
    |
L1  clock_x_icg_unknown_enable_taint                   (ICG latch leaf)
      clk = .zero → en = .x → enQ known →
      (clockStep s i).enQ = .x
      proof: unfold clockLatchNext transparent branch with clk=.zero, en=.x.
      New known→.x transition absent from frozen absorbing xStep.
    |
L1b clock_x_icg_unknown_phase_taint                    (ICG unknown-phase leaf)
      clk = .x ∨ clk = .z → en = .zero → enQ = .one →
      (clockStep s i).enQ = .x
      proof: clockLatchNext unknown-phase merge conflicting known branches.
    |
L2  clock_x_unknown_gclk_taints_data                   (gated-clock taint leaf)
      clockGatedClk i.clk s.enQ = .x → old reg = .one → din j = .zero →
      ((clockStep s i).data j).reg = .x
      proof: gclk=.x forces clockEdgeKind=.unknown regardless glitch;
      clockDataNext unknown branch mux4 .x .zero .one = .x.
    |
L2b clock_x_glitch_taints_known_data                   (glitch leaf)
      glitch = true → old reg = .one → din j = .zero →
      ((clockStep s i).data j).reg = .x
      proof: clockEdgeKind glitch branch = .unknown;
      clockDataNext unknown branch mux4 .x .zero .one = .x.
    |
L2c clock_x_merge_taints_only_differing_lane           (target/clean separation)
      edgeKind = .unknown → j ≠ k → old j=.one, new j=.zero →
      old k=.one, new k=.one →
      next j reg = .x ∧ next k reg = .one
      proof: clockDataNext unknown branch; mux4 differing vs equal branches.
    |
L3  clock_x_low_phase_masks_unknown_enable             (masking leaf)
      clk = .zero → enQ = .x → glitch = false → current j reg ≠ .x →
      clockGatedClk i.clk s.enQ = .zero ∧
      edgeKind = .none ∧ next j reg = old reg ∧ next j reg ≠ .x
      proof: frozen and4 .zero .x = .zero; clockEdgeKind known-low none;
      clockDataNext none holds s.data.
    |
L3b clock_x_latch_holds_high_phase                     (high-phase hold leaf)
      clk = .one → enQ known → clkQ known → glitch = false →
      (clockStep s i).enQ = s.enQ ∧ next enQ known ∧
      edgeKind s.clkQ (clockGatedClk i.clk s.enQ) i.glitch ≠ .unknown
      proof: clockLatchNext high branch hold; and4 .one known = known;
      clockEdgeKind known/known/false is none or rise, never unknown.
    |
L3c clock_x_latch_clears_data_stays_x                  (mode/data separation)
      clk = .zero → en known → current j reg = .x →
      (next enQ = .zero ∨ next enQ = .one) ∧ next j reg = .x
      proof: transparent low latch assigns known en; clockDataNext preserves
      .x in none/rise/unknown branches (mux4 .x new .x = .x).
    |
L4  internal one-step preservation
      clockStep_preserves_x : old j reg = .x → next j reg = .x
      proof: case split on edge kind; none holds, rise uses frozen xStep hold
      on old .x, unknown uses mux4 .x new .x = .x.
    |
L5  clock_x_sticky_persistence                         (seed first lemma)
      ∀ inp t k j, eval inp t j reg = .x → eval inp (t + k) j reg = .x
      proof: induction on k using L4 / clockStep_preserves_x; Nat.add_assoc.
    |
L6  internal witness base at cycle 3
      run 1 enQ=.x, clkQ=.zero, data all .zero;
      run 2 enQ=.x, clkQ=.x, data target j=.x others .zero;
      run 3 enQ=.zero, clkQ=.zero, data target j=.x others .zero
      (Fin/if case for target j).
    |
L7  clockXStream_x_at_eval
      ∀ l, eval (clockXStream j) (3 + l) j reg = .x
      proof: L6 base at cycle 3 + L5 persistence from t=3, k=l.
    |
L7b clockXStream_spec_zero
      xTopObs j (clockFreeStreamSpec j false (clockXStream j) 3) = 0
      proof: unfold transport, stream cycle 3 has known din all .zero;
      xFreeStreamSpec known zero, xDet cst false, xTopObs 0.
    |
L8  clockFreeStreamSpec_apply
      clockFreeStreamSpec j d inp t =
        xFreeStreamSpec j d (fun n => clockToSkidInput (inp n)) t
      proof: rfl (definitional transport, never a weakening).
    |
L9  clock_x_nonvacuous                                (G4/F2 witness, W = 2)
      ∃ inp : Nat → ClockInput 2,
        eval inp 3 0 reg = .x ∧ eval inp 3 1 reg = .zero ∧
        run inp 3 enQ = .zero ∧
        xTopObs 0 (clockFreeStreamSpec 0 false inp 3) = 0 ∧
        xTopObs 0 (eval inp 3) = 1 ∧ xTopObs 1 (eval inp 3) = 0
      proof: witness clockXStream 0; L7 at l=0; L6 for clean neighbour;
      L7b for ideal; frozen xTopObs_reg_x_eq_one for target; clean full
      state gives xTopObs 0.
    |
L10 clock_x_unbounded_persistence
      ∀ B, ∃ inp k, B < k ∧ eval inp (3 + k) j reg = .x
      proof: inp := clockXStream j, k := B + 1, L7 at l = B + 1.
    |
L11 clockGate_blocks_latencyRefines                    (headline)
      ∀ W≥1 j l ε<1, ¬ LatencyRefines (xTopObs j) ε l
        (clockCircuit W) (clockFreeStreamSpec j false)
      proof: bound at (clockXStream j, t=3): circuit obs at 3+l is 1
      (xTopObs_reg_x_eq_one + L7), ideal obs at cycle 3 is 0 (L7b);
      gap 1 <= ε contradicts hε by norm_num + linarith.
```

Frozen lemmas consumed (source-grep verified): `xTopObs` / `xFreeStreamSpec`
/ `xTopObs_reg_x_eq_one` (XStickyLatency:54,60,102), `XState` / `xStep` /
`xDet` (StatefulXDetector:28,52,76), `XStateW` / `SkidInput4W` / `xStepW`
(StatefulXDetectorWidth:28-32), `SeqCircuit.eval` / `run` / `invariant_holds`
(Core/Circuit:12-34), `LatencyRefines` / `StreamSpec`
(Core/LatencyRefinement:44,52), `FourState` / `and4` / `mux4` / `SkidInput4`
(XFreeRefinement:24,64,157). Frozen `xStep` is `.x`-absorbing and never
generates `.x` from a known input, so it is used only for ordinary rising-edge
capture; the ICG latch taint and unknown/glitch old/new merge taint live in
the new `clockLatchNext` / `clockDataNext` definitions. Any Stage 3 attempt to
route those transitions through frozen `xStep` or pointwise `xStepW`
triggers F1.

## Decision nodes (falsifier-tied)

- **After L1–L4 (G3 mid-check):** do at least two of the standalone F1
  contents survive: mode/data state separation
  (`clock_x_latch_clears_data_stays_x`), ICG latch known→`.x` transitions
  (`clock_x_icg_unknown_enable_taint` / `clock_x_icg_unknown_phase_taint`),
  unknown gclk/glitch merge differing-lane taint with clean-neighbour save
  (`clock_x_unknown_gclk_taints_data` /
  `clock_x_glitch_taints_known_data` /
  `clock_x_merge_taints_only_differing_lane`), forall-input multi-cycle
  persistence (`clock_x_sticky_persistence`)? If the model collapses to
  one-step mux unfolding / pointwise frozen `xStepW` re-application /
  #87 Stage 0 unadopted 1-step ICG proposal / fewer than two survive → F1
  kill/escalate.
- **After L9:** faithfulness/vacuity self-check at W = 2 — target lane 0
  `.x` at cycle 3 via unknown cycle-0 low-phase enable and unknown cycle-1
  gated clock merge, clean neighbour lane 1 `.zero`, latch `enQ = .zero`,
  ideal 0, circuit top 1/0; low-phase masking leaf also satisfiable; missing
  witness or blanket over-taint → F2 stop.
- **After L11:** headline witness must be the explicit `clockXStream j` (all
  functional `din` known; only the cycle-0 low-phase enable boundary sample
  `.x`); gap 1 at t=3; no #85/#87/#89/#90/#95/#96 re-skin, no #87 1-step ICG
  re-skin; no full Verilog clock/X physics, real ICG cell, fairness/liveness
  or resolution-after-window claim. Else escalate (F3) or abort on live-found
  duplicate.
- **Any point:** if a step needs an off-limits edit, a redefinition of
  `xTopObs` / `xFreeStreamSpec`, a new pin/cost API, a non-definitional
  weakening of `clockFreeStreamSpec`, or full Verilog X / clock timing
  semantics → F3 stop and escalate.

## G3 plan

1. Create `SilicaMine/Spec/XClockGate.lean` with L0–L11 in DAG order; close
   each lemma before moving up (leaf-first; module-level `lake build
   SilicaMine.Spec.XClockGate` per layer; never full `lake build`; sequential
   rebuild if memory pressure requires). The Stage 2 feasibility probe at
   `/tmp/opencode/clock-probe/ClockProbe.lean` (not committed) already closed
   all fifteen statements with ordinary kernel proofs and exit 0.
2. Zero `sorry`/`admit`/custom axiom; escalation after 3 stalled retries on
   one lemma (`STUCK: <file> <lemma> <error>`).
3. Wire anchors: one import line at EOF of `SilicaMine.lean`, one
   `#print axioms` block at EOF of `scripts/check_axioms.lean` (append
   sequentially after any other task anchor). No frozen file edited.

## G4 plan

1. `audit/vacuity.lean`: instantiate W=2 via `clock_x_nonvacuous` /
   `clockXStream 0` showing cycle-3 target `.x`, clean neighbour `.zero`,
   `enQ = .zero`, ideal observation 0, top observations 1/0; also instantiate
   `clock_x_icg_unknown_enable_taint`, `clock_x_icg_unknown_phase_taint`,
   `clock_x_unknown_gclk_taints_data`, `clock_x_glitch_taints_known_data`,
   `clock_x_merge_taints_only_differing_lane`,
   `clock_x_low_phase_masks_unknown_enable`,
   `clock_x_latch_holds_high_phase`, `clock_x_latch_clears_data_stays_x` on
   non-vacuous W=2 states, and multi-cycle persistence at 3 + l beyond a
   bound B.
2. Mutants (4 targets in contract.json): low-phase enable no taint, unknown
   edge no merge, sticky clears, low-phase no mask — each must FAIL
   `lake env lean`; plus ≥1 reviewer `indep_*.lean` mutant authored from the
   contract only.
3. `scripts/crosscheck/x-clock-gate.py`: exact-arithmetic Python standard
   library re-implementation of FourState / XState / ClockInput /
   ClockEdgeKind / ClockState / clockStep FSM at W=2 and W=3 over
   all-known/adversarial streams, taint/mask/merge/mode-separation leaves,
   unbounded persistence checkpoints, observation gap 1 for ε=1/2, 9/10;
   sabotage variants corresponding to all four mutants must fail; ends with
   `Checker.finish()` emitting JSON report.
4. Axiom audit vs `[propext, Classical.choice, Quot.sound]`; independent
   faithfulness review (ICG FSM genuine, latch transparency/hold/unknown-phase
   and unknown-gclk/glitch old/new merge known→`.x` taint not absorbing `xStep`
   re-skin, state separation, warn: no #73/#85/#87/#89/#90/#95/#96 re-skin, no
   #87 1-step ICG re-skin, no full Verilog clock/X/fairness/
   resolution-after-window/physics/RTL claims).

## G5 plan

Merge to main; `bash scripts/verify.sh` exit 0; record module SHA-256 in
`research/logs/proof_log.jsonl`; refresh indexes/dashboard via controller
(this Stage 2 task builds no index and does not touch the other process's
uncommitted `docs/paper_radar.md`, `research/seeds.jsonl`,
`research/logs/auto_refill.jsonl`, nor any other task's branch/worktree).
Keep corpus counts 972/1629/90 and Paper 9 / artifact-v1.6 intact.

# Blueprint — `x-dft-scan` (issue #96, DFT / scan boundary × X)

Status: Stage 2 (G0–G2 document + typecheck sketch). Classification:
**REFORMALIZATION / artifact extension** (library / benchmark / engineering).
No mathematical novelty claimed. The frozen signatures in
`research/tasks/x-dft-scan/sketches/Skeleton.lean` typecheck with
`lake env lean` exit 0 (`sorry` warnings only). A Stage 2 feasibility probe
`/tmp/opencode/DftProbe.lean` (not committed) closed all eleven frozen
statements including the headline with exit 0 using only frozen imports and
new-module definitions.

## Public claim

A DFT scan-boundary state machine over frozen `XStateW W` separates a
registered scan-enable mode state `seQ` from the scan-chain data registers
`chain`; unknown registered scan-enable selection (`seQ = .x`) merges known
shift/functional branches via frozen `mux4` and taints a known chain cell to
`.x` (a new known→`.x` transition absent from frozen absorbing `xStep`); in
scan mode `.one` an `.x` cell bleeds along the shift chain into the next
known cell; known scan-enable updates the mode independently while already
`.x` chain data persists; every chain-cell `.x` persists for every input
stream and every later cycle (`∀ inp t k`); and on the explicit witness stream
`dftXSelectStream j` (all functional/scan-in data known; only the cycle-0
scan-enable boundary sample `.x`) the frozen transported X-free ideal observes
0 at cycle 2 while the circuit observes 1 at `2 + l`, blocking every sub-unity
`LatencyRefines` claim with observation gap exactly 1.

## Frozen new definitions (new module `SilicaMine.Spec.XDftScan` only)

```
structure DftInput (W : Nat) where
  scanEn : FourState            -- scan-enable boundary control
  sin    : FourState            -- serial scan-in
  din    : Fin W → FourState    -- functional data per scan cell

structure DftState (W : Nat) where
  seQ   : FourState             -- registered scan-enable / mode state
  chain : XStateW W             -- scan-chain data registers

def dftShiftSource (W : Nat) (s : DftState W) (i : DftInput W) (j : Fin W) : FourState :=
  if j.val = 0 then i.sin
  else (s.chain ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩).reg

def dftStep (W : Nat) (s : DftState W) (i : DftInput W) : DftState W :=
  { seQ := i.scanEn
    chain := fun j =>
      if (s.chain j).reg = .x then
        { reg := .x, underRst := false, muxX := false }
      else
        { reg := mux4 s.seQ (dftShiftSource W s i j) (i.din j),
          underRst := false, muxX := false } }

def dftInit (W : Nat) : DftState W :=
  { seQ := .zero
    chain := fun _ => { reg := .zero, underRst := false, muxX := false } }

def dftCircuit (W : Nat) : SeqCircuit (DftState W) (DftInput W) (XStateW W) :=
  { init := dftInit W ; next := fun s i => dftStep W s i ; out := fun s => s.chain }

def dftToSkidInput {W : Nat} (i : DftInput W) : SkidInput4W W :=
  fun j => { inValid := .one, inData := i.din j, outReady := .one }

def dftFreeStreamSpec {W : Nat} (j : Fin W) (d : Bool) :
    StreamSpec (DftInput W) (XStateW W) :=
  fun inp t => xFreeStreamSpec j d (fun n => dftToSkidInput (inp n)) t

def dftXSelectStream {W : Nat} (j : Fin W) : Nat → DftInput W
  | 0       => scanEn := .x,     sin := .zero, din := all .zero
  | n + 1   => if n = 0 then
                 scanEn := .zero, sin := .zero, din j := .one, other din := .zero
               else
                 scanEn := .zero, sin := .zero, din := all .zero
```

Why this is not a one-step / frozen-wrapper re-skin:

1. `dftStep` has independent state-variable groups: registered mode `seQ`
   versus the `W`-cell chain vector; `seQ` is sampled from `i.scanEn`,
   while each chain cell is updated from the *previous* registered mode
   `s.seQ` and the *previous* chain predecessors (`dftShiftSource`).
2. Two new DFT-specific known→`.x` transitions do not exist in frozen
   absorbing `xStep`: (a) `mux4 .x .zero .one = .x` unknown-select taint;
   (b) scan-shift X-bleed from chain cell `j` to cell `j + 1` in `seQ = .one`.
3. Persistence is a forall-input multi-cycle statement over this mode/chain
   FSM, with the `.x` hold branch in `dftStep` preserved across all mode,
   functional/shift and unknown-select branches.
4. The headline witness uses only a single boundary scan-enable `.x` sample
   at cycle 0 (all `din`/`sin` known); the X is generated at cycle 2 by the
   unknown registered mode merge after the mode was latched, not injected into
   a cell at cycle 0 by an input data `.x`.

## Witness trajectory (key calculation)

For `inp = dftXSelectStream j` (trace `run` / `eval`; `eval t = out (run t)`):

- `run 0 = dftInit W`: `seQ = .zero`, every cell `.zero`.
- `run 1 = dftStep (dftInit W) (inp 0)`:
  `s.seQ = .zero`, `din = all .zero`, so every cell stays known `.zero`
  (`mux4 .zero _ .zero = .zero`); `seQ := (inp 0).scanEn = .x`.
- `run 2 = dftStep (run 1) (inp 1)`:
  `s.seQ = .x`; for target `j`, `dftShiftSource = .zero` (cell 0 uses
  `sin = .zero`; cell `j > 0` uses predecessor cell `.zero`) and
  `din j = .one`, so `mux4 .x .zero .one = .x`. For every other cell `k`,
  `din k = .zero` and the predecessor cell at `run 1` is `.zero`, so
  `mux4 .x .zero .zero = .zero` (equal branches stay known). `seQ := .zero`.
- `run 3 = dftStep (run 2) (inp 2)`: `s.seQ = .zero`; target cell `j`
  currently `.x` is held `.x`; other cells sample `din = .zero` (functional
  mode) and stay `.zero`; `seQ := .zero`.
- Inductively `eval inp (2 + l)` at target `j` is `.x` for all `l`; clean
  neighbour cell `k ≠ j` remains known `.zero` for the whole witness.
- Ideal spec: `dftFreeStreamSpec j false inp 2` transports `xFreeStreamSpec`
  along `dftToSkidInput`; at cycle 2 `din j = .zero` (known), so
  `xTopObs j (...) = 0`. Circuit at `2 + l` has `xTopObs j = 1`
  (`xTopObs_reg_x_eq_one`). Gap exactly 1.

## Lemma DAG (leaf-first)

```
L0  defs (new module only, importing XStickyLatency; frozen names verbatim)
      DftInput / DftState / dftShiftSource / dftStep / dftInit /
      dftCircuit / dftToSkidInput / dftFreeStreamSpec / dftXSelectStream
      (frozen reused: FourState / mux4 / SkidInput4 / XState / XStateW /
       SkidInput4W / xStep / xStepW / xDet / xTopObs / xFreeStreamSpec /
       xTopObs_reg_x_eq_one / SeqCircuit / LatencyRefines / StreamSpec)
    |
L1  dft_x_scan_enable_taint                           (new transition leaf)
      s.seQ = .x → (s.chain j).reg ≠ .x →
      dftShiftSource W s i j = .zero → i.din j = .one →
      ((dftStep W s i).chain j).reg = .x
      proof: dftStep else-branch (hcur), seQ=.x, source=.zero, din=.one,
      frozen mux4 .x .zero .one = .x. Absent from frozen absorbing xStep.
    |
L2  dft_x_shift_bleeds_next_cell                     (X-bleed leaf)
      k.val = j.val + 1 → s.seQ = .one → (s.chain j).reg = .x →
      (s.chain k).reg ≠ .x → ((dftStep W s i).chain k).reg = .x
      proof: k.val ≠ 0, predecessor index (k.val - 1) = j (Fin.ext + omega),
      dftShiftSource k = chain j reg = .x; hcur; mux4 .one .x _ = .x.
    |
L3  dft_x_mode_separation                            (state separation)
      (i.scanEn = .zero ∨ i.scanEn = .one) → (s.chain j).reg = .x →
      (dftStep W s i).seQ = i.scanEn ∧
      ((dftStep W s i).seQ = .zero ∨ (dftStep W s i).seQ = .one) ∧
      ((dftStep W s i).chain j).reg = .x
      proof: unfold dftStep; seQ := i.scanEn; hold branch fires from hx.
    |
L3b dft_functional_mode_samples_din                  (mode behavior leaf)
      s.seQ = .zero → (s.chain j).reg ≠ .x →
      ((dftStep W s i).chain j).reg = i.din j
      proof: unfold; hcur; mux4 .zero _ (din) = din.
    |
L4  internal one-step hold
      dftCircuit_hold_step :
        eval inp t j reg = .x → eval inp (t + 1) j reg = .x
      proof: eval/run unfold; dftStep hold branch on current chain j reg.
    |
L5  dft_x_sticky_persistence                          (seed first lemma)
      ∀ inp t k j, eval inp t j reg = .x → eval inp (t + k) j reg = .x
      proof: induction on k using L4; Nat.add_assoc for t + (k+1).
    |
L6  internal witness evaluation
      run 1 seQ = .x, chain all .zero; run 2 seQ = .zero, chain target j = .x,
      other cells .zero (Fin cases for j.val = 0 vs > 0; mux4 constants).
    |
L7  dftXSelectStream_x_at_eval
      ∀ l, eval (dftXSelectStream j) (2 + l) j reg = .x
      proof: L6 step at cycle 2 + L5 persistence from t=2, k=l.
    |
L8a dftXSelectStream_spec_zero
      xTopObs j (dftFreeStreamSpec j false (dftXSelectStream j) 2) = 0
      proof: unfold transport, stream cycle 2 has known din .zero;
      xFreeStreamSpec known zero, xDet cst false, xTopObs 0.
    |
L8b dftFreeStreamSpec_apply
      dftFreeStreamSpec j d inp t =
        xFreeStreamSpec j d (fun n => dftToSkidInput (inp n)) t
      proof: rfl (definitional transport, never a weakening).
    |
L9  dft_x_nonvacuous                                  (G4/F2 witness, W = 2)
      ∃ inp : Nat → DftInput 2,
        eval inp 2 0 reg = .x ∧ eval inp 2 1 reg = .zero ∧
        run inp 2 seQ = .zero ∧
        xTopObs 0 (dftFreeStreamSpec 0 false inp 2) = 0 ∧
        xTopObs 0 (eval inp 2) = 1 ∧ xTopObs 1 (eval inp 2) = 0
      proof: witness dftXSelectStream 0; L7 at l=0; L6 for clean neighbour;
      L8a for ideal; frozen xTopObs_reg_x_eq_one for target; clean full
      state gives xTopObs 0.
    |
L10 dft_x_unbounded_persistence
      ∀ B, ∃ inp k, B < k ∧ eval inp (2 + k) j reg = .x
      proof: inp := dftXSelectStream j, k := B + 1, L7 at l = B + 1.
    |
L11 dftScan_blocks_latencyRefines                       (headline)
      ∀ W≥1 j l ε<1, ¬ LatencyRefines (xTopObs j) ε l
        (dftCircuit W) (dftFreeStreamSpec j false)
      proof: bound at (dftXSelectStream j, t=2): circuit obs at 2+l is 1
      (xTopObs_reg_x_eq_one + L7), ideal obs at cycle 2 is 0 (L8a);
      gap 1 <= ε contradicts hε by norm_num + linarith.
```

Frozen lemmas consumed (grep-verified in source): `xTopObs` /
`xFreeStreamSpec` / `xTopObs_reg_x_eq_one` (XStickyLatency:54,60,102),
`XState` / `xStep` / `xDet` (StatefulXDetector:28,52,76), `XStateW` /
`SkidInput4W` / `xStepW` (StatefulXDetectorWidth:28-32), `SeqCircuit.eval` /
`run` / `invariant_holds` (Core/Circuit:12-34), `LatencyRefines` /
`StreamSpec` (Core/LatencyRefinement:44,52), `FourState` / `mux4` /
`SkidInput4` (XFreeRefinement:24,64,157). Frozen `xStep` is `.x`-absorbing
and never generates `.x` from a known input, so it is not used for DFT
unknown-select taint or shift bleed; it is substrate/contrast only. Any
Stage 3 attempt to route the taint/bleed through frozen `xStep` triggers F1.

## Decision nodes (falsifier-tied)

- **After L1–L4 (G3 mid-check):** do at least two of the standalone F1
  contents survive: mode/chain state separation (`dft_x_mode_separation`),
  unknown-select taint (`dft_x_scan_enable_taint`), shift bleed
  (`dft_x_shift_bleeds_next_cell`), forall-input multi-cycle persistence
  (`dft_x_sticky_persistence`)? If the model collapses to one-step mux
  unfolding / pointwise frozen `xStepW` re-application or fewer than two
  survive → F1 kill/escalate.
- **After L9:** faithfulness/vacuity self-check at W=2 — target chain 0 `.x`
  at cycle 2 via unknown registered scan-enable, clean neighbour 1 `.zero`,
  seQ `.zero`, ideal 0, circuit top 1/0; missing witness → F2 stop.
- **After L11:** headline witness must be the explicit `dftXSelectStream j`
  (all functional/scan-in data known; only the cycle-0 boundary scan-enable
  sample `.x`); gap 1 at t=2; no #85/#87/#89/#90/#95 re-skin; no ATPG/compactor
  or resolution-after-window claim. Else escalate (F3) or abort on live-found
  duplicate.
- **Any point:** if a step needs an off-limits edit, a redefinition of
  `xTopObs`/`xFreeStreamSpec`, a new pin/cost API, a non-definitional weakening
  of `dftFreeStreamSpec`, or full Verilog X / physical DFT timing semantics →
  F3 stop and escalate.

## G3 plan

1. Create `SilicaMine/Spec/XDftScan.lean` with L0–L11 in DAG order; close each
   lemma before moving up (leaf-first; module-level `lake build
   SilicaMine.Spec.XDftScan` per layer; never full `lake build`; sequential
   rebuild if memory pressure requires).
2. Zero `sorry`/`admit`/custom axiom; escalation after 3 stalled retries on
   one lemma (`STUCK: <file> <lemma> <error>`).
3. Wire anchors: one import line at EOF of `SilicaMine.lean`, one
   `#print axioms` block at EOF of `scripts/check_axioms.lean` (append
   sequentially after any other task anchor). No frozen file edited.

## G4 plan

1. `audit/vacuity.lean`: instantiate W=2 via `dft_x_nonvacuous` /
   `dftXSelectStream 0` showing cycle-2 target `.x`, clean neighbour `.zero`,
   seQ `.zero`, ideal observation 0, top observations 1/0; also instantiate
   `dft_x_scan_enable_taint`, `dft_x_shift_bleeds_next_cell` on a non-vacuous
   W=2 state, `dft_x_mode_separation`, `dft_functional_mode_samples_din`, and
   multi-cycle persistence at 2 + l beyond a bound B.
2. Mutants (4 targets in contract.json): unknown scan-enable no taint, sticky
   clears, shift no bleed, seQ not registered/combinational — each must FAIL
   `lake env lean`; plus ≥1 reviewer `indep_*.lean` mutant authored from the
   contract only.
3. `scripts/crosscheck/x-dft-scan.py`: exact-arithmetic (fractions) Python
   standard-library re-implementation of FourState / XState / DftInput /
   DftState / dftStep FSM at W=2 and W=3 over all-known/adversarial streams,
   taint/bleed/mode-separation leaves, unbounded persistence checkpoints,
   observation gap 1 for ε=1/2, 9/10; sabotage variants corresponding to all
   four mutants must fail; ends with `Checker.finish()` emitting JSON report.
4. Axiom audit vs `[propext, Classical.choice, Quot.sound]`; independent
   faithfulness review (DFT FSM genuine, unknown-select known→`.x` taint and
   shift bleed not absorbing `xStep` re-skin, mode/chain state separation,
   warn: no #73/#85/#87/#89/#90/#95 re-skin, no ATPG/compactor/full Verilog
   X/fairness/resolution-after-window/physics claims).

## G5 plan

Merge to main; `bash scripts/verify.sh` exit 0; record module SHA-256 in
`research/logs/proof_log.jsonl`; refresh indexes/dashboard via controller
(this Stage 2 task builds no index and does not touch the other process's
uncommitted `docs/paper_radar.md`, `research/seeds.jsonl`,
`research/logs/auto_refill.jsonl`, nor the concurrent `#95` worktree/branch).
Keep corpus counts 972/1629/90 and Paper 9 / artifact-v1.6 intact.

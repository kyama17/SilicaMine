# Blueprint — `x-power-retention` (issue #90, power-domain / retention boundary × X)

New module (Stage 3): `SilicaMine/Spec/XPowerRetention.lean`, importing
`SilicaMine.Spec.XStickyLatency` (frozen #73) which transitively supplies
`XState`, `xStep`, `xDet`, `xReset`, `XStateW`, `SkidInput4W`, `xStepW`,
`xTopObs`, `xFreeStreamSpec`, `xTopObs_reg_x_eq_one`, `SeqCircuit`,
`LatencyRefines`, `StreamSpec` and the frozen `FourState` layer. Nothing
frozen is edited, redefined or restated. The seed's #85 G0-killed one-step
isolation clamp re-skin is NOT adopted; this task freezes a genuine multi-phase
save→off→restore power-domain state machine.

The G2 skeleton (`sketches/Skeleton.lean`, namespace
`SilicaMine.Spec.Skeleton`) typechecks with `set_option autoImplicit false`
(exit 0, `sorry` warnings only; 2026-12-15). The Stage 3 module uses namespace
`SilicaMine.Spec`. A Stage 2 feasibility probe in `/tmp/opencode/PowerProbe.lean`
(not committed) closed all ten frozen statements with exit 0 (only an
unused-hypothesis warning on `hknown`), using the internal `powerStickyInv`
invariant described below.

## Public claim

A multi-phase power-domain / retention state machine over frozen `XStateW W`
separates the mode FSM, retention-valid flag, per-cell retention mask,
retention shadow and live registers; on power-off it taints a known `.one`
non-retained live cell to `.x` while preserving retained neighbours; restore
reloads only retained cells from shadow and leaves lost cells `.x`; every lost
`.x` cell stays `.x` for every input stream and every later cycle (`∀inp ∀k`);
and against the frozen transported X-free ideal the explicit all-known
save→off→restore witness stream blocks every sub-unity `LatencyRefines` claim
with observation gap exactly 1.

## Lemma DAG (leaf-first)

```
L0  defs (new module only, importing XStickyLatency)
      inductive PowerMode := active | save | off | restore
      inductive PowerCmd  := run | save | off | restore
      structure PowerInput W := { cmd : PowerCmd, keep : Fin W → Bool,
                                 din : Fin W → FourState }
      structure PowerState W := { mode : PowerMode, shadowValid : Bool,
                                 retMask : Fin W → Bool, live : XStateW W,
                                 shadow : Fin W → FourState }
      def powerRetained s j : Prop := s.shadowValid = true ∧ s.retMask j = true
        (+ Decidable instance)
      def powerInit W := active, shadowValid false, no retained cells,
        live/shadow all known .zero
      def powerToSkidInput i : SkidInput4W W :=
        fun j => { inValid := .one, inData := i.din j, outReady := .one }
      def powerFreeStreamSpec j d : StreamSpec (PowerInput W) (XStateW W) :=
        fun inp t => xFreeStreamSpec j d
          (fun n => powerToSkidInput (inp n)) t
      def powerStep W s i :=
        match s.mode, i.cmd with
        | .active, .run      => live := xStepW s.live (powerToSkidInput i)
        | .active, .save     => mode := .save; shadowValid := true;
                                retMask := i.keep;
                                shadow := fun j => (s.live j).reg
        | .save, .off        => mode := .off;
                                live j := if powerRetained s j then s.live j
                                          else { reg := .x, underRst := false,
                                                 muxX := false }
        | .off, .restore     => mode := .restore;
                                live j := if powerRetained s j then
                                  { reg := s.shadow j, underRst := false,
                                    muxX := false } else s.live j
        | .restore, .run     => mode := .active;
                                live := xStepW s.live (powerToSkidInput i)
        | _, _               => s
      def powerCircuit W : SeqCircuit (PowerState W) (PowerInput W) (XStateW W)
        init := powerInit W ; next := powerStep W ; out s := s.live
      def powerLostStream j := cycle 0 run .one; cycle 1 save (keep k := k ≠ j);
        cycle 2 off; cycle 3 restore; cycles ≥ 4 run .one (all din .one)
      (frozen reused verbatim: XState / xStep / xDet / XStateW / SkidInput4W /
       xStepW / xTopObs / xFreeStreamSpec / xTopObs_reg_x_eq_one / SeqCircuit /
       LatencyRefines / StreamSpec)
    |
L1  powerOff_taints_known_to_x                         (new-transition leaf)
      s.mode = .save → i.cmd = .off → live j reg = .one →
      ¬ powerRetained s j → (powerStep W s i).live j reg = .x
      proof: unfold powerStep with mode/command equations, branch on
      powerRetained. Shows known→.x generation absent from frozen absorbing xStep.
    |
L2  powerOff_preserves_retained_neighbour
      s.mode = .save → i.cmd = .off → powerRetained s j →
      (powerStep W s i).live j = s.live j
      proof: unfold powerStep, if_pos hret. Target/neighbour separation at off.
    |
L3  powerSave_sets_retention_and_shadow
      s.mode = .active → i.cmd = .save →
      mode' = .save ∧ shadowValid' = true ∧ retMask' = i.keep ∧
      shadow' = fun j => (s.live j).reg ∧ live' = s.live
      proof: unfold powerStep. Mode/flag/shadow/live separation on save.
    |
L4  powerRestore_retained_only
      s.mode = .off → i.cmd = .restore →
      mode' = .restore ∧
      (powerRetained s j → live' j = { reg := s.shadow j, underRst := false,
                                       muxX := false }) ∧
      (¬ powerRetained s j → live' j = s.live j)
      proof: unfold powerStep, split if on powerRetained. Restore reloads
      retained cells from shadow only; lost cells stay .x.
    |
L5  power_x_sticky_persistence                         (seed first lemma)
      ∀ inp t k j, live reg = .x at eval inp t → live reg = .x at eval inp (t+k)
      proof: internal mode-indexed invariant powerStickyInv:
        match s.mode with
        | .active => True
        | .save => ∀ j, s.shadow j = (s.live j).reg
        | .off => ∀ j, (s.live j).reg = .x →
            ¬ powerRetained s j ∨ s.shadow j = .x
        | .restore => same off clause
      Prove init holds and powerStep preserves it across all 16 mode×command
      branches (save snapshots shadow so off's shadow = live when retained
      live is .x; off's else branch taints and satisfies ¬powerRetained;
      restore copies shadow which is .x under the invariant, or leaves lost
      live untouched). Then prove powerStep preserves live reg = .x under inv,
      and induct on k over SeqCircuit.run. Deliberately NOT pointwise frozen
      xStepW re-application.
    |
L6  power_x_unbounded_persistence
      ∀ B, ∃ inp k, B < k ∧ eval inp (4+k) j reg = .x
      proof: corollary of L7 with k = B+1 on powerLostStream j.
    |
L7  powerLostStream_x_at_eval
      ∀ l, eval (powerLostStream j) (4+l) j reg = .x
      proof: base at cycle 4 by unfolding four steps (run .one → save →
      off taint → restore) plus L5 at t = 4, k = l.
    |
L8  powerLostStream_spec_zero
      xTopObs j (powerFreeStreamSpec j false (powerLostStream j) 4) = 0
      proof: simp [powerFreeStreamSpec, xFreeStreamSpec, xTopObs, xDet,
      powerToSkidInput, powerLostStream] (cycle 4 din is known .one).
    |
L9  powerRetention_nonvacuous                         (G4/F2 witness at W=2)
      ∃ inp, run inp 4 mode = .restore ∧
        eval inp 4 0 reg = .x ∧ eval inp 4 1 reg = .one ∧
        xTopObs 0 (powerFreeStreamSpec 0 false inp 4) = 0 ∧
        xTopObs 0 (eval inp 4) = 1 ∧ xTopObs 1 (eval inp 4) = 0
      proof: witness powerLostStream 0; unfold 4 steps for mode and cell 1
      (.one from shadow snapshot), L7 for cell 0 (.x), L8 for spec 0,
      frozen xTopObs_reg_x_eq_one for cell 0 top observation 1; cell 1 known
      .one gives xTopObs 0.
    |
L10 powerRetention_blocks_latencyRefines              (headline)
      ∀ W≥1 j l ε<1, ¬ LatencyRefines (xTopObs j) ε l (powerCircuit W)
        (powerFreeStreamSpec j false)
      proof: bound at (powerLostStream j, t = 4): circuit obs at 4+l is 1
      (frozen xTopObs_reg_x_eq_one + L7) and spec obs at 4 is 0 (L8); gap 1
      ≤ ε contradicts hε by norm_num + linarith.
```

Frozen lemmas consumed (grep-verified in source): `xStep` / `xDet`
(StatefulXDetector:52,76), `XStateW` / `SkidInput4W` / `xStepW`
(StatefulXDetectorWidth:28-32), `xTopObs` (XStickyLatency:54),
`xFreeStreamSpec` (:60), `xTopObs_reg_x_eq_one` (:102), `SeqCircuit.eval` /
`run` (Core/Circuit:12-18), `LatencyRefines` (Core/LatencyRefinement:52),
`StreamSpec` (:44). Note: frozen `xStep` is `.x`-absorbing and never generates
`.x` from known input, so it is NOT used for power-off taint; it is only the
active/restore run sampler. A Stage 3 attempt to route power-off taint through
`xStep` triggers F1.

## Decision nodes (falsifier-tied)

- **After L5 (G3 mid-check):** do both the forall-input multi-cycle persistence
  and the mode/shadow/live state-separation theorems survive standalone
  (`power_x_sticky_persistence` via powerStickyInv across all mode×command
  branches, plus L1–L4)? If the only facts close by one-step unfolding or
  pointwise `xStepW` re-application without the independent persistence /
  state-separation / latency theorems, F1 triggers → escalate/KILL.
- **After L9:** faithfulness self-check at W = 2 — target cell 0 tainted known
  `.one`→`.x` and still `.x` after restore; retained neighbour cell 1 restored
  `.one` from shadow; mode `.restore`; ideal observation 0, circuit top
  observation 1/0; gap exactly 1. Missing witness → F2 stop.
- **After L10:** headline witness must be `powerLostStream j` (explicit
  all-known multi-phase stream, no input `.x`), with value-1 persistence from
  the power-off origin. Whole-array taint, UPF/physics or collision/uninit
  re-claim anywhere → F3 stop.
- **Any point:** if a step needs an off-limits file edit, a redefinition of
  frozen `xTopObs`/`xFreeStreamSpec`, a new pin/cost API, or electrical/analog
  power physics → F3, stop and escalate. A live-found mechanised FourState
  power-domain retention multi-phase persistence theorem → DUPLICATE abort.

## G3 plan

1. Create `SilicaMine/Spec/XPowerRetention.lean` with L0–L10 in DAG order;
   close each lemma before moving up (leaf-first; `lake build
   SilicaMine.Spec.XPowerRetention` per layer; module-level builds only, never
   full `lake build`).
2. Zero `sorry`/`admit`/custom axiom; escalation after 3 stalled retries on one
   lemma (`STUCK: <file> <lemma> <error>`).
3. Wire anchors: one import line at EOF of `SilicaMine.lean`, one `#print
   axioms` block at EOF of `scripts/check_axioms.lean` (append sequentially
   after any other task anchor). No frozen file edited.

## G4 plan

1. `audit/vacuity.lean`: instantiate W=2 via `powerRetention_nonvacuous` /
   `powerLostStream 0` showing saved→off known `.one`→`.x`, retained neighbour
   `.one` restored from shadow, mode `.restore`, gap 1 and xTopObs values; also
   exhibit multi-cycle persistence to 4+l and off taint leaf.
2. Mutants (3 targets in contract.json): no-taint off, off-taints-retained,
   save-no-shadow-snapshot — each must FAIL `lake env lean`; plus ≥1 reviewer
   `indep_*.lean` mutant authored from the contract only.
3. `scripts/crosscheck/x-power-retention.py`: exact-arithmetic (fractions)
   Python standard-library re-implementation of FourState / powerStep FSM and
   trajectory checks, sabotage variants must fail.
4. Axiom audit vs `[propext, Classical.choice, Quot.sound]`; independent
   faithfulness review (multi-phase FSM genuine, known→`.x` off taint not
   absorbing xStep re-skin, retained-neighbour/shadow separation, no UPF/analog
   physics).

## G5 plan

Merge to main; `bash scripts/verify.sh` exit 0; record module SHA-256 in
`research/logs/proof_log.jsonl`; refresh indexes/dashboard via controller
(this Stage 2 task builds no index, touches no ledger, and does not touch the
other process's uncommitted `docs/paper_radar.md`, `research/seeds.jsonl`,
`research/logs/auto_refill.jsonl`). Keep corpus counts 915/1535/84 intact.

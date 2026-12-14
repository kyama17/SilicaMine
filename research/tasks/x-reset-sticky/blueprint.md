# Blueprint — `x-reset-sticky` (issue #85, candidate 1)

New module (Stage 3): `SilicaMine/Spec/XResetSticky.lean`, importing
`SilicaMine.Spec.XStickyLatency` (for frozen `xTopObs` / `xFreeStreamSpec` /
`xTopObs_reg_x_eq_one`) plus the frozen detector/width/core substrate.
Nothing frozen is edited, redefined or restated.

## Lemma DAG (leaf-first)

```
L0  def xResetInitCircuit W
      init  := fun _ => { reg := .x, underRst := true, muxX := false }  -- xReset image
      next s i := fun j => xStepW s i j
      out s := s
    |
L1  xResetRelease_sticky_after_step        (1-bit leaf)
      (xStep (xReset s) i).reg = .x
      proof: frozen xReset_reg_is_x.1 + frozen xHold_step
    |
L2  xResetRelease_flag_clears_reg_stays_x  (1-bit flag/reg separation)
      (xStep (xReset s) i).underRst = false ∧ .reg = .x
      proof: frozen xStep_clear + L1
    |
L3  xResetInit_eval_one                    (width, circuit-level separation)
      ∀ inp j, ((eval inp 1) j).reg = .x ∧ ((eval inp 1) j).underRst = false
      proof: unfold SeqCircuit.eval/run once; init component is the xReset
      image; apply L1/L2 facts at component j (xStepW unfolds to xStep).
    |
L4  xResetInit_eval_reg_x_all              (∀inp persistence; F1 core theorem)
      ∀ inp k j, ((eval inp (1 + k)) j).reg = .x
      proof: induction on k over SeqCircuit.run; base = L3.1; step =
      frozen xHold_step_width at the run state (next = xStepW).
      NOT xSticky_until_clear_width: that lemma is about xRunW, whose init
      is known-zero, and needs an injection hypothesis — wrong trajectory.
    |
    +--> L5  xResetRelease_unbounded_persistence   (CDCForge contrast)
    |        ∀ B, ∃ inp k, B < k ∧ reg = .x at 1 + k
    |        proof: L4 at any fixed stream (all-known), k := B + 1.
    |
    +--> L6  xResetSticky_nonvacuous               (G4 witness, F2)
             ∃ inp, reg = .x at 1 + l ∧ xTopObs (spec inp 1) = 0
             proof: all-known stream; L4 + spec computation (inData .one
             => spec reg .one => xDet .cst ≠ .top => xTopObs = 0).
             NB: witness is all-known, NOT frozen xInjectStream.
    |
L7  xResetRelease_blocks_latencyRefines    (headline)
      ¬ LatencyRefines (xTopObs j) ε l (xResetInitCircuit W) (xFreeStreamSpec j false), ε < 1
      proof: apply the refinement bound at the all-known stream, t = 1:
      circuit obs at 1 + l is 1 (frozen xTopObs_reg_x_eq_one + L4),
      spec obs at 1 is 0 (L6 computation); gap 1 ≤ ε contradicts ε < 1
      (norm_num + linarith), mirroring frozen xSticky_blocks_latencyRefines.
```

Frozen lemmas consumed (all grep-verified in source): `xReset_reg_is_x`
(StatefulXDetector:123), `xHold_step` (:96), `xStep_clear` (:128),
`xHold_step_width` (StatefulXDetectorWidth:41), `xTopObs_reg_x_eq_one`
(XStickyLatency:102), `SeqCircuit.eval/run` (Core/Circuit).

## Decision nodes (falsifier-tied)

- **After L4 (G3 mid-check):** is `xResetInit_eval_reg_x_all` proved as a
  standalone ∀inp theorem (not by rewriting to `xSticky_until_clear_width`
  over `xRunW`)? If the only available proof route collapses the reset init
  into an injection into `xRunW`, F1 is triggered → escalate; count surviving
  F1 contents (separation L2/L3, contrast L5) before deciding KILL vs note.
- **After L7:** faithfulness self-check — headline witness must be the
  all-known stream with the reset init doing the work. If the proof imports
  `xInjectStream` / `xSticky_blocks_latencyRefines` as the witness mechanism,
  F1 kill applies (demote to note, no headline claim).
- **Any point:** if a step needs `.x` to clear after release, needs
  `xTopObs`/`xFreeStreamSpec` changed, or needs any off-limits edit → F3,
  stop and escalate. If a live prior-art check surfaces a mechanised
  FourState reset-release persistent-X theorem → DUPLICATE abort.

## G3 plan

1. Create `SilicaMine/Spec/XResetSticky.lean` with L0–L7 in DAG order;
   close each lemma before moving up (leaf-first, `lake build
   SilicaMine.Spec.XResetSticky` after each layer; module-level builds only).
2. Zero `sorry`/`admit`/custom `axiom`; escalation after 3 stalled retries
   on one lemma (`STUCK: <file> <lemma> <error>`).
3. Wire anchors: one import line at EOF of `SilicaMine.lean`, one
   `#print axioms` block at EOF of `scripts/check_axioms.lean`.

## G4 plan

1. `audit/vacuity.lean`: instantiate W = 2, j = 0, all-known stream; check
   reg = .x at 1 + l, xTopObs = 1 vs spec 0, and the cycle-1 flag/reg split.
2. Mutants (3 targets in contract.json): clear-after-release, known-init,
   no-gap observation — each must FAIL `lake env lean`; plus ≥1 reviewer
   `indep_*.lean` mutant authored from the contract only.
3. `scripts/crosscheck/x-reset-sticky.py`: exact-arithmetic trajectory check
   over all-known/all-X/alternating streams, sabotage variants must fail.
4. Axiom audit against `[propext, Classical.choice, Quot.sound]`;
   independent faithfulness review (∀inp reset-origin witness, frozen
   #73 observation/spec by import, no resolution-after-window claim).

## G5 plan

Merge to main; `bash scripts/verify.sh` exit 0; record module SHA-256 in
`research/logs/proof_log.jsonl`; refresh indexes/dashboard via controller
(this Stage 2 task builds no index and touches no ledger).

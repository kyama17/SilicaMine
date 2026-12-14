# Blueprint — `x-sram-collision` (issue #87, candidate A1)

New module (Stage 3): `SilicaMine/Spec/XSramCollision.lean`, importing
`SilicaMine.Spec.XStickyLatency` (frozen `xTopObs` / `xFreeStreamSpec` /
`xTopObs_reg_x_eq_one`) plus the frozen detector/width/core substrate.
Candidate B1 is KILLED at G0 (see `G0_novelty.md`); Stage 3 mines A1 only.
Nothing frozen is edited, redefined or restated. The G2 skeleton
(`sketches/Skeleton.lean`, namespace `SilicaMine.Spec.Skeleton`) typechecks
with `set_option autoImplicit false` (exit 0, `sorry` warnings only).

## Lemma DAG (leaf-first)

```
L0  defs (new module only)
      SRAMInput D { waddr raddr : Fin D, we re din : FourState }
      memStep s i :=
        if i.we = .one then
          if i.re = .one ∧ i.raddr = i.waddr then
            Function.update s i.waddr { reg := .x, underRst := false, muxX := false }
          else Function.update s i.waddr (xStep (s i.waddr) {inValid := .one,
                          inData := i.din, outReady := i.re})
        else s
      memCircuit D : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D)
        init := fun _ => { reg := .zero, underRst := false, muxX := false }
        next := memStep ; out := id
      sramToSkidInput i := fun k => { inValid := .one,
        inData := (if k = i.waddr then i.din else .one), outReady := .one }
      memFreeStreamSpec a d := fun inp t =>
        xFreeStreamSpec a d (fun n => sramToSkidInput (inp n)) t   -- transport, NOT a redefinition
      memCollisionStream a := cycle 0: collision write (we=re=.one, waddr=raddr=a,
        din=.one); cycles ≥ 1: reads only (we=.zero, re=.one, din=.one)
    |
L1  memCollision_taints_only_target        (first lemma)
      we=re=.one ∧ raddr=waddr ∧ b≠waddr →
        ((memStep s i) waddr).reg = .x ∧ (memStep s i) b = s b
      proof: unfold memStep, rw if_pos hwe / if_pos ⟨hre,hcol⟩;
      Function.update_self (target) + Function.update_noteq hb (neighbour).
    |
L2  memStep_preserves_x                    (F1 persistence core)
      (s a).reg = .x → ((memStep s i) a).reg = .x     for arbitrary i, a
      proof: case split — we≠.one: identity. Collision: a=waddr →
      update_self (.x cell); a≠waddr → update_noteq. Non-collision write:
      a=waddr → update_self + frozen xHold_step; a≠waddr → update_noteq.
      Must NOT collapse to pointwise xStepW over all cells.
    |
    +--> L3  memCollisionStream_reg_x_at_eval
    |        ((eval (memCollisionStream a) (1+l)) a).reg = .x
    |        proof: L1 at cycle 0 (target .x at cycle 1), then induction
    |        on l over SeqCircuit.run using L2 at each later access.
    |
    +--> L4a memFreeStreamSpec_apply      (adapter = frozen spec, by rfl)
    +--> L4b memCollisionStream_spec_zero
             xTopObs a (memFreeStreamSpec a false (memCollisionStream a) 1) = 0
             proof: L4a + simp: converted cycle-1 component a has
             inData=.one ⇒ spec reg=.one ⇒ xDet=.cst ≠ .top ⇒ obs 0.
    |
    +--> L5  memCollision_nonvacuous       (G4/F2 witness at D=2)
             ∃ inp, reg .x at (0, cycle 1) ∧ cell 1 = known-zero init ∧ spec obs 0
             proof: witness memCollisionStream 0; L1 conjuncts at b=1≠0;
             spec computation as L4b.
    |
L6  memCollision_blocks_latencyRefines     (headline)
      ¬ LatencyRefines (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false), ε<1
      proof: bound at (memCollisionStream a, t=1): circuit obs at 1+l is 1
      (frozen xTopObs_reg_x_eq_one + L3), spec obs at 1 is 0 (L4b);
      gap 1 ≤ ε contradicts ε<1 (norm_num + linarith).
```

Frozen lemmas consumed (all grep-verified in source): `xStep`
(StatefulXDetector:52), `xHold_step` (:96), `xTopObs` (XStickyLatency:54),
`xFreeStreamSpec` (:60), `xTopObs_reg_x_eq_one` (:102), `SeqCircuit.eval/run`
(Core/Circuit:12-18), `LatencyRefines` (Core/LatencyRefinement:52),
`Function.update_self` / `Function.update_noteq` (Mathlib core).

## Decision nodes (falsifier-tied)

- **After L2 (G3 mid-check):** is `memStep_preserves_x` proved as a standalone
  arbitrary-access persistence lemma (address-equality case split combining
  sparse update with frozen `xHold_step`)? If the only route collapses
  `memStep` to pointwise `xStepW` on all cells, F1 is triggered → escalate/KILL.
- **After L6:** faithfulness self-check — headline witness must be the cycle-0
  collision stream (known `din`), not frozen `xInjectStream`; clean-neighbour
  preservation (L1 conjunct 2) must survive as a theorem. Whole-array taint
  anywhere → F3 stop.
- **Any point:** if a step needs any frozen-file edit, a new pin, electrical
  SRAM timing, or a redefinition of `xTopObs`/`xFreeStreamSpec` → F3, stop and
  escalate. Live-found mechanised FourState array-collision theorem → DUPLICATE abort.

## G3 plan

1. Create `SilicaMine/Spec/XSramCollision.lean` with L0–L6 in DAG order;
   close each lemma before moving up (leaf-first; `lake build
   SilicaMine.Spec.XSramCollision` per layer; module-level builds only,
   never full `lake build`).
2. Zero `sorry`/`admit`/custom axiom; escalation after 3 stalled retries on
   one lemma (`STUCK: <file> <lemma> <error>`).
3. Wire anchors: one import line at EOF of `SilicaMine.lean`, one
   `#print axioms` block at EOF of `scripts/check_axioms.lean` (append
   sequentially after any other #87 anchor; B1 is killed, so A1 is sole).

## G4 plan

1. `audit/vacuity.lean`: instantiate D=2, a=0, b=1 via `memCollision_nonvacuous`;
   check target `.reg=.x`, neighbour = known-zero init cell, spec obs 0 (gap 1).
2. Mutants (3 targets in contract.json): collision-no-taint (writes `din`),
   whole-array-taint-on-collision, collision-clears-next-access — each must
   FAIL `lake env lean`; plus ≥1 reviewer `indep_*.lean` mutant from contract only.
3. `scripts/crosscheck/x-sram-collision.py`: exact-arithmetic sparse-update
   trajectory in Python (no Lean import), sabotage variants must fail.
4. Axiom audit vs `[propext, Classical.choice, Quot.sound]`; independent
   faithfulness review (sparse update + persistence genuine, adapter is
   transport of the frozen spec, target-only claim, no electrical timing).

## G5 plan

Merge to main; `bash scripts/verify.sh` exit 0; record module SHA-256 in
`research/logs/proof_log.jsonl`; refresh indexes/dashboard via controller
(this Stage 2 task builds no index and touches no ledger).

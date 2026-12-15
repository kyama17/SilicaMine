# Blueprint — `x-sram-uninit` (issue #89, candidate A1)

New module (Stage 3): `SilicaMine/Spec/XSramUninit.lean`, importing
`SilicaMine.Spec.XSramCollision` (merged #87) which transitively supplies
frozen `SRAMInput`, `sramToSkidInput`, `memFreeStreamSpec` /
`memFreeStreamSpec_apply`, `xTopObs`, `xFreeStreamSpec`,
`xTopObs_reg_x_eq_one`, `XState`, `xReset`, `xDet`, `XStateW`, `SeqCircuit`
and `LatencyRefines`. Nothing frozen is edited, redefined or restated. The
R-W-collision branch of #89's boundary is owned by #87 and is NOT claimed
here (re-claiming it would be DUPLICATE). The G2 skeleton
(`sketches/Skeleton.lean`, namespace `SilicaMine.Spec.Skeleton`) typechecks
with `set_option autoImplicit false` (exit 0, `sorry` warnings only;
2026-12-15). The Stage 3 module uses namespace `SilicaMine.Spec`.

## Public claim

A sparse FourState memory array starts entirely uninitialized
(`reg = .x`, per-cell uninitialized flag `underRst = true`); an asserted write
initializes only its target cell (`reg := din`, `underRst := false`,
neighbours preserved); unwritten cells persist under arbitrary other-address
accesses (∀k) and the initialized flag is monotone under every input (∀inp t
k); against the frozen transported X-free ideal the explicit no-write stream
blocks every sub-unity `LatencyRefines` claim (gap exactly 1).

## Lemma DAG (leaf-first)

```
L0  defs (new module only)
      memUninitStep s i :=
        if i.we = .one then
          Function.update s i.waddr { reg := i.din, underRst := false, muxX := false }
        else s
      memUninitCircuit D : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D)
        init := fun _ => { reg := .x, underRst := true, muxX := false }
        next := memUninitStep ; out := id
      memUninitStream a := fun _ => { waddr := a, raddr := a, we := .zero,
                                      re := .one, din := .one }
      (frozen reused verbatim: SRAMInput / sramToSkidInput / memFreeStreamSpec /
       xTopObs / xFreeStreamSpec / xTopObs_reg_x_eq_one)
    |
L1  memUninit_write_initializes_only_target        (first lemma)
      i.we = .one →
        memUninitStep s i i.waddr = { reg := i.din, underRst := false, muxX := false } ∧
        ∀ b ≠ i.waddr, memUninitStep s i b = s b
      proof: unfold memUninitStep, simp [if_pos hwe], Function.update_self +
      Function.update_of_ne. Shows target-only initialization and flag/reg
      separation, not whole-array init and not frozen xStep (absorbing .x).
    |
L2  memUninit_step_preserves_other_cell
      (i.we = .one → a ≠ i.waddr) → memUninitStep s i a = s a
      proof: by_cases i.we = .one; no-write identity; write at waddr via
      Function.update_of_ne.
    |
L3  memUninit_unwritten_persists                    (∀ k multi-cycle persistence)
      (∀ t < k, (inp t).we ≠ .one ∨ a ≠ (inp t).waddr) →
        ((memUninitCircuit D).eval inp k) a =
          { reg := .x, underRst := true, muxX := false }
      proof: induction on k; base init; step uses L2 for inp k.
      Deliberately NOT pointwise xStepW / xSticky_until_clear_width: the new
      step has a flag that can be cleared by writing the target, while here the
      target is never written.
    |
L4  memUninit_step_preserves_initialized            (one-step flag separation)
      (s a).underRst = false → (memUninitStep s i a).underRst = false
      proof: by_cases we; no-write identity; if a = waddr update_self gives
      false; else update_of_ne preserves flag. Data reg may change; only the
      flag is monotone.
    |
L5  memUninit_initialized_monotone                  (∀ inp t k)
      (((memUninitCircuit D).eval inp t) a).underRst = false →
        (((memUninitCircuit D).eval inp (t + k)) a).underRst = false
      proof: induction on k using L4 at each run step.
    |
    +--> L6a memUninitStream_uninit_at_eval
    |        (((memUninitCircuit D).eval (memUninitStream a) (1 + l)) a).reg = .x ∧
    |        (...).underRst = true
    |        proof: L3 with hno trivial (we = .zero every cycle).
    |
    +--> L6b memUninitStream_spec_zero
             xTopObs a (memFreeStreamSpec a false (memUninitStream a) 1) = 0
             proof: simp [memFreeStreamSpec, xFreeStreamSpec, xTopObs, xDet,
             sramToSkidInput, memUninitStream].
    |
    +--> L7  memUninit_nonvacuous                     (G4/F2 witness at D = 2)
             ∃ inp : Nat → SRAMInput 2,
               eval inp 1 0 = { reg := .one, underRst := false, muxX := false } ∧
               eval inp 1 1 = { reg := .x, underRst := true, muxX := false } ∧
               xTopObs 0 (memFreeStreamSpec 0 false inp 1) = 0 ∧
               xTopObs 1 (eval inp 1) = 1
             proof: witness = cycle-0 write to cell 0 (waddr=0, raddr=1, we=.one,
             re=.zero, din=.one), then no-write; L1 for target/neighbour at
             cycle 1; spec computation; xTopObs on uninit cell 1.
    |
L8  memUninit_blocks_latencyRefines                  (headline)
      ¬ LatencyRefines (xTopObs a) ε l (memUninitCircuit D) (memFreeStreamSpec a false),
      ε < 1
      proof: bound at (memUninitStream a, t = 1): circuit obs at 1 + l is 1
      (frozen xTopObs_reg_x_eq_one + L6a reg = .x), spec obs at 1 is 0 (L6b);
      gap 1 ≤ ε contradicts ε < 1 (norm_num + linarith).
```

Frozen lemmas consumed (grep-verified in source): `SRAMInput`
(XSramCollision:48), `sramToSkidInput` (:79), `memFreeStreamSpec` (:84),
`memFreeStreamSpec_apply` (:191), `xTopObs` (XStickyLatency:54),
`xFreeStreamSpec` (:60), `xTopObs_reg_x_eq_one` (:102), `xDet`
(StatefulXDetector:76), `SeqCircuit.eval/run` (Core/Circuit:12-18),
`LatencyRefines` (Core/LatencyRefinement:52), `Function.update_self` /
`Function.update_of_ne` (Mathlib core). Note: frozen `xStep` and
`xHold_step` are NOT used by `memUninitStep` because frozen `xStep` is
`.x`-absorbing and cannot clear an uninitialized cell; this is the technical
gap, and a Stage 3 attempt to route `memUninitStep` through `xStep` triggers
F1.

## Decision nodes (falsifier-tied)

- **After L3/L5 (G3 mid-check):** do both multi-cycle persistence theorems
  survive standalone (unwritten cell ∀k, initialized flag ∀inp t k) together
  with flag/reg separation and clean-neighbour preservation? If the only facts
  close by one-step `Function.update` unfold / pointwise `xStepW` re-application
  without these standalone theorems, F1 triggers → escalate/KILL.
- **After L7:** faithfulness self-check at D = 2 — target cell 0 is
  initialized (reg .one, underRst false), clean neighbour cell 1 is still
  uninitialized (reg .x, underRst true), both circuit and spec observations
  match the gap-1 witness; missing witness → F2 stop.
- **After L8:** headline witness must be `memUninitStream a` (explicit no-write
  stream, gap 1), not an unsatisfiable ∀inp premise and not frozen
  `xInjectStream` / #87 `memCollisionStream`. Whole-array initialization or
  collision re-claim anywhere → F3 stop.
- **Any point:** if a step needs an off-limits file edit, a redefinition of
  frozen `SRAMInput`/`memFreeStreamSpec`/`xTopObs`/`xFreeStreamSpec`, a new
  pin/cost API, or electrical SRAM timing → F3, stop and escalate. A live-found
  mechanised FourState uninitialized-memory-array persistence theorem →
  DUPLICATE abort.

## G3 plan

1. Create `SilicaMine/Spec/XSramUninit.lean` with L0–L8 in DAG order; close
   each lemma before moving up (leaf-first; `lake build
   SilicaMine.Spec.XSramUninit` per layer; module-level builds only, never
   full `lake build`).
2. Zero `sorry`/`admit`/custom axiom; escalation after 3 stalled retries on
   one lemma (`STUCK: <file> <lemma> <error>`).
3. Wire anchors: one import line at EOF of `SilicaMine.lean`, one
   `#print axioms` block at EOF of `scripts/check_axioms.lean` (append
   sequentially after any other task anchor).

## G4 plan

1. `audit/vacuity.lean`: instantiate D=2 via `memUninit_nonvacuous`; also show
   cell 1 remains uninitialized to cycle 1 + l, initialized flag monotone, and
   headline witness `memUninitStream 0` at D=2.
2. Mutants (3 targets in contract.json): write-keeps-uninit-flag,
   whole-array-init, read-clears-uninit-flag — each must FAIL `lake env lean`;
   plus ≥1 reviewer `indep_*.lean` mutant authored from the contract only.
3. `scripts/crosscheck/x-sram-uninit.py`: exact-arithmetic sparse-update
   trajectory in Python standard library (no Lean import), sabotages must
   fail.
4. Axiom audit vs `[propext, Classical.choice, Quot.sound]`; independent
   faithfulness review (sparse flag/reg separation genuine, no absorbing-xStep
   collapse, no collision re-claim, no electrical timing).

## G5 plan

Merge to main; `bash scripts/verify.sh` exit 0; record module SHA-256 in
`research/logs/proof_log.jsonl`; refresh indexes/dashboard via controller
(this Stage 2 task builds no index, touches no ledger, and does not touch the
other process's uncommitted `docs/paper_radar.md`, `research/seeds.jsonl`,
`research/logs/auto_refill.jsonl`).

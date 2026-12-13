# Blueprint: `x-timing-latency`

## Goal

Add a kernel-checked, **additive** blind-spot ∧ repair pair in a single new module
`SilicaMine/Spec/XStickyLatency.lean`: a reset-free sticky X carrier makes a
sub-unity (`ε < 1`) `LatencyRefines` claim impossible against an X-free ideal
specification, and an explicit **X-default** premise recovers refinement.
Contribution is the *certainty* that the pair closes over the frozen detector
and refinement APIs — not mathematical novelty, not a Verilog semantics.
Classification: **REFORMALIZATION / artifact extension** (issue #73, candidate 4,
G0 2026-12-12).

## Frozen substrate and new module

New module imports `SilicaMine.Spec.StatefulXDetector`,
`SilicaMine.Spec.StatefulXDetectorWidth`, `SilicaMine.Spec.XFreeRefinement`,
`SilicaMine.Spec.XOptimismCheck`, `SilicaMine.Core.Circuit`,
`SilicaMine.Core.LatencyRefinement`, `SilicaMine.Core.CostRefinement` and
`SilicaMine.Spec.RtlCost`; it **must not edit** any existing `def`, theorem
statement or proof. All SHA-256 hashes (measured 2026-12-12) are in
`contract.json`. `mine_map check "xSticky_blocks_latencyRefines" --external`
returns `CLEAR_TO_MINE` (exit 0).

## Reusable API layer (L0, frozen — nothing here is re-proved)

- **Circuit / time**: `SeqCircuit {init,next,out}`, `SeqCircuit.run`,
  `SeqCircuit.eval` (`SilicaMine/Core/Circuit.lean`);
  `StreamSpec`, `LatencyRefines obs ε l C F` (`∀ inp t, |obs(C.eval inp (t+l)) − obs(F inp t)| ≤ ε`),
  `latencyRefines_mono`, `latencyRefines_weaken`, `latencyRefines_register`,
  `latencyRefines_seq` (`SilicaMine/Core/LatencyRefinement.lean`).
- **Cost API**: `CostRefines`, `costRefines_of_latencyRefines`
  (`SilicaMine/Core/CostRefinement.lean`); `bObs`, `axiWriteSpec`,
  `axi_write_no_const_latency` (the impossibility template),
  `axi_write_cost_eq`, `axi_write_costRefines` (`SilicaMine/Spec/RtlCost.lean`).
  `axi_write_no_const_latency (AddrW DataW) (l) {ε} (hε : ε < 1) : ¬ LatencyRefines …`
  is the exact shape to mirror; its witness is `awFirstStream a d 3 l` at cycle `4`.
- **Four-state / detector**: `FourState`, `SkidInput4`, `alpha`, `mux4`, `XFree`
  (`XFreeRefinement.lean`); `Dom = {cst Bool, taint, top}`, `Dom.gamma`,
  `xDet_sound` (`XOptimismCheck.lean`); `XState = {reg, underRst, muxX}`,
  `xStep` (`.x` absorbing, **no clear path**), `xRun`, `xDet` (`.x ↦ .top`),
  `xHold_step`, `xSticky_until_clear` (`StatefulXDetector.lean`).
- **Width layer**: `XStateW W = Fin W → XState`, `xStepW`, `xRunW`,
  `xSticky_until_clear_width (W) [NeZero W] inp j t k (h : (xRunW inp t j).reg = .x) :
   (xRunW inp (t+k) j).reg = .x`, `xTaintCountW_pos_of_x`
  (`StatefulXDetectorWidth.lean`). This is the transfer ingredient for the
  impossibility.

## New definitions (L1, new module only, frozen at G1)

```lean
set_option autoImplicit false
namespace SilicaMine.Spec

def xShadowCircuit (W : Nat) : SeqCircuit (XStateW W) (SkidInput4W W) (XStateW W) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := fun j => xStepW s i j
  out s := s

def xTopObs {W : Nat} (j : Fin W) (s : XStateW W) : ℝ :=
  if xDet (s j) = .top then 1 else 0

def xFreeStreamSpec {W : Nat} (j : Fin W) (d : Bool) :
    StreamSpec (SkidInput4W W) (XStateW W) :=
  fun inp t k =>
    let b : Bool := match (inp t j).inData with
      | .one => true | .zero => false | _ => d
    if k = j then { reg := if b then .one else .zero, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

def xDefObs {W : Nat} (j : Fin W) (d : Bool) (s : XStateW W) : ℝ :=
  match xDet (s j) with
  | .cst b => if b then 1 else 0
  | _ => if d then 1 else 0

def XDefaultAt {W : Nat} (inp : Nat → SkidInput4W W) (j : Fin W) (τ : Nat) (d : Bool) : Prop :=
  (inp τ j).inData = if d then .one else .zero
```

Modelling note: `xShadowCircuit` is an **assumption/injection** of the existing
four-state detector into a `SeqCircuit`, not a new hardware semantics. The
frozen `xStep` never clears `.x`, so the circuit is sticky; recovery must come
from the explicit `XDefaultAt` premise via `xDefObs`, **not** by editing `xStep`.

## Lemma DAG (leaf first)

```
  L0  FourState / SkidInput4 / XState / xStep / xDet / xStepW / xRunW /
      xSticky_until_clear_width / xTaintCountW_pos_of_x /
      SeqCircuit.eval / LatencyRefines / latencyRefines_weaken /
      axi_write_no_const_latency / costRefines_of_latencyRefines   (FROZEN)
       |
  L1  xShadowCircuit / xTopObs / xFreeStreamSpec / xDefObs / XDefaultAt (new module)
       |
  +----+---------------------------+-----------------------------+
  |                                |                             |
  L2a xShadow_eval_eq_xRunW    L2b xTopObs_top_eq_one       L2c (known-bit observation
  (SeqCircuit ↔ xRunW)         (top -> 1)                     companion, xDet = .cst)
       |                                |                             |
       +---------------+----------------+-----------------------------+
                       |
  +--------------------+---------------------+
  |                                          |
  L3a xSticky_latency_nonvacuous       L3b xSticky_transfer
  (W=2, j=0, cycle-0 X injection)      (X at 1+l via xSticky_until_clear_width)
                       |                                  |
                       +----------------+-----------------+
                                        |
                    L4a xSticky_blocks_latencyRefines   (NOVELTY CORE, impossibility)
                                        |
                                        |
                    L4b xDefault_recovers_latency      (REPAIR CORE, CONDITIONAL)
                                        |
                                  L5 G4 / G5 audit
```

### First lemmas

- **L4a (blind spot)** `xSticky_blocks_latencyRefines (W) [NeZero W] (j) (l) {ε}
  (hε : ε < 1) : ¬ LatencyRefines (xTopObs j) ε l (xShadowCircuit W)
  (xFreeStreamSpec j false)`.
  Close with the concrete stream `inpX` (X at `j` on cycle 0, `.one` elsewhere),
  `xShadow_eval_eq_xRunW`, `xSticky_until_clear_width` at `t = 1, k = l`,
  `xTopObs_top_eq_one`, known-bit observation `= 0`, then
  `rw [...] at hle; norm_num at hle; linarith`. This is the
  `axi_write_no_const_latency` shape with sticky X replacing handshake skew.
- **L4b (repair)** `xDefault_recovers_latency (W) [NeZero W] (j) (l) (d) {ε}
  (hε : 0 ≤ ε) (hdef : ∀ inp t, XDefaultAt inp j (t + l) d) :
  LatencyRefines (xDefObs j d) ε l (xShadowCircuit W) (xFreeStreamSpec j d)`.
  Must use `hdef` and remain valid for `ε < 1`. If it closes by `simp` without
  `hdef`, or only by choosing `ε ≥ 1`, fire the repair kill (§ decision node).

## Feasibility decision node (Stage 3 entry)

1. **Impossibility transfers — FEASIBLE (verified at G0).** The gap-1 witness
   exists by `xSticky_until_clear_width`; no STUCK on the core.
2. **Repair is CONDITIONAL.** Frozen `xStep` has no X clear, so recovery needs
   `xDefObs` + `XDefaultAt` and a genuine use of the premise. Decision:
   - if `hdef` is used and `ε < 1` is achievable → PASS both halves;
   - if `hdef` is unused → **kill repair half**, keep impossibility;
   - if only `ε ≥ 1` works → **kill repair half** (ε weakening);
   - if Z strength / multiple drivers / delay are needed → **kill / shrink scope**,
   - report `STUCK: <file> <lemma> <error>` after 3 no-progress retries; never
     weaken a frozen signature or edit `xStep`.
3. Any need to edit `SilicaMine/Core/`, the detector spec files, `RtlCost.lean`
   or `Axi4Lite.lean` → stop and escalate (F3).

## G3 / G4 / G5 audit plan

- **G3 (mining)**: typecheck `sketches/Skeleton.lean` with
  `set_option autoImplicit false`; query `python3 scripts/lemma_index.py search
  "sticky X latency refinement"` before launching; build
  `SilicaMine.Spec.XStickyLatency` to exit 0 with zero
  `sorry`/`admit`/custom `axiom`. Escalate after 3 stalled compile retries.
- **G4 (adversarial audit)**: `python3 scripts/audit_runner.py
  research/tasks/x-timing-latency`.
  - Vacuity: `audit/vacuity.lean` instantiates `W = 2, j = 0`, shows gap 1 and
    the X-default recovery; `[NeZero W]` means no separate W=0 witness.
  - Mutation: `mutant_xsticky_observation_no_gap`,
    `mutant_xsticky_x_clears`, `mutant_xdefault_bumps_epsilon` must all FAIL;
    reviewer-authored `indep_*.lean` mutant from the contract only (≥ 1).
  - Independent verifier: `scripts/crosscheck/x-timing-latency.py` (stdlib only,
    exact arithmetic) re-implements the 4-state step, the gap `1 > ε` for
    `ε = 1/2, 9/10`, and the default interpretation; sabotage variants must fail;
    ends with `Checker.finish()` `pass: true`.
  - Faithfulness: reverse-translation review confirms the impossibility uses
    the sticky-X witness rather than an `axi_write_no_const_latency` rewrite,
    and that the repair premise is genuinely used. Axioms inside
    `[propext, Classical.choice, Quot.sound]` via `#print axioms`.
- **G5 (integration)**: merge worktree, add one import line in `SilicaMine.lean`
  and one `#print axioms` block in `scripts/check_axioms.lean` (the only allowed
  edits outside the new module), run `bash scripts/verify.sh` → 0, refresh
  indexes, record module hash in `research/logs/proof_log.jsonl`, clean worktree,
  commit and push only with user authorisation for this task.

## Decision at G0

**PASS — NOT DUPLICATE, REFORMALIZATION.** Impossibility core FEASIBLE; repair
half CONDITIONAL with the explicit kill branch above. No ledger row, label,
issue, commit, push or publication was performed by this Stage 2 agent.

## Stage 3 outcome (controller record, 2026-12-13)

- **L4a proved:** `xSticky_blocks_latencyRefines` closes from
  `xShadow_eval_eq_xRunW` + `xInjectStream_reg_x_at_eval`
  (`xSticky_until_clear_width`) + the gap-1 observation, by `norm_num` +
  `linarith`. The concrete W = 2, j = 0 witness is in `audit/vacuity.lean`.
- **L4b KILLED, not STUCK:** the frozen repair premise
  `∀ inp t, XDefaultAt inp j (t+l) d` is *unsatisfiable* — it quantifies over
  every input stream, forcing a known bit at `j` from cycle `l` on. The theorem
  is therefore vacuous; no recovery theorem is fabricated. Two kernel-checked
  unsatisfiability facts (`xDefault_recovers_latency_premise_unsat_l0/l2`)
  certify the kill; the frozen signature stays verbatim in `Skeleton.lean`.
- **Headline is one-sided:** kernel-checked sticky-X latency blind spot only;
  no "blind-spot ∧ repair" claim survives. This matches the §8.3 kill branch.
- G3 `lake build` 0; G4 vacuity OK, mutants 3/3 killed, crosscheck 74 checks.

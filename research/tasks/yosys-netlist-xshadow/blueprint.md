# Blueprint: `yosys-netlist-xshadow`

## Goal

Add a **cell-level X-shadow** of the two already pinned 32-cell `skid_buffer`
netlist images (Yosys 0.33, `2584903a060`) as a pure Lean 4, kernel-checked,
**additive** library artifact: a named `$adff` carrying X persists across one
deasserted-reset shadow step, and a control-mux select X fans out to **both**
`W = 2` data lanes (`xTaintCountW = 2`) while a single data-bit X taints only
one lane (`= 1`). Contribution is the *certainty* that this closes without
touching the 42 Paper 8 theorems or the existing Yosys links — not a new
mathematical result, not a Verilog semantics. Classification:
**REFORMALIZATION / artifact-library extension of `spec_yosys_skid`**
(issue #70, G0 2026-12-10).

## Frozen substrate and new module

New module `SilicaMine/Spec/YosysNetlistXShadow.lean` imports
`SilicaMine.Spec.StatefulXDetector`, `SilicaMine.Spec.StatefulXDetectorWidth`
and the frozen Yosys link modules; it **must not edit** any existing `def`,
theorem statement or generated file. All SHA-256 values (measured 2026-12-10)
are in `contract.json`. The two pinned JSONs are checked in already:

| Pin | JSON | SHA-256 (first 8) | Cells | Relevant cells |
| --- | --- | --- | --- | --- |
| `netlistPinDw1` | `research/tasks/yosys-translator/data/skid_dw1.json` | `71ebba82…` | 32 | `$adff` ×4 (`$procdff$58..61`), ARST_POLARITY `0`, ARST_VALUE `0` |
| `netlistPinW2` | `research/tasks/yosys-param/data/skid_w2.json` | `7d871c15…` | 32 | main-valid `$procdff$58` (`WIDTH = 1`); `$procdff$60/$61` are `WIDTH = 2` data cells; 14 `$mux`, 3 `$pmux` |
| refusal | `research/tasks/yosys-param/data/skid_w0_refused.json` | `2f6fc131…` | — | `DATA_W = 0` payload becomes 2 bits; width law fails |

Names `netlistXShadow_*` / `xControlFanoutW_*` are deliberate: the legacy
`yosysSkid_*` names returned `ALREADY_MINED (exit 10)` because the path stem
`YosysSkid` is a substring of the query (§3 of `G0_novelty.md`), even though
the only match was the **substrate** `spec_yosys_skid`. The new names return
`CLEAR_TO_MINE (exit 0)`.

## Reusable API inputs (L0, frozen — nothing here is re-proved)

- Value layer: `FourState = {zero, one, x, z}`, `alpha`, `isTrue`, `and4`,
  `or4`, `not4`, `mux4`, `XFree`, `SkidInput4` — `XFreeRefinement.lean`.
  Crucial rule: `mux4 c t f := if t = f then t else .x` for unknown `c`;
  `mux4_same` and `mux4 .x .one .one = .one` are the false-positive witness.
- Domain: `Dom = {cst Bool, taint, top}`, `Dom.gamma`, `Dom.join` —
  `XOptimismCheck.lean`; `mux4_same`, `muxA_sound`.
- Stateful detector: `XState = {reg, underRst, muxX}`, `xStep` (`.x` absorbing,
  `.z` overwritten), `xRun`, `xReset`, `xDet`, `xMux`, `xHold_step`,
  `xRun_hold`, `xSticky_until_clear`, `xStep_clear`, `xRst_x_optimism`,
  `xDet_sound`, `xMux_sound`, `xMux_false_positive` — `StatefulXDetector.lean`.
- Width layer: `XStateW W = Fin W → XState`, `xStepW`, `xRunW`,
  `xTaintCountW = (Finset.univ.filter (fun j => xDet (s j) = .top)).card`,
  `xTaintCountW_le_width`, `xTaintCountW_pos_of_x`, `xHold_step_width`,
  `xMux_sound_width` — `StatefulXDetectorWidth.lean`.
- Netlist substrate: `Gen.SkidDw1.step/out/init` (the pinned 32-cell image),
  `genStep`, `yosysSkid_step/reset/init/out/run/trace`, the width-law
  `YosysSkidParam` / `YosysSkidParamLink` family. Imported only.

## New definitions (L1, new module only, frozen at G1)

```lean
structure NetShadowState (W : Nat) where
  mainValid : XState
  mainData  : Fin W → XState
  skidValid : XState
  skidData  : Fin W → XState

structure NetShadowInput (W : Nat) where
  inValid  : XState
  inData   : Fin W → XState
  outReady : XState

def netlistPinDw1 : NetPin  -- sha 71ebba82..., 32 cells, mainValidCell "$procdff$58"
def netlistPinW2  : NetPin  -- sha 7d871c15..., 32 cells, mainValidCell "$procdff$58" ($60/$61 are W=2 data; erratum #137 Option A1)

def cellShadowedX {W : Nat} (s : NetShadowState W) (c : NetCellId) : Prop

def netShadowStep {W : Nat} (s : NetShadowState W) (rst_n : FourState)
    (i : NetShadowInput W) : NetShadowState W
-- 4-state shadow of the pinned D-cones: and4/or4/not4 for the control terms,
-- mux4 for the merged branches, xStep for the register carries.
-- rst_n = .one is the deasserted ARST_POLARITY = 0 reset port.

def netShadowOutData {W : Nat} (s : NetShadowState W) : Fin W → XState := s.mainData
```

Erratum (#137, Option A1, approved 2026-12-23): the W=2 `mainValidCell` is
`$procdff$58` (the 1-bit `main_valid_q` present in both pinned images), not
`$procdff$60` (a 2-bit data cell). `netCellCarrier` is only a coarse
main-valid-vs-rest predicate; W=2 data cells are modeled separately by
`NetShadowState.mainData` / `skidData`. Theorem names, statements and proofs
are unchanged by the erratum.

Modelling choice: the shadow is an **assumption/injection**, not a claimed
Verilog 4-state semantics. It is justified *only* on the two pinned images and
only for the register/data carries; Z strength, multiple drivers and delay are
out of scope (kill #3). `W = 0` is refused by the checked-in manifest witness.

## Lemma DAG (leaf first)

```
  L0  FourState / and4 / or4 / not4 / mux4 / Dom / XState / xStep / xDet /
      xTaintCountW / pinned YosysSkid(Param) links   (FROZEN, 42 theorems untouched)
       |
  L1  NetShadowState W / NetShadowInput W / netlistPinDw1 / netlistPinW2 /
      cellShadowedX / netShadowStep / netShadowOutData   (new module only)
       |
  +----+-------------------------------+
  |                                    |
  L2  netlistXShadow_adff_hold         L2' xControlFanoutW_w2
      FIRST LEMMA (C1, enabling            FIRST LEMMA (C2, novelty core)
      bridge, pinned DW1 $adff)            pinned W=2 control select -> both lanes
  |                                    |
  L3  netlistXShadow_det_sound_w2      L3' xControlFanoutW_w2_data_single
      (conservative .top bound)            (data X stays in one lane)
       \                                  /
        +---------------+----------------+
                        |
        L4  netlistXShadow_w2_nonvacuous  (W=2 witness; W=0 refusal evidence)
                        |
               F  (falsifier decision node)
                        |
        L5  audit: vacuity / 3 mutants / stdlib crosscheck / axioms
                        |
        L6  G5 integration + additive Paper 8 limitations text
```

### L2 — `netlistXShadow_adff_hold` (enabling bridge, C1)

```lean
theorem netlistXShadow_adff_hold (s : NetShadowState 1) (i : NetShadowInput 1)
    (hcell : cellShadowedX s netlistPinDw1.mainValidCell) :
    (netShadowStep s .one i).mainValid.reg = .x ∧
      xDet (netShadowStep s .one i).mainValid = .top
```

Signature-only freeze (no proof term at Stage 2). Stage 3 reads the DW1 JSON
(`$procdff$58`, `ARST_POLARITY = 0`, `ARST_VALUE = 0`), unfolds `netShadowStep`
and `xStep`, applies the frozen `xHold_step` and `simp [xDet]`. It must mention
`netlistPinDw1.mainValidCell`: a proof that drops the pin and closes as bare
`xHold_step` triggers kill #1.

### L2' — `xControlFanoutW_w2` (novelty core, C2)

```lean
theorem xControlFanoutW_w2 (s : NetShadowState 2) (i : NetShadowInput 2)
    (hsel : (i.inValid).reg = .x)
    (hbr : ∀ j : Fin 2, (i.inData j).reg ≠ (s.mainData j).reg) :
    xTaintCountW (netShadowOutData (netShadowStep s .one i)) = 2
```

The content is the **width-indexed fan-out**: the same 1-bit control net
appears in both `$mux` data cones of the W=2 image, so `mux4 .x t f = .x` for
each of the two lanes (given `hbr`), `xDet ... = .top` for both, and the
aggregate count is 2. Derived from `xTaintCountW` + `xTaintCountW_pos_of_x`
generalised to "each lane", not from `xMux_sound_width` alone. If the abstract
`Fin 2` skid model gives the same count with the netlist deleted, kill #4 fires.

### L3 / L3' — soundness and data/control separation

- `netlistXShadow_det_sound_w2`: `∀ j, Dom.gamma (xDet ((netShadowOutData s) j))
  ((netShadowOutData s j).reg)` — reuse `xDet_sound` componentwise; `.top` is
  never an optimistic known value.
- `xControlFanoutW_w2_data_single`: with `inValid = .one`, `inData 0 = .x`,
  `inData 1 = .one`, the count is 1 and lane 1 is `.cst true`. This separates
  the control-X and data-X phenomena and kills the "spreads X everywhere" mutant.

### L4 — non-vacuity / W=0 refusal

`netlistXShadow_w2_nonvacuous` exhibits an explicit `s : NetShadowState 2` and
`i : NetShadowInput 2` with `i.inValid.reg = .x`, differing branches, and count 2.
The W=0 side is evidence-backed by `data/skid_w0_refused.json`
(`2f6fc131…`, payload elaborates as 2 bits), not by convention.

## Audit plan (G4, Stage 3/4)

- **Vacuity** `audit/vacuity.lean`: DW1 pinned cell witness (hold is non-trivial
  because the sampled data is known), W=2 control-X witness (count 2), W=2
  data-X witness (count 1, lane 1 known), and the W=0 refusal file hash.
- **Mutants** (3, all must fail `lake env lean`):
  `mutant_netlist_adff_hold_clears_x`, `mutant_netlist_control_no_fanout`,
  `mutant_netlist_data_x_spreads`, plus ≥1 Stage-4 reviewer-authored `indep_*.lean`
  from the contract only (`--require-independent-mutants 1`).
- **Independent crosscheck** `scripts/crosscheck/yosys-netlist-xshadow.py`
  (stdlib only): verify the two pinned JSON SHA-256 values and the 32-cell /
  4-`$adff` / 14-`$mux` / 3-`$pmux` census; re-implement `and4/or4/not4/mux4`,
  `xDet`, `xTaintCountW` in exact boolean arithmetic; check 2-vs-1 fan-out and
  W=0 refusal; sabotage runs that must fail; `Checker.finish()` with
  `{"task_id": "yosys-netlist-xshadow", "pass": true}`.
- **Faithfulness**: independent reverse translation must confirm the theorem
  statements mention the pinned cells/JSON and are not restatements of
  `xHold_step` / `xMux_sound_width` (kills #1 and #4).
- **Axioms**: `#print axioms` within `[propext, Classical.choice, Quot.sound]`;
  no `sorry`/`admit`/custom axiom, no `bv_decide`/`native_decide`.

## Falsifier decision node (between L4 and L5)

| Trigger | Decision |
| --- | --- |
| **F primary** — a first lemma is `xHold_step` / `xMux_sound_width` with no pinned-cell/JSON content, or the abstract `Fin 2` model gives the same count | **Kill**; shrink to an engineering note in Paper 8. |
| **F2** — bridge closes, fan-out layer does not within 10 rounds / 60 min | `STUCK: <file> <lemma> <error>`; keep the closed prefix, drop the unproved layer, never weaken a signature. |
| **F3** — off-limits edit, new pin, full Verilog X semantics, parser, or a 42-theorem change is needed | Stop and escalate to the Foreman. |
| None fires | Proceed L5 → L6. |

## Acceptance recap

G3 `lake build SilicaMine.Spec.YosysNetlistXShadow` exit 0, zero
`sorry`/`admit`/custom axiom; G4 vacuity (DW1 + W=2 witnesses) compiles, all
mutants killed, crosscheck passes, axioms in whitelist; G5 `verify.sh` exit 0.
The 42 Paper 8 theorems and the Yosys link theorems remain byte-for-byte
unchanged (additive only). **No new arXiv/Zenodo version or external
publication without explicit user approval.**

## Honest scope

Two pinned 32-cell netlist images, a 4-state shadow of their register/data
carries, and a W=2 control-vs-data `xTaintCountW` separation. No full Verilog X
semantics (Z strength, drivers, delays, scheduling), no new pin/parser/emitter,
no synthesis/timing, no general arbitration novelty. REFORMALIZATION: the
artifact is the kernel-checked cell-level X hold plus the component-indexed
over-approximation witness.

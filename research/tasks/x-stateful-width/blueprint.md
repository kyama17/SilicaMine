# Blueprint: `x-stateful-width`

## Goal

Lift Paper 8's **1-bit** stateful X detector (`XFreeRefinement` 9 + `XOptimismCheck` 23 +
`StatefulXDetector` 10 = **42 theorems**) to an arbitrary positive width `W` as a
**pure Lean 4, kernel-checked, additive library artifact**. The contribution is the
*certainty* that the width axis closes without touching the existing theorems, not a
new mathematical result and not a new Verilog semantics. Classification:
**REFORMALIZATION** (Paper 8 artifact extension).

## Frozen module and definitions

New module `SilicaMine/Spec/StatefulXDetectorWidth.lean` imports
`SilicaMine.Spec.StatefulXDetector` (which already re-exports / imports
`XFreeRefinement` and `XOptimismCheck`) and optionally
`SilicaMine.Core.BitVecExt` **only if B5 is re-scoped later**. It must not edit any
existing `def` or theorem statement. Hashes of all frozen files are in `contract.json`
(measured with `sha256sum` on 2026-12-09).

Frozen 1-bit base (unchanged): `XState = { reg : FourState, underRst : Bool,
muxX : Bool }`, `xStep` (`.x` absorbing, `.z` overwritten by `i.inData`), `xRun`,
`xReset`, `xDet`, `xMux`, `mux4`, `Dom.gamma`, `XFree`, `SkidInput4.to2`,
`rtlSkidRun4`, `rtlSkidAbs4`, `rtlSkidRun`, `rtlSkid_xfree_trace`.

New, **width-only** definitions (new module only):

```lean
abbrev XStateW (W : Nat) := Fin W -> XState
abbrev SkidInput4W (W : Nat) := Fin W -> SkidInput4

def xStepW (s : XStateW W) (i : SkidInput4W W) (j : Fin W) : XState :=
  xStep (s j) (i j)

def xRunW (inp : Nat -> SkidInput4W W) (t : Nat) (j : Fin W) : XState :=
  xRun (fun n => inp n j) t
```

Modelling choices: all operations are **point-wise lifts** of the frozen 1-bit
definitions, so no new value table is introduced. Hold applies to **`.x` only**;
generalising stickiness to `.z` changes `xStep`'s meaning and is a kill trigger.
No explicit `clearBit` exists (nor is needed): `xSticky_until_clear_width` keeps the
unconditional 1-bit form. `W ≥ 1` is encoded by `[NeZero W]` so `W = 0` cannot be
the only instance; the non-degenerate witness is `W = 2, j = 0`.

## Lemma DAG (leaf first)

```
  L0  FourState / Dom / SkidInput4 / XState / xStep / xRun / xReset / xDet / xMux (FROZEN, 42 theorems untouched)
       |
  L1  XStateW W / SkidInput4W W / xStepW / xRunW  (per-bit X lattice, point-wise)
       |
  L2  xHold_step_width                       <-- FIRST LEMMA (B1)
       |
  L3  xRun_hold_width -> xSticky_until_clear_width   (B2, induction on k)
       |
  +---+---------------------------+
  |                               |
  L4a xRst_x_optimism_width       L4b xMux_sound_width
      (B3, reset boundary)             + xMux_false_positive_width (B4)
  |                               |
  +---------------+---------------+
                  |
  L5  rtlSkid_xfree_trace_width  (B5, LATER STAGE: point-wise 4->2 transfer only)
                  |
             F  (point-wise-reduction falsifier decision node)
                  |
  L6  audit (vacuity at W = 2 / 3 mutants / stdlib crosscheck / axioms)
                  |
  L7  Paper 8 results/limitations fold-in (additive text only)
```

### L0 — value layer (frozen)

`FourState = {zero, one, x, z}`, `alpha`, `XFree`, `SkidInput4`, `Dom`, `Dom.gamma`,
`mux4`, and the 1-bit detector definitions above. **All 42 Paper 8 theorems stay
untouched — additive only.** `W = 1` must reduce each width theorem to its existing
1-bit counterpart; this is checked by the crosscheck and by a mutant.

### L1 — per-bit X lattice and width-indexed state

`XStateW W := Fin W -> XState`, `SkidInput4W W := Fin W -> SkidInput4`, plus the
point-wise `xStepW`/`xRunW`. Layer 1 exists to make the `Fin W` indexing and
`[NeZero W]` constraint elaborate cleanly; it is not itself the headline.

### L2 — `xHold_step_width` (first lemma, B1)

```lean
theorem xHold_step_width (W : Nat) [NeZero W]
    (s : Fin W -> XState) (i : Fin W -> SkidInput4) (j : Fin W)
    (h : (s j).reg = .x) : (xStep (s j) (i j)).reg = .x
```

Signature-only freeze (no proof term is frozen at stage 2). Stage 3 closes it by
applying the existing 1-bit `xHold_step (s j) (i j) h`. Mandatory companion checks:
`W = 2, j = 0` non-degenerate witness, and `W = 1` reduction to `xHold_step`.

### L3 — multi-cycle sticky hold (B2)

- `xRun_hold_width`: unfold the `Nat.succ` equation of `xRunW` and apply L2.
- `xSticky_until_clear_width`: induction on `k` using `xRun_hold_width`. This is the
  sequential content that distinguishes the work from expression-table restatements.
  `.z` is explicitly **not** sticky.

### L4a — reset boundary (B3)

`xRst_x_optimism_width (W) [NeZero W] (j) (i) (sj) : xDet (xReset sj) = .top ∧
(xStep (xReset sj) i).underRst = false` — component-wise replication of the 1-bit
reset lemma. `xReset` ignores its argument, so the `j` index is a copy; the content
is the `W ≥ 1` non-vacuity and the width-indexed detector statement.

### L4b — mux optimism and false-positive witness (B4)

- `xMux_sound_width`: point-wise reuse of `xMux_sound` / `mux4` / `Dom.gamma`.
- `xMux_false_positive_width`: witness `c j = .x`, `(t j).reg = (f j).reg = .one`;
  `mux4 .x .one .one = .one` is X-free while the detector returns `.top`.
  If a word-level aggregate detector `xDetW` is introduced, freeze at G1 the
  aggregation law "one component `.top` ⇒ the word is not X-free"; otherwise no
  aggregation theorem is claimed.

### L5 — xfree trace transfer (B5, LATER STAGE)

`rtlSkid_xfree_trace_width (W) [NeZero W] (inp) (inp2) (h : ∀ t j, (inp t j).to2 =
some (inp2 t j)) (t) (j) : rtlSkidAbs4 (rtlSkidRun4 (fun n => inp n j) t) =
some (rtlSkidRun (fun n => inp2 n j) t)` — the point-wise re-application of the
frozen `rtlSkid_xfree_trace`. A genuine word-level `BitVec W` skid model is
**out of scope** here (it needs a separate G0); if B5 closes only as a point-wise
wrapper with no width-specific content, invoke the falsifier.

### L6 — audit (G4)

`audit/vacuity.lean`: `W = 2`, `j = 0` with `(s 0).reg = .x` but `(i 0).inData =
.one` (so the hold fact is non-trivial), `j = 1` with `.one` and reset → `.top`,
plus the mux false-positive witness. Three mutants must all fail to compile:
`mutant_x_step_width_clears_x`, `mutant_x_step_width_z_sticky`,
`mutant_x_mux_width_ignores_x_select`; Stage 4 may add `indep_*` mutants authored
from the contract only. Stdlib-only `scripts/crosscheck/x-stateful-width.py`
re-implements the point-wise tables in exact/boolean arithmetic, checks the
`W = 2` witness and the `W = 1` reduction, and emits `Checker.finish` with
`pass: true`. `#print axioms` within `{propext, Classical.choice, Quot.sound}`.

### L7 — integration (G5)

One import at `SilicaMine.lean` EOF, one `#print axioms` block in
`scripts/check_axioms.lean`, `bash scripts/verify.sh` exit 0, and an
**additive** results/limitations paragraph in `papers/xfree-semantics/main.tex`.
No change to author, licence, Artifact Availability, theorem counts or any of the
42 existing theorem statements.

## Falsifier decision node (between L5 and L6)

| Trigger | Decision |
| --- | --- |
| **F primary** — every new theorem is `fun j => <1-bit theorem>` with no width-specific definition, aggregation or `W ≥ 1` witness | **Kill** the standalone width claim; shrink to an engineering note in Paper 8. Certainty of novelty, not size. |
| **F2** — `xHold_step_width` closes but a later layer does not within 8 rounds / 45 min | `STUCK: <file> <lemma> <error>`; keep the closed prefix, drop the unproved layer from the headline, never weaken a signature. |
| **F3** — any of the 42 theorem signatures must change, `.z` becomes sticky, full Verilog X semantics / parser is needed, or an off-limits file must be edited | Stop and escalate to the Foreman. |
| None fires | Proceed L6 → L7. |

## Acceptance recap

G3 `lake build SilicaMine.Spec.StatefulXDetectorWidth` exit 0, zero
`sorry`/`admit`/custom axiom; G4 vacuity with **W = 2** (not `W = 0`) compiles,
all mutants killed, crosscheck passes, axioms in whitelist; G5 `verify.sh` exit 0.
The 42 Paper 8 theorems remain byte-for-byte unchanged (additive only).

## Honest scope

A `Fin W` per-bit bundle of an existing 1-bit detector, with `[NeZero W]` and
indexed witnesses. No full Verilog X semantics (Z strength, drivers, delays,
scheduling), no synthesis/timing, no Yosys/pono/parser dependency, no word-level
`BitVec W` skid transfer in this stage, no mathematical novelty. REFORMALIZATION:
the artifact is the kernel-checked width closure plus the component-indexed
over-optimism witness.

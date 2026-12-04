# Blueprint: `stateful-x-detector`

## Goal

Strengthen Paper 8's 32 theorems (`XFreeRefinement` 9 + `XOptimismCheck` 23), which cover
a **1-bit, data-only, expression-layer** X-optimism checker, with a **stateful** detector:
multi-cycle X hold, a reset-uninitialized boundary, and control-mux optimism with a
false-positive witness. Pure Lean 4, kernel-checked, zero external tools. `REFORMALIZATION`
(library/artifact), not mathematical novelty and not a new Verilog semantics.

## Frozen module and definitions

`SilicaMine/Spec/StatefulXDetector.lean` imports `SilicaMine.Spec.XFreeRefinement`
(`FourState`, `alpha`, `XFree`, `mux4`, `SkidInput4`) and `SilicaMine.Spec.XOptimismCheck`
(`Dom`, `Dom.gamma`, `muxA`, `muxA_sound`, `taint_sound`). It must not modify either file,
and must **not** import `Spec/Gen/PrimFifoD2.lean` / `Spec/YosysPrimFifo.lean` — `underRst`
is a fresh local `Bool`, borrowing OpenTitan's vocabulary only.

```lean
structure XState where
  reg : FourState        -- one-bit register value
  underRst : Bool        -- local reset-uninitialized flag
  muxX : Bool            -- last mux select was X/Z (optimism marker)

def xStep (s : XState) (i : SkidInput4) : XState :=
  { reg := if s.reg = .x then .x else i.inData
    underRst := false
    muxX := false }

def xRun (inp : Nat → SkidInput4) : Nat → XState
  | 0 => { reg := .zero, underRst := false, muxX := false }
  | n + 1 => xStep (xRun inp n) (inp n)

def xReset (s : XState) : XState :=
  { reg := .x, underRst := true, muxX := false }

def xDet (s : XState) : Dom :=
  if s.underRst || s.muxX then .top else
  match s.reg with
  | .zero => .cst false
  | .one  => .cst true
  | .x | .z => .top

def xMux (c : FourState) (t f : XState) : XState :=
  { reg := mux4 c t.reg f.reg
    underRst := t.underRst && f.underRst
    muxX := c = .x || c = .z }
```

Modelling choices: `xStep` makes `.x` absorbing (sticky until an explicit clear), so
`xHold_step` closes by `simp [xStep, h]`. `xDet` is conservative: any uncertainty marker
maps to `.top`, which is always sound under `Dom.gamma`. The mux's `muxX` marker is a
*detector* annotation, not a hardware value — the concrete branch selection is still
`mux4`, so `mux4 .x .one .one = .one` stays X-free while the detector reports `.top`.

## Lemma DAG (leaf first)

```
                        N0  FourState / Dom / SkidInput4 (frozen)
                         |
          +--------------+----------------+
          |                               |
   N1 xStep + xHold_step            N4 xMux + xDet_sound
          |                               |
   N2 xRun + xRun_hold              N5 xMux_sound / xMuxA_sound
          |                               |
   N3 xReset + boundary             N6 xMux_false_positive
          |                               |
          +-------------+  F -------------+
                        |
                   N7 audit (vacuity / 3 mutants / stdlib crosscheck / axioms)
                        |
                   N8 Paper 8 §4 Results + §6 Limitations (additive)
```

- **N0 — value layer (frozen).** `FourState = {zero, one, x, z}`, `alpha : FourState →
  Option Bool`, `XFree v := ∃ b, alpha v = some b`, `SkidInput4 = {inValid, inData,
  outReady}`, `Dom = {cst Bool, taint, top}`, `Dom.gamma`, `mux4`, `muxA`. Hashes of the
  two frozen X modules are in `contract.json`. Nothing here is redefined.
- **N1 — `xHold_step` (first lemma, corrected).**
  ```lean
  theorem xHold_step (s : XState) (i : SkidInput4) (h : s.reg = .x) :
      (xStep s i).reg = .x := by simp [xStep, h]
  ```
  This is the leaf that must compile first. Note the input argument `i` (missing in the
  issue sketch) and `.x` (not uppercase `X`).
- **N2 — multi-cycle hold.**
  `xRun_hold (inp) (t) (h : (xRun inp t).reg = .x) : (xRun inp (t + 1)).reg = .x`
  by unfolding the `Nat.succ` equation of `xRun` and applying N1; optional
  `xSticky_until_clear` lifts to `t + k` by induction on `k`. **This is the stateful
  content that distinguishes the work from expression-level restatements.**
- **N3 — reset boundary.** `xReset_reg_is_x`, `xStep_clear`, and
  `xRst_x_optimism (s) (i) (h : s.underRst = true) : xDet s = .top ∧ (xStep s i).underRst = false`
  by `simp [xReset, xStep, xDet, h]`. Meaning: with the reset flag asserted, `.top` is the
  justified conservative verdict; after deassert, the existing `taint_sound` applies
  unchanged. No `underRst` from other modules is imported.
- **N4 — detector soundness.** `xDet_sound (s) : Dom.gamma (xDet s) s.reg` by
  `cases s` then `cases reg <;> cases underRst <;> cases muxX <;> simp [xDet, Dom.gamma,
  ofBool]`. Small finite check; supporting, not the novelty.
- **N5 — mux soundness.** `xMux_sound (c) (t) (f) : Dom.gamma (xDet (xMux c t f))
  (mux4 c t.reg f.reg)` by the same finite case split; `xMuxA_sound` is a one-line reuse
  of the existing `muxA_sound` (bridge only, no new mux semantics).
- **N6 — false-positive witness.** `xMux_false_positive : ∃ c t f, xDet (xMux c t f) =
  .top ∧ XFree (mux4 c t.reg f.reg)`, instantiated at `c = .x`, `t.reg = f.reg = .one`,
  all flags false: the detector says `.top` because the select is X, yet
  `mux4 .x .one .one = .one` (`mux4_same`) is X-free. This is the optimism witness at the
  *state* layer; the expression-layer `taint_conservative` remains untouched.
- **N7 — audit.** `audit/vacuity.lean` instantiates concrete states
  `(reg=.x, underRst=false)`, `(reg=.zero, underRst=true)`, `(reg=.one, underRst=false)`,
  `mux4 .x .one .zero = .x`, `mux4 .x .one .one = .one`; three mutants must all fail:
  `mutant_x_clears_on_step` (killed by N1/N2), `mutant_reset_clears_reg` (killed by N3),
  `mutant_mux_ignores_x_select` (killed by N6). Stdlib-only
  `scripts/crosscheck/stateful-x-detector.py` independently re-implements the four-valued
  tables and the witness; final line `Checker.finish` with `pass: true`. `#print axioms`
  within `{propext, Classical.choice, Quot.sound}`.
- **N8 — integration.** One import at `SilicaMine.lean` EOF (after line 58), one
  `#print axioms` block in `scripts/check_axioms.lean` after line 347 (before line 349),
  `bash scripts/verify.sh` exit 0, Paper 8 §4 Results + §6 Limitations additive edits;
  author, licence and Artifact Availability are untouched.

## Falsifier decision node (between N2/N6 and N7)

Evaluate before writing the paper text:

| Trigger | Decision |
| --- | --- |
| **F primary** — every new theorem is an expression-level restatement of the existing 32: `xStep` ignores history, `xRun_hold` needs no induction, `underRst` gates no theorem, the mux witness is just `mux4_same` + `taint_conservative` | **Kill** the standalone stateful-detector claim; shrink to an engineering note in Paper 8 §4/§6. Certainty of novelty, not size, is the valuation. |
| **F2** — `xHold_step` closes but `xRun_hold` or `xRst_x_optimism` does not within 8 rounds / 45 min | Report `STUCK: <file> <lemma> <error>`; keep the single-step lemma + vacuity; drop "multi-cycle" from the headline; never weaken a signature. |
| **F3** — typechecking needs any off-limits file | Stop and escalate to the Foreman; no shared-file edits from the worker. |
| None fires | Proceed through N7 → N8. |

## Acceptance recap

G3 `lake build` exit 0, zero `sorry`/`admit`/custom `axiom`; G4 vacuity compiles, all 3
mutants killed, crosscheck passes, axioms in whitelist; G5 `verify.sh` exit 0, clean
worktree removal, committed and pushed. Existing 32 theorems remain intact (additive only).

## Conflict boundary

Off limits: `SilicaMine/Core/`, `Spec/Gen/PrimArbiterPpc*`,
`Spec/YosysPrimArbiterPpcLarge`, `scripts/yosys_to_lean.py`, `bench/`, `papers/rtl-link/`,
`papers/check_papers.py`, `mine_registry.json`, `research/memory/lemma_index.json`,
`research/memory/claims.jsonl`, `docs/index.html`, `docs/mine_dashboard.html`,
`docs/mine_map.md`. Issue #52 Phase 2 runs in worktree `SilicaMine-wt-mrbench`;
the controller reconciles global counts/registers/indexes after both PRs merge.
`docs/novelty_ledger.md` gets exactly one row from Stage 2 (done here).

## Honest scope

One-bit register, one reset flag, one optimism marker. No vectors, multi-bit arithmetic,
`Z` strength, tri-state resolution, gate delay, scheduling, synthesis/timing, external
tools, parser, or full-Verilog claim. Detection only; no X-optimism removal. Not
mathematical novelty — the artifact is the kernel-checked stateful invariant plus witness.

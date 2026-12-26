# Blueprint — `prim-fifo-xbridge` (issue #146)

Status: Stage 2 (G0–G2 documents + typecheck sketch). Classification:
**REFORMALIZATION / artifact-library extension** of #115 `PrimFifoXShadow` and
#46 `YosysPrimFifo` / `Gen.PrimFifoD2`; no mathematical novelty claimed.

## Public claim

For the **already-checked-in** pinned Yosys 0.71 `prim_fifo_sync` image
(`Depth=2, Width=8, Pass=0, Secure=0, NeverClears=0`, 49 cells, JSON SHA-256
`7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`), in a new
additive module `SilicaMine.Spec.PrimFifoXBridge` only:

1. Extend `PrimFifoXShadowState` with `PrimFifoXBridgeInput` (four-state reset
   port + two-state `FifoInput (BitVec 8)`), `PrimFifoXBridgeRun` from an
   **arbitrary initial shadow state `s0`** (all storage lanes may be `.x`),
   `PrimFifoXBridgeOutput` (`outValid`, `outData : Fin 8 → FourState`,
   `inReady`) built from frozen `and4/not4/mux4/primFifoEq4/primFifoEq2Vec`.
2. Define the write-before-read invariant `PrimFifoXBridgeCleanInv`: control
   fields known, valid pointer delta (`wptr = rptr`, `rptr+1`, or `rptr+2` mod
   4), and every **occupied** FIFO lane has known storage bits while
   unoccupied initially-`.x` lanes may stay `.x`.
3. Prove headline `primFifoXBridge_clean_recovery`: under
   `PrimFifoXBridgeCleanProtocol` (cycle-0 reset `.zero` and all reset ports
   in `.zero`/`.one`), for every `t ≥ 1` the four-state output is known and
   decodes to `Gen.PrimFifoD2.out (primFifoXShadowToGState (run t))`.
4. Prove `primFifoXBridge_unknown_reset_obs_failure`: an unknown reset port
   `.x` at cycle 0 gives observer value `1` (non-degenerate failure witness
   for the 2-state per-clock bridge).

Scope: adapted 49-cell image only; projection restricted to reset-deasserted
trajectory after cycle-0 reset (mid-stream reset with active write is the #46
caveat, outside scope); `clr_i=0` fixed; no full Verilog/X semantics, no
physical fault model, no synthesis/timing, no external publication.

## Frozen substrate and anchors

| Path | SHA-256 | Role |
| --- | --- | --- |
| `SilicaMine/Spec/PrimFifoXShadow.lean` | `7cd1e213…` | #115 four-state shadow state/step/toG/decode; imported only |
| `SilicaMine/Spec/Gen/PrimFifoD2.lean` | `a1f47241…` | generated two-state model; imported only |
| `SilicaMine/Spec/XFreeRefinement.lean` | `a1667ac4…` | frozen FourState/and4/or4/not4/mux4 |
| `SilicaMine/Spec/YosysPrimFifo.lean` | `8f6e31c9…` | #46 two-state external RTL link; untouched |
| `SilicaMine/Protocol/SyncFifo.lean` | `009f7b1c…` | FifoInput/FifoOutput |
| `SilicaMine/Core/LatencyRefinement.lean` | `32e8de4c…` | Real observation type |
| `research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json` | `7be1fd1f…` | pinned JSON image, read-only |
| `SilicaMine.lean` / `scripts/check_axioms.lean` | `68063e42…` / `93796892…` | append-only anchors at Stage 3/G5 only |

## New definitions (L1, new module only)

- `PrimFifoXBridgeInput` (`rst_n : FourState`, `inp : FifoInput (BitVec 8)`)
- `PrimFifoXBridgeOut` (`outValid/outData/inReady : FourState`)
- `primFifoXBridgeRun` (`s0`, stream → trajectory; `run 0 = s0`, successor via `primFifoXShadowStep`)
- `primFifoXBridgeReadBit` (four-state read-lane mux using `primFifoEq4`/`primFifoFin2Bit4`/`mux4`)
- `primFifoXBridgeOutput` (pinned `outValid = and4 (not4 empty) (not4 underRst)`, `outData = mux4 outValid readBit .zero` implementing **OutputZeroIfEmpty=1**: empty/reset masks uninitialized storage `.x` to known `.zero`; `inReady = and4 (not4 full) (not4 underRst)`)
- `primFifoXBridgeOutKnown`, `primFifoXBridgeObs` (`0` known / `1` unknown)
- `PrimFifoXBridgeCleanProtocol`, `primFifoXBridgePointersKnown`
- `primFifoXBridgeOccupied`, `primFifoXBridgeValidPtrs`, `PrimFifoXBridgeCleanInv`
- `primFifoXBridgeBitBool`, `primFifoXBridgeOutToFifo`

## Dependency DAG

```
pinned JSON / PrimFifoXShadow (frozen)
  ├─ B1 definitions (input/out/run/readbit/output/known/obs)
  ├─ B2 reset invariant: clean_inv_after_reset
  ├─ B3 step invariant: clean_inv_step (write-before-read; arbitrary .x unoccupied lanes allowed)
  ├─ B4 output known: clean_reset_output_known
  ├─ B5 output decode compatibility: clean_out_compatible
  ├─ B6 headline: clean_recovery (conjunction)
  └─ B7 necessity witness: unknown_reset_obs_failure
        ↓
  B8 vacuity + 5 mutants + independent reviewer mutant
  B9 stdlib exact crosscheck (scripts/crosscheck/prim-fifo-xbridge.py)
  B10 G4/G5 integration (SilicaMine.lean + check_axioms + verify.sh)
```

## Gate plan

- **G0**: this directory (`G0_novelty.md`, `contract.json`, `blueprint.md`,
  `sketches/Skeleton.lean`); contract lint PASS; skeleton `lake env lean` exit 0
  with expected `sorry` warnings only.
- **G1/G2**: freeze definitions in `contract.json`; skeleton remains outside production.
- **G3**: new additive `SilicaMine/Spec/PrimFifoXBridge.lean`, proofs closed,
  no `sorry`/`admit`/custom axiom/`native_decide`/`bv_decide`; `lake build
  SilicaMine.Spec.PrimFifoXBridge` exit 0.
- **G4**:
  - `audit/vacuity.lean` exit 0: all-.x initial storage + clean reset + push
    known word → output known & equals Gen.out; empty/reset all-.x state has
    `mux4 outValid readBit .zero = .zero` (OutputZeroIfEmpty) so output known
    while all storage remains .x; unoccupied lane still `.x` while valid output
    known; unknown reset observer 1; clean all-known
    compatibility; explicit mid-stream reset caveat documented (not claimed).
  - 6 implementer mutants (`audit/mutants/*.lean`) all must FAIL; ≥1 reviewer
    `indep_*.lean` (Stage 4) also killed; mutants target reset pointer,
    push lane write, read lane, unknown reset branch, output formula/decode, and
    missing OutputZeroIfEmpty mask (raw read `.x` exposed when empty/reset).
  - `scripts/crosscheck/prim-fifo-xbridge.py`: stdlib exact evaluator of pinned
    JSON SHA/census/register cells + FourState tables + `PrimFifoXShadowStep`
    / `BridgeRun` / `BridgeOutput` + `Gen.PrimFifoD2`; exhaustive/random clean
    trajectories from all-.x storage; unknown reset/unoccupied witness;
    sabotage variants detect all; `Checker.finish()` JSON report.
  - independent verifier exact arithmetic; axiom whitelist `[propext,
    Classical.choice, Quot.sound]`.
- **G5**: `bash scripts/verify.sh` exit 0; append-only import in
  `SilicaMine.lean` and `#print axioms` in `scripts/check_axioms.lean`; no
  external publication / metadata.

## Falsifiers / kill criteria (frozen in contract)

1. Direct duplicate Lean 4 pinned FIFO X-shadow write-before-read recovery.
2. Wrapper/re-skin: only `primFifoXShadow_known_step_compatible` known-state
   symmetry, known initial storage assumption, `xTopObs` 0/1 degeneracy without
   data compatibility, or `simp`-only collapse.
3. No dependence on pinned 49-cell JSON reset-less `$dff` / 3 `$adff` ARST
   structure.
4. Mid-stream reset storage write or nonzero `clr_i` needed; frozen edit;
   native_decide/custom axiom/sorry; physical fault model/full Verilog claim.
5. Vacuity/mutant/crosscheck/axiom gate failure.

## Non-claims

Adapted 49-cell image only; no byte-identical upstream compile; no full
Verilog X/Z semantics; no synthesis/timing; no mid-stream reset behavior; no
`clr_i` behavior; no physical fault-injection/security completeness; no
mathematical novelty; no publication without explicit user approval.

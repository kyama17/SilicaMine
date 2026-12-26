# G0 novelty — issue #146 `prim-fifo-xbridge` (Pinned OpenTitan prim_fifo_sync X-shadow: write-before-read scoped recovery and X-aware bridge)

- **Task id**: `prim-fifo-xbridge`
- **Issue**: [#146](https://github.com/kyama17/SilicaMine/issues/146)
- **Date**: 2026-12-26 (Stage 2)
- **Stage 0/1 record**: `research/tasks/team-direction-2026-12-26/STAGE0_PROPOSAL.md` §2 FB; issue #146 Stage 1 survey (live arXiv/OpenAlex/Crossref/GitHub logs) and `docs/novelty_ledger.md` Stage 1 row; human Gate #9c130954 option 1 → Stage 2.
- **Public claim (one sentence)**: In a new additive module only (`SilicaMine/Spec/PrimFifoXBridge.lean`, namespace `SilicaMine.Spec`, unique `primFifoXBridge*` prefix, importing frozen `PrimFifoXShadow` / `Protocol.SyncFifo` / `Core.LatencyRefinement`), define four-state output/read/write-before-read invariant over the pinned 49-cell OpenTitan `prim_fifo_sync` X-shadow (`Depth=2, Width=8, Secure=0`, JSON SHA `7be1fd1f…`), and kernel-check that from arbitrary initial storage (all `.x` allowed), cycle-0 clean reset + known reset ports recover known output values and `Gen.PrimFifoD2.out` compatibility for all `t ≥ 1`, with concrete unknown-reset observation failure witness. **Not** a mathematical novelty claim, not full Verilog X semantics, not physical fault model, not publication.
- **Authoritative machine-readable values**: `contract.json`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE** in the queried surfaces. Stage 1 live bounded searches (arXiv HTML 8 queries: all 0 except unrelated 6 hits for `four-valued hardware refinement`; OpenAlex 6 queries: 0 or irrelevant Zenodo; Crossref 3 HTTP 429 + 1 irrelevant; GitHub `prim_fifo_sync language:Lean` 0, other Lean queries empty after bounded search) and local `mine_map` (`SIMILAR_EXISTS` exit 12, only own #46/#58/#50/X targets; no `ALREADY_MINED`/`IN_PROGRESS`) found no Lean 4 pinned prim_fifo_sync X-shadow write-before-read scoped recovery / data-value bridge. Bounded negative evidence only. |
| **Classification** | **REFORMALIZATION / artifact-library extension** of #115 (`PrimFifoXShadow`) and #46 (`YosysPrimFifo` / `Gen.PrimFifoD2`). No mathematical novelty, no general X theory, no full Verilog semantics, no agent-procedure novelty. |
| **確実な新規性 (certainty)** | Certainty is the pinned-image artifact + formal recovery: (a) arbitrary initial storage `.x` is allowed (not assuming `primFifoXShadowKnown s0`); (b) pinned `OutputZeroIfEmpty=1` masks empty/reset outData to known `.zero` (`mux4 outValid readBit .zero`), while `PrimFifoXBridgeCleanInv` separates occupied known lanes from unoccupied initially-`.x` lanes (write-before-read); (c) positive output-known + data-value compatibility with `Gen.PrimFifoD2.out` (not just a top-indicator); (d) pinned cell structure (reset-less 16-bit `$dff` storage / 3 `$adff` ARST cells) is used; (e) negative unknown-reset observer witness; (f) concrete vacuity/mutation/crosscheck plan. |
| **Exact remaining gap** | "Pinned 49-cell OpenTitan prim_fifo_sync 4-state shadow, which holds arbitrary initial storage `.x` on reset; no theorem links arbitrary initial storage through clean reset/write-before-read to known output data values and frozen `Gen.PrimFifoD2.out`, and no failure witness at observer level for unknown reset." |
| **Proceed to Stage 3?** | **Yes**, subject to kill criteria (§4), contract lint PASS, and G2 skeleton typecheck PASS (`sketches/Skeleton.lean`, exit 0, sorry warnings only). |
| **Gate 1 RFC** | **Not needed**: strictly additive new module; frozen definitions/theorems/JSON untouched; append-only anchors only at Stage 3/G5. |
| **Scope boundary** | Adapted 49-cell image only (`Depth=2, Width=8, Pass=0, OutputZeroIfEmpty=1, Secure=0, NeverClears=0`). Projection is reset-deasserted trajectory after cycle-0 reset; mid-stream reset storage write caveat (#46) is explicitly outside scope, `clr_i=0` fixed/non-claim. |
| **Publication** | Prohibited without explicit user approval: no new arXiv version, Zenodo deposit, posting or metadata change. |

## 2. Prior art (Stage 1 live evidence 2026-12-26)

| Prior work | Live verification | What it establishes | Difference / why not duplicate |
| --- | --- | --- | --- |
| #115 `PrimFifoXShadow` (SilicaMine) | local frozen file, G0 #115 | Pinned 49-cell 4-state shadow state/step, known-state compatibility with `Gen.PrimFifoD2.step`, reset keeps storage X, unknown reset all-X, taint/hold/push leaves | Does not define 4-state output/read lane, arbitrary-initial-storage write-before-read invariant, output data-value compatibility, or observer-level negative witness. |
| #46 `YosysPrimFifo` / `Gen.PrimFifoD2` (SilicaMine) | local frozen file, G0 #46 | 2-state link from adapted 49-cell netlist to `Protocol.SyncFifo` | Two-state only; no 4-state X input/storage semantics. |
| InFormal `2612.05161` | arXiv abs HTTP 200 | SystemVerilog FPV → Btor2, 4-state verdict contract | Not Lean, no pinned FIFO shadow write-before-read theorem. |
| Axilicon `2612.18767` | arXiv abs HTTP 200 | Yosys RTL/gate/routed netlist → Lean multi-level model | No persistent 4-state X shadow / reset-less storage recovery; fixed netlist properties. |
| Rtl2lean `2607.16855`, CircuitProver `2607.27259`, LeanHardware `2612.05355` | arXiv abs HTTP 200 | Lean RTL translation / proof library / unbounded refinement | General frameworks; no pinned 49-cell FIFO X-shadow scoped recovery or data compatibility. |
| Chen OOPSLA 2023 `10.1145/3622805`, Lööw PACMPL 2025 `10.1145/3720484` (OpenAlex 200; Crossref 429), Choi–Kim–Kang PACMPL 2025 `10.1145/3763084` | Crossref/OpenAlex 200 | 4-state / 2-state Verilog semantics | No pinned OpenTitan shadow recovery/bridge artifact. |
| Existing SilicaMine X/Z series (#73,#85,#87,#89,#90,#95,#96,#99,#100) and Scoped Recovery (#112–#114) | local ledger / modules | Abstract boundaries and scoped recovery patterns | Different abstract FSM models; `silicon-boundary-x` is saturated/explore:false and not reopened. This task adds pinned netlist reset-less storage write-before-read recovery with exact JSON pin. |

**Falsifier check**: no direct duplicate found in bounded live search; the novelty is artifact/certainty, not a new mathematical theorem. If Stage 2/3 finds a Lean 4 pinned FIFO X-shadow write-before-read recovery/data-value bridge, retract as DUPLICATE.

## 3. Remaining gap / contract plan

- **Definitions**: see `contract.json` and `blueprint.md`; arbitrary initial `s0`; `PrimFifoXBridgeCleanInv` only requires occupied lanes known; `primFifoXBridgeOutToFifo` decodes output data/valid/ready.
- **Headline** `primFifoXBridge_clean_recovery`: under `PrimFifoXBridgeCleanProtocol` (cycle-0 reset `.zero`, all reset ports in `.zero/.one`), for every `t ≥ 1`, output known and decoded output equals `Gen.PrimFifoD2.out (primFifoXShadowToGState (run t))`.
- **Supporting**: reset/step invariant (`clean_inv_after_reset`, `clean_inv_step`), output known/compatible, unknown reset observer failure.
- **Vacuity/mutant/crosscheck** (detailed in contract): all-.x initial storage + push known word; unoccupied lane remains `.x` while valid output known; unknown reset observer=1; 6 implementer mutants (including missing OutputZeroIfEmpty mask) + ≥1 independent reviewer mutant; stdlib crosscheck reads pinned JSON SHA/census/register pins, reimplements FourState/Bridge/Gen separately, tests clean trajectories and sabotage variants.

## 4. Falsifiers / kill criteria

- **F1**: direct prior art Lean 4 pinned FIFO X-shadow write-before-read recovery → DUPLICATE/KILL.
- **F2 wrapper/re-skin**: proof requires known initial storage (`primFifoXShadowKnown s0`), reduces to known-state wrapper of `primFifoXShadow_known_step_compatible`, or observer is only `xTopObs` 0/1 without data compatibility → KILL.
- **F3 pin independence**: statement/witness works for arbitrary FourState arrays and does not use pinned 49-cell JSON reset-less storage / `$adff` ARST structure → KILL.
- **F4 scope/TCB**: needs mid-stream reset projection or `clr_i≠0`, frozen edit, native_decide/custom axiom/sorry, physical fault/full-Verilog overclaim → KILL.
- **F5 audit**: vacuity/mutant/crosscheck/axiom gate failure → KILL/fix.

## 5. Submission / non-claims

- Additive module only; no frozen edits; no registry/artifact metadata changes; no commit/push by this G0 save as requested by Leader only relevant files.
- Non-claims: adapted image, no byte-identical upstream, no full Verilog X/Z, no synthesis/timing, no mid-stream reset, no `clr_i` behavior, no physical fault model/security, no mathematical novelty, no publication without explicit approval.

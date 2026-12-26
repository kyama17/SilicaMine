# G0 novelty — issue #148 `prim-fifo-secure` (OpenTitan prim_fifo_sync Secure=1: multi-module secure-counter external RTL link)

- **Task id**: `prim-fifo-secure`
- **Issue**: [#148](https://github.com/kyama17/SilicaMine/issues/148)
- **Date**: 2026-12-26 (Stage 2)
- **Stage 0/1 record**: `research/tasks/prim-fifo-secure/STAGE0_PROBE.md`（read-only probe PASS 条件付き）; `STAGE1_ISSUE_DRAFT.md`; `docs/novelty_ledger.md`; human Gate #d039273f「進めてください」→ Stage 2。
- **Public claim (one sentence)**: In a new additive module only (`SilicaMine/Spec/PrimFifoSecure.lean`, namespace `SilicaMine.Spec`, unique `SecureFifo*`/`secureFifo*`/`PrimFifoSecure*` prefix, importing frozen `Gen.PrimFifoD2` and `Protocol.SyncFifo`), bind the pinned adapted OpenTitan `prim_fifo_sync` `Secure=1` 140-cell JSON image (SHA `83308703…`), model its 7 `$adff` redundant-counter/error registers + 16-bit reset-less `$dff` storage, and kernel-check the redundant-counter invariant/error-free preservation and one-step projection to frozen `Gen.PrimFifoD2.step`. **Not** a mathematical novelty claim, not physical fault-injection completeness/security, not full Verilog/synthesis semantics, not publication.
- **Authoritative machine-readable values**: `contract.json`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE** in queried surfaces. Local `mine_map`: `SIMILAR_EXISTS` exit 12 (own #46/#58/#50/#115 targets; no `ALREADY_MINED`/`IN_PROGRESS`). Live bounded searches 2026-12-26: GitHub `prim_count language:Lean` → unrelated VCSimpler/ZC only; `prim_count_pkg` → OpenTitan/Caliptra/Verilator SV RTL only; arXiv 6 queries → 0 related (Chypothermia `2609.11442` side-channel attack; `2605.16523` quantum EC), OpenAlex 4 queries → 0 related (one IoT memory-security noise), Crossref 2 queries → generic fault-injection/formal verification only. Bounded negative evidence only. |
| **Classification** | **REFORMALIZATION / artifact-library extension** of #46 `Gen.PrimFifoD2`/`YosysPrimFifo` with a pinned Secure=1 mult-module closure + hand model. No mathematical novelty, no generic secure-counter/fault-tolerance theory, no full Verilog/SystemVerilog semantics, no agent-procedure novelty. |
| **確実な新規性 (certainty)** | Artifact/pin certainty: (a) Secure=1 140-cell adapted JSON reproduced byte-identically twice under Yosys 0.71+164 with exact upstream pin (`prim_count.sv` `ca250480…`, `prim_count_pkg.sv` `8e465ed2…`, `prim_generic_flop.sv` `aee23ae2…`) and documented representation-only shims; (b) exact 7 `$adff` + 16-bit `$dff` register map and pin binding; (c) hand model primary/secondary counter complement invariant/error timing; (d) one-step projection to frozen `Gen.PrimFifoD2.step`; (e) mandatory independent crosscheck/meaning-preservation + vacuity/6 mutants; (f) concrete non-kernel Python evidence 3,000 normal steps + 500 arbitrary reset/clr steps from Stage 0. |
| **Exact remaining gap** | "No Lean 4 artifact pins the Secure=1 OpenTitan prim_fifo_sync closure (140-cell JSON, redundant `prim_count` primary/secondary flops + registered error bits) and proves error-free complement invariant plus projection to the existing Secure=0 generated model; existing #46 is Secure=0, and no Lean secure-counter link was found." |
| **Proceed to Stage 3?** | **Yes**, subject to kill criteria (§4), contract lint PASS, and G2 skeleton typecheck PASS (`sketches/Skeleton.lean`, exit 0, sorry warnings only). |
| **Gate 1 RFC** | **Not needed**: strictly additive new module; frozen Gen.PrimFifoD2 / SyncFifo untouched; append-only anchors at Stage 3/G5 only. |
| **Scope boundary** | Adapted Secure=1 image only (`Depth=2, Width=8, Pass=0, OutputZeroIfEmpty=1, Secure=1, NeverClears=0`); `clr_i=0` fixed; reset-deasserted trajectory after cycle-0 reset (mid-stream reset storage write caveat from #46 is explicitly outside scope). |
| **Publication** | Prohibited without explicit user approval: no arXiv version/Zenodo/posting/metadata changes. |

## 2. Prior art (Stage 1 live evidence 2026-12-26)

| Prior work | Verification | Established | Difference |
| --- | --- | --- | --- |
| #46 `YosysPrimFifo` / `Gen.PrimFifoD2` (SilicaMine) | local frozen | Secure=0 49-cell 2-state external link to `Protocol.SyncFifo` | No Secure=1, no `prim_count` primary/secondary counters/error regs, no 140-cell JSON pin or projection proof. |
| #50/#58/#66/#115/#116 (SilicaMine) | local frozen/ledger | Same pinned OpenTitan commit's `prim_arbiter_ppc`, `prim_fifo_async`, X-shadow series | Different primitives/motifs; no `prim_count` secure closure. |
| Stage 0 probe (this task) | `STAGE0_PROBE.md`, probe shims + JSON | Read-only Yosys 0.71 Secure=1 JSON reproduction/hash; Python evaluator 3,000+500 steps | Not Lean model/proofs; Stage 2 freezes hand model/theorems and crosscheck plan. |
| InFormal `2612.05161`, Axilicon `2612.18767`, Rtl2lean `2607.16855`, CircuitProver `2607.27259`, LeanHardware `2612.05355` | arXiv abs HTTP 200 (Stage 1 review) | Lean/RTL frameworks, netlist conversion, 4-state verdict contract | No pinned OpenTitan `prim_count` Secure=1 closure/model/invariant/projection. |
| Chypothermia `2609.11442` | arXiv HTML search, title/authors | Clock-freezing side-channel attack on OpenTitan secure counter | Attack/security paper, not Lean link/invariant; no structural/projection theorem. |
| Fault-injection/formal verification general literature (e.g. `10.1145/3650212.3685552`, `10.1109/dsdcps00089.2026.00056`) | Crossref 200 title hits | General fault-injection + formal verification | Not OpenTitan `prim_count` Lean link; no pinned JSON/redundant counter invariant. |

**Falsifier check**: direct duplicate not found in bounded live surfaces; novelty is artifact/certainty only. If Stage 2/3 finds an existing Lean Secure=1 OpenTitan link with equivalent invariant/projection, retract as DUPLICATE.

## 3. Remaining gap / contract plan

- **Definitions**: `PrimFifoSecurePin/primFifoSecurePin`, `SecureFifoState`, `secureFifoErr`, `secureFifoSumInv`, `secureFifoReachableInv`, `secureNextCount`, `secureFifoStep` (`clr_i=0`, reset ARST + storage hold; deasserted primary/secondary/error/underRst/storage update), `secureFifoToGState`.
- **Headline** `secureFifo_secure_bridge`: under `secureFifoReachableInv s`, one-step projection to `Gen.PrimFifoD2.step`, `secureFifoErr = false`, and reachable invariant preservation. Supporting: `secureFifo_err_zero_of_reachable`, `secureFifo_one_step_projection`, `primFifoSecure_pin_binding`.
- **Pinned JSON + shim scope** (Stage 0 probe): JSON SHA `83308703…`, 140 cells, 7 `$adff` + 16-bit `$dff`; probe shims `prim_count_pkg.sv` (`aa36f776…`), `prim_flop.sv` (`6645d657…`), `prim_count.sv` (`c3865b4c…`), `prim_util_pkg.sv` (`121c9e80…`) representation-only. Contract explicitly requires **independent crosscheck + meaning-preservation validation** at Stage 2/3.
- **Audit plan**: vacuity with concrete post-reset/push/reset/projection/pin witnesses; 6 implementer mutants + ≥1 independent reviewer mutant; stdlib exact crosscheck including full 140-cell JSON evaluator vs hand model/Gen projection, shim transform scope checks, sabotage variants; axiom whitelist. Mid-stream reset write caveat and `clr_i=0` are non-claims.

## 4. Falsifiers / kill criteria

- **F1 shim meaning-preservation**: shim changes active logic beyond representation-only transformations, or crosscheck cannot detect sabotage/unexpected divergence → KILL/redesign.
- **F2 JSON reproducibility/pin**: clean pinned closure + Yosys 0.71 cannot reproduce 140-cell JSON SHA `83308703…` byte-identically, or census/register pin mismatch → KILL.
- **F3 first lemmas false**: `secureFifo_err_zero_of_reachable` or `secureFifo_one_step_projection` fails under stated invariant/scope or concrete non-vacuous witness missing → KILL.
- **F4 wrapper/re-skin**: proof reduces to #46 `Gen.PrimFifoD2` re-package / generic BitVec arithmetic without new 7-`$adff` redundant-counter invariant and pinned JSON dependence, or known-initial state/simple `simp` wrapper → KILL.
- **F5 scope overclaim**: claims physical fault-injection completeness/security, full Verilog/SystemVerilog semantics, synthesis/timing, mid-stream reset storage-write behavior, nonzero `clr_i`, or mathematical novelty → KILL.
- **F6 audit/TCB**: vacuity/mutant/crosscheck/axiom gate failure, frozen edit, native_decide/custom axiom/sorry → KILL/fix.

## 5. Non-claims

Adapted Secure=1 image only; no byte-identical upstream compile; Yosys JSON serialization and documented shims are trusted base and crosschecked; hand model fidelity checked by independent crosscheck; `clr_i=0`; mid-stream reset storage-write caveat outside scope; no physical fault coverage/security guarantee; no full Verilog/X/four-state/synthesis/timing; no mathematical novelty; no publication/metadata changes without explicit approval.

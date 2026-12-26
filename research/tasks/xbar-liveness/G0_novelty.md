# G0 novelty — issue #147 `xbar-liveness` (Arbitrary-N AXI4-Lite crossbar liveness: fair-slave eventual response and persistent-request eventual service)

- **Task id**: `xbar-liveness`
- **Issue**: [#147](https://github.com/kyama17/SilicaMine/issues/147)
- **Date**: 2026-12-26 (Stage 2)
- **Stage 0/1 record**: `research/tasks/team-direction-2026-12-26/STAGE0_PROPOSAL.md` §4 XL; issue #147 Stage 1 survey (live logs) and `docs/novelty_ledger.md`; human Gate #9c130954 option 1 → Stage 2.
- **Public claim (one sentence)**: In a new additive module only (`SilicaMine/Protocol/Axi4LiteCrossbarLiveness.lean`, namespace `SilicaMine.Protocol.Axi4LiteCrossbarLiveness`, unique `Xbar*`/`xbar_*` prefix, importing frozen `Axi4LiteCrossbar`), define explicit `XbarFairSlave` / `XbarPersistentReq` and kernel-check for every `N > 0`: busy crossbar transactions eventually respond under fair slave, an in-range master persistently requesting from arbitrary start time `t0` eventually receives `mresp` at some `t ≥ t0`, and concrete N=2 fair-stream (`both served`) / unfair-stream (`not fair`, `never served`) witnesses hold; **not** a fixed cycle bound, full AXI4 protocol, or mathematical novelty claim.
- **Authoritative machine-readable values**: `contract.json`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE** in queried surfaces. Stage 1 bounded searches: arXiv HTML 8 queries 0 except Axilicon `2612.18767` (fixed netlist crossbar 2 properties, no liveness); OpenAlex direct 6 queries count 0; Crossref 200 hits are fixed/NoC model-checking works (`10.1007/978-981-16-6940-8_9` Das–Karfa 2021 NoC starvation-freedom model checking, `10.1109/icgcs.2010.5543050` Chen 2010, `10.1109/issoc.2014.6972449` Zaman–Hasan 2014, `10.1007/978-981-10-7470-7_74` Das 2017, `10.1109/access.2022.3199671` Das 2022, AXI-Interconnect^RT `10.1109/rtas52030.2021.00046`, SV/UVM AXI4-Lite arbitration `10.1109/southeastcon51012.2023.10115141`, round-robin arbiter design `10.1109/isss.2002.1227185`, P2R2 `10.1016/j.vlsi.2014.11.002`), no arbitrary-N Lean 4 AXI4-Lite crossbar liveness theorem found. GitHub code searches were empty/403 rate-limited (bounded negative). Local `mine_map` SIMILAR_EXISTS exit 12 (own `proto_axi4lite_crossbar`, `proto_rr_arbiter`, `proto_axi4_lite`, `spec_arbiter_liveness_abstract`; no `ALREADY_MINED`/`IN_PROGRESS`). |
| **Classification** | **REFORMALIZATION / artifact-library extension** of frozen `Axi4LiteCrossbar` (#126) + `RoundRobinArbiter` + `Axi4Lite` liveness. No mathematical novelty, no general NoC liveness theory, no full AXI4 compliance, no RTL/X/four-state claim. |
| **確実な新規性 (certainty)** | Artifact/link certainty: (a) explicit fair-slave predicate with existential future response (no fixed bound); (b) Phase 1 busy eventual response via direct `xbarStep` busy-cycle induction and least future `slaveResp` time (first-response completion via frozen `xbar_resp_is_completed_owner`, no fixed bound); (c) Phase 2 transaction-level persistent service from arbitrary start time `t0` via crossbar busy periods and cyclic rank `(i + N - ptr) % N` progress; (d) concrete N=2 fault-free witness and unfair witness; (e) additive unique module, no frozen edits, exact Boolean/Nat model with stdlib crosscheck/mutants/vacuity. Bounded live search supports the gap only. |
| **Exact remaining gap** | "#126 proves only safety/routing/owner-lock with liveness an explicit non-claim; `RoundRobinArbiter.arbiter_starvation_free` covers immediate 1-cycle arbiter grants and `Axi4Lite` bounded-cycle liveness covers single slave only. No Lean 4 arbitrary-N theorem connects fair slave eventual response across variable busy periods to persistent requester eventual `mresp` through the crossbar owner lock and pointer advance." |
| **Proceed to Stage 3?** | **Yes**, subject to kill criteria (§4), contract lint PASS, and G2 skeleton typecheck PASS (`sketches/Skeleton.lean`, exit 0, sorry warnings only). |
| **Gate 1 RFC** | **Not needed**: strictly additive new module; frozen `Axi4LiteCrossbar` / `RoundRobinArbiter` untouched; append-only anchors at Stage 3/G5 only. |
| **Scope boundary** | `0 < N` arbitrary; transaction-level single-slave liveness only. No fixed cycle bound (slave delay arbitrary but finite under `XbarFairSlave`); no full AXI4 bursts/IDs/outstanding/multi-slave/response data/error/backpressure scheduler; no RTL/Yosys/X/four-state; `N=0` excluded; no publication. |
| **Publication** | Prohibited without explicit user approval: no arXiv version/Zenodo/posting/metadata changes. |

## 2. Prior art (Stage 1 live evidence 2026-12-26)

| Prior work | Verification | Established | Difference |
| --- | --- | --- | --- |
| #126 `Axi4LiteCrossbar` (SilicaMine) | local frozen file | N-parametric transaction-level crossbar safety, owner lock, response routing, findGrant grant spec | Liveness/starvation-free explicitly non-claim; no `XbarFairSlave`, no eventual response/service. |
| #124 `I2cArbitration` / #125 `AsyncHandshake` | local frozen / issue records | different protocol models (I2C arbitration / async handshake) | unrelated model; no crossbar liveness. |
| `RoundRobinArbiter.arbiter_starvation_free` | local frozen | continuously asserted request granted within N+2 cycles for immediate arbiter circuit | assumes grant every cycle; no busy/slaveResp transaction duration or crossbar owner lock. |
| `Axi4Lite` liveness (`axi_slave_b_liveness`, `axi_slave_r_liveness`) | local frozen | single-slave bounded-cycle response when request accepted | single slave only, no multi-master crossbar/fairness/persistent service. |
| Das & Karfa 2021, `10.1007/978-981-16-6940-8_9` (OpenAlex `W4200117555`, Crossref 200 retry) | live DOI/title matched | formal modeling/verification of NoC starvation freedom | fixed model-checking method, not arbitrary-N Lean 4 AXI4-Lite crossbar theorem. |
| Chen et al. 2010, `10.1109/icgcs.2010.5543050`; Zaman–Hasan 2014, `10.1109/issoc.2014.6972449`; Das 2017 `10.1007/978-981-10-7470-7_74`; Das 2022 `10.1109/access.2022.3199671` | Crossref/OpenAlex 200 | NoC router/NoC starvation-freedom/deadlock/progress model checking (SPIN/FSM) | model checking, not Lean kernel theorem/parametric crossbar link. |
| Axilicon `2612.18767` | arXiv abs 200 | fixed internet crossbar 2,244 FF netlist properties | fixed parameters, no fair-slave liveness/persistent service. |
| AXI-Interconnect^RT 2021 `10.1109/rtas52030.2021.00046`; SV/UVM AXI4-Lite arbitration 2023 `10.1109/southeastcon51012.2023.10115141`; Shin 2002 `10.1109/isss.2002.1227185`; P2R2 2015 `10.1016/j.vlsi.2014.11.002` | Crossref 200 / OpenAlex 200 | real-time AXI interconnect, verification IP, round-robin arbiter design | no arbitrary-N Lean liveness theorem. |

**Falsifier check**: direct duplicate not found in bounded live surfaces; if Stage 2/3 finds an arbitrary-N Lean crossbar liveness theorem with fair-slave eventual response + persistent service, retract as DUPLICATE.

## 3. Remaining gap / wire plan

- Definitions and theorem statements in `contract.json` / `blueprint.md`: `XbarFairSlave`, `XbarPersistentReq`, `xbarFairWitnessInput`, `xbarUnfairInput`, `xbar_busy_eventually_response`, `xbar_persistent_eventually_served` and N=2 fair/unfair witness theorems.
- Proof approach (Stage 3): Phase 1 by direct `xbarStep` induction over busy cycles using the fair-slave minimal future `u ≥ t` with `slaveResp` (first-response completion via frozen `xbar_resp_is_completed_owner`, no fixed bound); Phase 2 from arbitrary `t0` (completing any transaction already busy at `t0` first, then idle-grant pointer progress toward persistent `i` with decreasing scan offset and finite `N`; fairness supplies termination of each busy period, not a fixed bound).
- Audit plans: vacuity concrete N=2/N=3/N=4 traces; 5 implementer mutants + ≥1 independent reviewer mutant; stdlib exact crosscheck over N∈{1,2,3,4} with fair/unfair schedules and sabotage variants; axiom whitelist.

## 4. Falsifiers / kill criteria

- **F1**: direct prior art Lean 4 arbitrary-N AXI4-Lite crossbar liveness → DUPLICATE/KILL.
- **F2**: fairness predicate assumes a specific response cycle or directly implies conclusion; satisfiable/triviality failure → KILL.
- **F3**: proof merely wraps `arbiter_starvation_free` / `xbar_nonpreempt_response_to_locked_owner`, lacks crossbar busy-transaction liveness and cyclic pointer progress → wrapper/re-skin KILL.
- **F4**: unfair stream does not break liveness, or only fixed-N decide/finite enumeration → KILL.
- **F5**: requires full AXI4 burst/ID/multi-slave/backpressure/X model, frozen edit, native_decide/custom axiom/sorry → scope/TCB KILL.
- **F6**: vacuity/mutant/crosscheck/axiom gate failure → KILL/fix.

## 5. Non-claims

Adapted transaction-level crossbar model only; fair-slave assumption is a modeling premise (not physical slave guarantee); no fixed cycle bound; no full AXI4 protocol/multi-slave/backpressure scheduler; no RTL/Yosys/X/four-state; no mathematical novelty; no publication/metadata changes without explicit approval.

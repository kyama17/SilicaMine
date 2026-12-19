# G0 novelty — issue #125 `async-four-phase-handshake` (Asynchronous four-phase bundled-data handshake: event-trace capture safety, exact reachability, phase/determinism, active payload stability, setData guard necessity and non-vacuous witnesses)

- **Task id**: `async-four-phase-handshake`
- **Issue**: [#125](https://github.com/kyama17/SilicaMine/issues/125)
- **Date**: 2026-12-19 (Stage 2)
- **Stage 0 / Stage 1 record**: issue #121 Stage 0 RFC and typechecked probe
  `research/tasks/next-motif-rfc/sketches/Stage0Probe.lean` (HS section, exit 0,
  no sorry/admit/custom axioms/`decide`/`native_decide`); issue #125 Stage 1
  survey comment (2026-12-19) and `docs/novelty_ledger.md` Stage 1 row at
  ledger commit `4a47790`, read in full.
- **Public claim (one sentence)**: in a new additive pure-prelude module only
  (`SilicaMine/Protocol/AsyncHandshake.lean`, module/namespace
  `SilicaMine.Protocol.AsyncHandshake`, unique `Hs*`/`hs_*` prefix), define
  the Boolean atomic-event four-phase bundled-data request/acknowledge
  event-trace model and kernel-check a safety-only finite-trace API consisting
  of arbitrary-`List HsEvent` capture safety, exact reachability
  characterization (`HsInv s ↔ ∃ es, HsTrace hsInit es s`; exactly 12 of 16
  states reachable), phase/event-order characterization, transition
  determinism, in-flight trace payload stability, trace append closure, an
  explicit weakened-relation `setData`-guard-necessity counterexample, and
  non-empty concrete witnesses (5-event complete transaction and `ack = true`
  endpoint `(true,true,true,true)`), with a stdlib exact crosscheck,
  implementer mutants and independent reviewer mutant, vacuity witness, and
  axiom audit. **Not** a mathematical novelty claim, **not** a full
  asynchronous circuit/RTL/Tangram/synthesis claim, and evidently **not** a
  liveness/fairness claim (safety-only finite-trace scope).
- **Authoritative machine-readable values** are in `contract.json`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE** in the queried surfaces. Stage 1 live API/GitHub code-search and Stage 2 local namespace/registry/frozen-boundary checks found classical handshake-circuit theory, de-synchronization, HOL/Workcraft/ACL2/timed-automata models, and Lean 4 compiler/hardware frameworks (Wavelet/Let It Flow, Axilicon, LeanDY), but no Lean 4 mechanization of a four-phase bundled-data atomic-event req/ack trace model with capture-safety, exact reachability, phase/event-order, determinism, active payload stability, explicit guard-necessity counterexample, concrete `ack = true` endpoint witness, and independent audit artifact. Bounded negative evidence only. |
| **Classification** | **REFORMALIZATION / artifact-library extension** of the existing frozen SilicaMine protocol library (frozen clocked/synchronous `Core/Circuit`, `Protocol/CdcFifo`, `Protocol/CdcLatency`, `Spec/PrimFifoAsyncModel`, `Spec/CdcFifoAsync`, `Protocol/ValidReady`, `Protocol/SkidBuffer`). **No mathematical novelty, no new handshake theory, no full async circuit/C-element/delay-line/RTL/synthesis claim, no analog timing/metastability/electrical claim, no liveness/fairness/deadlock-freedom claim.** |
| **確実な新規性 (certainty of novelty)** | The contribution is an **additive reusable Boolean protocol event-trace model + exact reachability/guard-adequacy API + concrete witness/audit artifact**, not a new theorem template. Certainty comes from: (a) the Stage 1 probe weaknesses are explicitly removed — the probe's `hs_trace_ack_captured` is a 5-constructor one-step invariant plus `List` induction, `hs_step_payload_stable` is a 5-case `rfl`/`simp` leaf, `hs_rejects_data_change_during_req` is a constructor guard contradiction, and `hs_complete_transaction_witness` ends with `ack = false` making the `HsInv` conclusion vacuous; the Stage 2 headline instead conjoins arbitrary-trace capture safety, exact reachability `HsInv s ↔ ∃ es, HsTrace hsInit es s` (12 reachable / 4 unreachable candidate states), phase/event-order correspondence, determinism, active-trace payload stability, trace append closure, an explicit weakened-relation `setData`-guard-necessity counterexample reaching `ack = true ∧ rxData ≠ data`, and a non-empty concrete `ack = true` endpoint witness reaching `(true,true,true,true)` where the `HsInv` conclusion is non-vacuous; (b) all definitions and 18 theorem statements typecheck in the G2 skeleton under `set_option autoImplicit false` (exit 0, 18 expected `sorry` warnings only) and closed proofs for all definitions and 18 statements were independently checked in a scratch Lean file outside the repo (`/tmp/opencode/AsyncHandshakeFeasibility.lean`, exit 0, zero `sorry`, no Mathlib import, headline `#print axioms` only `[propext]`); (c) the model is Boolean/prelude-only and finite (16 states, 5 event constructors / 6 concrete event actions), so exact reachability, guard necessity and arbitrary-interleaving trace properties are independently reconstructible by a stdlib-only Python crosscheck with sabotage variants; (d) the claim is scoped additive with unique names, no frozen edits, explicit safety-only finite-trace scope, honest non-claims, and no external publication. Bounded negative search supports the gap only; it is not a proof of absence. |
| **Value statement** | Value is the *certainty* that the four-phase bundled-data event-trace model, its capture-safety/ exact-reachability / phase-order / determinism / active-stability API, its guard-necessity counterexample and non-vacuous witness close additively over the frozen protocol library with exact, non-vacuous, kernel-checkable statements and a precise non-claim boundary — not the size of the result (Morihata-lab memo). |
| **Exact remaining gap** | "Frozen protocol library is clocked/synchronous (`Core/Circuit` `SeqCircuit`/`invariant_holds`; `CdcFifo`/`CdcLatency` 2-clock schedules/Gray/bounded gap; `PrimFifoAsyncModel`/`CdcFifoAsync` sampled/metastability-resolve semantics; `ValidReady` clocked valid/ready backpressure)": additive uniquely named `SilicaMine.Protocol.AsyncHandshake` clock-free atomic-event four-phase bundled-data req/ack model with definite guards (`setData`/`raiseReq` require `req = false ∧ ack = false`; `capture` requires `req = true ∧ ack = false` and sets `ack := true, rxData := s.data`; `lowerReq` requires `req = true ∧ ack = true`; `lowerAck` requires `req = false ∧ ack = true`), `HsTrace` finite interleavings, `HsInv`, `HsPhase`/`HsPhaseStep`, `HsActiveTrace`, explicit weakened `HsWeakStep`/`HsWeakTrace`; strengthened headline `hs_event_trace_safety_and_guard_adequacy`; supporting `hs_step_inv`, `hs_trace_inv`, `hs_trace_ack_captured`, `hs_step_payload_stable`, `hs_active_trace_sound`, `hs_trace_append`, `hs_step_phase`, `hs_step_deterministic`, `hs_stable_trace_data`, `hs_inv_iff_reachable`, `hs_weakened_setData_guard_breaks_capture_safety`, `hs_ack_endpoint_witness`, `hs_complete_transaction_witness`, `hs_rejects_data_change_during_req`, `hs_bad_state_unreachable`, `hs_init_inv`, `hs_empty_trace_witness`; vacuity witness with 12-state constructive enumeration and `ack = true` endpoint, >=9 implementer mutants + >=1 reviewer independent mutant, stdlib exact crosscheck with sabotage detection, axiom whitelist and `verify.sh` gate. |
| **Proceed to stage 3?** | **Yes**, subject to kill criteria in §6 and contract lint + G2 skeleton typecheck (`contract.json`, `blueprint.md`, `sketches/Skeleton.lean`; skeleton exit 0 with `sorry` warnings only). Contract lint PASS; skeleton typecheck PASS; scratch closed feasibility PASS. |
| **Gate 1 RFC** | **Not needed**: strictly additive new pure-prelude module `SilicaMine/Protocol/AsyncHandshake.lean` with unique namespace and no frozen modifications; no existing protocol definition/theorem is changed. Frozen SHA-256 anchors re-measured on current `main` and recorded in `contract.json#definitions_frozen` (`SilicaMine.lean` and `scripts/check_axioms.lean` anchors advanced from Stage 1 due to recent merged tasks' append-only lines; no frozen edit by this task). |
| **Liveness/fairness scope decision** | **Explicit safety-only / finite-trace scope.** Fairness, liveness, progress, termination and deadlock-freedom are **out of scope** and listed as non-claims: in an environment-driven atomic-event model the environment can indefinitely decline to issue `raiseReq`/`capture`/`lowerReq`/`lowerAck`, so completion cannot be guaranteed without new infinite-trace/fairness semantics (which would require a separate Gate 1 / RFC). This Stage 2 does not claim and does not require liveness. |
| **Cross-task hazard** | Issues #112 (paused), #114 (Stage 3), #123/#126 (Stage 1 candidates), #124 (done) are separate; their files/worktrees are untouched. Unrelated dirty main-tree files (`docs/paper_radar.md`, `research/seeds.jsonl`, `research/logs/seed_digest.md`, `research/logs/auto_refill.jsonl`, untracked `research/paper_drafts/silicon-boundary-x-motif-saturation.md`) are untouched and never swept into commits. No external publication, artifact-v1.6, Zenodo or alphaXiv metadata changes. |
| **Publication** | **Prohibited** without explicit user approval: no new arXiv version, no Zenodo deposit, no external posting, no change to artifact-v1.6/Zenodo/alphaXiv metadata. |

## 2. Query log (dates, surfaces, results)

### Stage 1 live survey (2026-12-19, recorded in issue #125 Stage 1 comment; not re-fabricated)

- **Local registry / corpus**: `python3 scripts/mine_map.py check "<topic>" --external`:
  - `HsTrace` / `HsInv` / `hs_trace_ack_captured` / `4-phase handshake guard capture safety` → **CLEAR_TO_MINE (exit 0)**.
  - `four-phase asynchronous handshake bundled data event trace` and `async handshake event trace invariant` → **SIMILAR_EXISTS (exit 12)** only for vocabulary neighbours (`core_circuit` / `spec_prim_fifo_async_model` / `spec_cdc_fifo_async` / Yosys prim FIFO / X / power / clock-gate / RTL), no `ALREADY_MINED` or `IN_PROGRESS`.
  - Local Lean grep found no production collision for `HsState`, `HsEvent`, `HsStep`, `HsTrace`, `HsInv`, `hsInit`, `raiseReq`, `lowerReq`, `lowerAck`, `AsyncHandshake`; local models are all clocked/sampled/sync (`Core/Circuit`, `Protocol/CdcFifo`, `Protocol/CdcLatency`, `Spec/PrimFifoAsyncModel`, `Spec/CdcFifoAsync`, `Protocol/ValidReady`, `Protocol/SkidBuffer`).
- **arXiv API HTTP 200** (bounded): `all:"four-phase handshake"`=0,
  `all:"4-phase handshake"`=2 (2018/2019 dual-rail adder only),
  `all:"bundled data" AND all:"asynchronous"`=7 (design/timing),
  `all:"handshake" AND all:"Lean"`=0, `all:"asynchronous circuit" AND all:"Lean"`=0,
  `all:"handshake circuit"`=0, `all:"asynchronous dataflow" AND all:"Lean"`=1
  (Let It Flow only), `all:"speed-independent" AND all:"verification"`=0,
  `abs:"handshake" AND abs:"Lean 4"`=0, `all:"handshake" AND all:"event trace"`=0.
- **OpenAlex HTTP 200** (bounded): broad counts `four-phase handshake` 33948,
  `bundled data asynchronous handshake formal verification` 678,
  `asynchronous handshake Lean 4` 537, `handshake circuit event trace invariant` 835,
  `asynchronous circuit formal verification Lean` 1171,
  `"four-phase handshake" formal verification` 113 (classical HOL/model/Petri/tool
  and Let It Flow etc.),
  `"four-phase handshake" Lean` 2 (unrelated noise),
  `"bundled data" Lean` 137 (manufacturing/theorem noise),
  `"handshake circuit" Lean` 3 (noise),
  `handshake event trace Lean 4` 2210 (LeanDY/crypto/TLS noise).
  No direct Lean 4 4-phase bundled-data capture artifact in top results.
- **Crossref**: initial `four-phase handshake` / `bundled data handshake` queries
  returned 429 (UNVERIFIED); retry 200. `asynchronous handshake formal verification` /
  `four-phase handshake formal verification` / `asynchronous handshake Lean` /
  `bundled-data asynchronous circuit` returned 200 with hardware/testing/classical
  work only. DOI `10.1017/cbo9780511585777` and `10.1145/3808263` direct lookups 200.
- **GitHub code search (authenticated bounded, relevance-ranked)**:
  `"four-phase handshake" language:Lean`=0, `raiseReq language:Lean`=0,
  `lowerAck language:Lean`=0, `"bundled-data" language:Lean`=3 (unrelated CompPoly),
  `four-phase handshake` all languages=579 (OpenTitan/Caliptra RTL etc. only),
  `handshake language:Lean`=1504 (TLS/network/crypto dominant);
  `HsEvent language:Lean`=91 / `HsTrace language:Lean`=18 are unrelated
  coincidental hits, so symbol search is non-diagnostic. Coq/Isabelle also showed
  no direct async bundled-data capture invariant. GitHub evidence is bounded
  negative and not universal absence.
- **External prior works (title/metadata/abstract checked at Stage 1)**:
  - van Berkel–Rem *Handshake Circuits* (Cambridge 1994,
    `10.1017/cbo9780511585777`, Crossref/OpenAlex): classical handshake
    circuits/Tangram compiler correctness; not a Lean artifact.
  - Lin–Cai–Surbatovich *Let It Flow* / Wavelet (PACMPL 10:405–429, 2026,
    `10.1145/3808263`, arXiv `2608.05451v1`): Lean 4 compiler passes for
    latency-insensitive dataflow with forward simulation/determinacy/
    deadlock-freedom; arXiv HTML shows `four-phase`=0/`4-phase`=0/`bundled`=0/
    `capture`=0/`request/ack`=0/`req/ack`=0; different layer (compiler/dataflow).
  - Joyce 1990 HOL `10.1007/978-1-4471-3534-0_19`; Cerone–Milne 2000
    `10.1007/3-540-40922-x_16`; WORKCRAFT ASYNC 2020
    `10.1109/async49171.2020.00016`; Blunno et al. de-synchronization 4-phase
    protocols ASYNC 2004 `10.1109/async.2004.1299296` (nearby, re-checked at
    Stage 2 G0); Peeters–van Berkel `10.1109/wcadm.1995.514642`.
  - Bozga et al. timed automata ENTCS 2002
    `10.1016/s1571-0661(04)80468-7`; Verbeek–Schmaltz ACL2 EPTCS 2013
    `10.4204/eptcs.114.6`; Sakib et al. PCHB TVLSI 2019
    `10.1109/tvlsi.2019.2937087`; Gimenez et al. bundled-data STA ASYNC 2018
    `10.1109/async.2018.00036`; Nielsen et al. Yak ASYNC 2023
    `10.1109/async58294.2023.10239566`, arXiv `2308.04189v1`; Hu–Li QRS-C 2019
    `10.1109/qrs-c.2019.00092`.
  - Lean near-misses: LeanDY `2607.03406` (crypto protocol type/trace
    verification); Axilicon `2612.18767v1` (Yosys netlist→Lean 4 framework;
    clock/async-reset/metastable capture/CDC nearby, but no four-phase
    bundled-data req/ack trace invariant artifact found).

### Stage 2 observation record and local verification (2026-12-19, this agent)

- **No new live searches fabricated**: Stage 1 live evidence above is the live
  survey carried into Stage 2. Stage 2 performed local checks only.
- **Local namespace / collision check**: `grep -rn` over `SilicaMine/` for
  `HsState|HsEvent|HsStep|HsTrace|HsInv|hsInit|raiseReq|lowerReq|lowerAck|AsyncHandshake`
  returned no production hits; `SilicaMine/Protocol/` has `Axi4Lite`,
  `CdcFifo`, `CdcLatency`, `I2cArbitration`, `RoundRobinArbiter`, `SkidBuffer`,
  `SyncFifo`, `TileLinkUL`, `ValidReady` and no `AsyncHandshake.lean`. Stage 1
  mine_map local/external queries for `HsTrace`/`HsInv`/
  `hs_trace_ack_captured`/`4-phase handshake guard capture safety` were
  `CLEAR_TO_MINE` (exit 0); topic queries only had clocked/X/RTL vocabulary
  neighbours (`SIMILAR_EXISTS`, exit 12). Unique new module/namespace/prefix
  avoids all production and task-sketch names.
- **Frozen boundary check and SHA-256 anchors**: current `main` (after recent
  merged tasks, including append-only lines in `SilicaMine.lean` and
  `scripts/check_axioms.lean`) was measured read-only:
  `SilicaMine/Core/Circuit.lean` `05160f8a2aa5e8a22b4189ea205ee8167ad7fb90f123f8cc0b270a389596230b`,
  `SilicaMine/Protocol/CdcFifo.lean` `65237beafd6219e55e0a9ad3b14352234e3a13a3ee08a565acf7e974f402be30`,
  `SilicaMine/Protocol/CdcLatency.lean` `39e077b92c91538cc36e5d058467aa82b3ae952fe7c13a2a63e6f07443bfe700`,
  `SilicaMine/Spec/PrimFifoAsyncModel.lean` `ba956252a36278303fd0412625fb28f41dc568da7eff9c1c5caadfb3958d0b8f`,
  `SilicaMine/Spec/CdcFifoAsync.lean` `a59c908d9d44afe4744c337379c14a0572275cf5b326455c639182aa96f14dc2`,
  `SilicaMine/Protocol/ValidReady.lean` `e5416a80502432091755385bff7ec2ac25fd635078831cec4544e8cc3da34e5e`,
  `SilicaMine/Protocol/SkidBuffer.lean` `2c1017abe268fd9f8d2065b647069e102df7d618d0d1ee77286d797ef6e3c653`,
  `SilicaMine.lean` `fbc24ca525f7b6174d6e4859693db0317f71ac7a8524b33a1e1d595ede7286ce`,
  `scripts/check_axioms.lean` `0ec74d8f60e6b8df02bb37e853c3fcc0d736ada94a9d26aa84e4d547de5e1535`.
  The latter two advanced from Stage 1 prefixes (`c37a7f11…`/`0dfca63a…`)
  because of recent merged tasks' append-only imports/axiom prints; no frozen
  file was edited by this task, and the current full hashes are recorded in
  `contract.json#definitions_frozen`.
- **Stage 2 scratch feasibility (outside repo, not committed)**:
  `/tmp/opencode/AsyncHandshakeFeasibility.lean` defines the full model and
  closes all 18 frozen theorem statements (definitions, `hs_trace_from_inv`
  constructive 12-state reachability helper using explicit event traces,
  all supporting theorems, and the conjunction headline) with
  `lake env lean` **exit 0**, zero `sorry`, no Mathlib import; `#print axioms`
  for `hs_event_trace_safety_and_guard_adequacy` reports only `[propext]`.
- **G2 skeleton check**: `lake env lean research/tasks/async-four-phase-handshake/sketches/Skeleton.lean`
  → **exit 0**, expected 18 `sorry` warnings only, under
  `set_option autoImplicit false`. Definitions and statements compile against
  the Lean prelude only.
- **Contract lint**: `scripts/audit_runner.py` `lint_contract` on
  `research/tasks/async-four-phase-handshake/contract.json` → `errors: []`,
  **PASS**; headline statement contains no `True`/`False`/`sorry`/`admit`/
  `by trivial` forbidden patterns and `formal.theorem` is present in
  `formal.statement`.
- **Bounded negative caveat**: No live duplicate was found in the queried
  Stage 1 surfaces; this remains bounded negative evidence, not a proof of
  universal absence.

## 3. Stage 1 safeguards mapped to Stage 2 frozen contract

| Safeguard | How frozen |
| --- | --- |
| 1. Additive / frozen, unique namespace | New module path `SilicaMine/Protocol/AsyncHandshake.lean`, module/namespace `SilicaMine.Protocol.AsyncHandshake`, declarations prefixed `Hs*`/`hs_*` (`HsState`, `HsEvent`, `HsStep`, `HsTrace`, `HsInv`, `HsPhase`, `HsPhaseStep`, `HsActiveTrace`, `HsWeakStep`, `HsWeakTrace`, `hsInit`, `hs_*`); no imports beyond the Lean prelude; no frozen protocol module or generated file edited; `SilicaMine.lean` and `scripts/check_axioms.lean` only append at Stage 3/G5; `definitions_frozen` records measured SHA-256 anchors and null hash for the new module. Gate 1 RFC not needed. |
| 2. Strengthened headline / de-tautologization | Headline `hs_event_trace_safety_and_guard_adequacy` conjoins (i) arbitrary `List HsEvent` trace capture safety, (ii) exact reachability `HsInv s ↔ ∃ es, HsTrace hsInit es s` (12 reachable / 4 unreachable states), (iii) phase/event-order characterization `hs_step_phase` with `HsPhase`/`HsPhaseStep` (0→0/1→2→3→0 and enabled event classes), (iv) transition determinism, (v) trace-level in-flight payload stability on `HsActiveTrace`, (vi) trace append closure, (vii) explicit weakened-relation `setData` guard counterexample using `HsWeakStep`/`HsWeakTrace`, and (viii) non-empty concrete `ack = true` endpoint witness `(true,true,true,true)`. Supporting theorem signatures freeze all probe leaves (`hs_trace_ack_captured`, `hs_step_payload_stable`, `hs_rejects_data_change_during_req`) as corollaries/leaves. Proofs must use structural induction/case analysis, not `decide`/`native_decide`/finite enumeration alone. |
| 3. Concrete vacuity / negative witnesses | `audit/vacuity.lean` plan freezes: non-empty 5-event transaction `hs_complete_transaction_witness`; concrete `ack = true` endpoint `hs_ack_endpoint_witness` (`[setData true, raiseReq, capture]` → `(true,true,true,true)`, non-vacuous `HsInv` conclusion); guard rejection `hs_rejects_data_change_during_req`; bad-state unreachability `hs_bad_state_unreachable` and explicit 4 bad states; empty-trace/quiescent edge `hs_empty_trace_witness`/`hs_init_inv`; explicit constructive trace witnesses for all 12 reachable states; headline conjunct instantiations. No empty/`False` assumptions and no vacuous ack=false-only evidence. |
| 4. Mutants / reviewer plan | Acceptance requires 9 implementer mutants (`mutants: 9`) covering `setData` guard removal/weakening (ack-only), capture assignment inversion (`rxData := !s.data`), missing capture `ack = false` guard, `lowerReq`/`lowerAck` guard swap, phase-order swap, nondeterministic second capture target, reachability bad-state mutation, and witness endpoint mutation; all must fail `lake env lean` (killed). Stage 4 reviewer must author >=1 `indep_*.lean` mutant from the contract only (`--require-independent-mutants 1`), all killed. |
| 5. Independent exact crosscheck | `scripts/crosscheck/async-four-phase-handshake.py` (stdlib only, no Lean import) re-implements all 16 states, concrete events, guarded `HsStep`, traces, `HsInv`, `HsPhase`/`HsPhaseStep`, `HsActiveTrace`, weakened relation; checks reachable set = 12 = `HsInv` states, 4 bad states unreachable, determinism, guard rejection, phase/event correspondence, all small trace interleavings invariant preservation, trace append, active-trace data stability, 5-event transaction, `ack = true` endpoint non-vacuity, empty trace, and weakened counterexample; runs sabotage variants (guard removals, assignment/order flips, phase swap, nondeterminism, witness mutation, invariant weakening) that MUST fail and be detected; ends with `Checker.finish()` JSON. |
| 6. Axioms / build / purity | Axiom whitelist `[propext, Classical.choice, Quot.sound]`; `#print axioms` block planned in `scripts/check_axioms.lean` at G5 for headline and key companions; no `sorry`/`admit`/custom axiom/`native_decide`/`bv_decide`; `lake build SilicaMine.Protocol.AsyncHandshake` and `bash scripts/verify.sh` exit 0 at Stage 3/G5. |
| 7. Scope non-claims | Non-claims freeze: analog delay/metastability/electrical timing; full async circuit/C-element/delay line/RTL/synthesis; multi-bit or arbitrary payload (Bool fixed); reset origin/initialization; fairness/liveness/deadlock-freedom; SVA/SystemVerilog; handshake circuit/Tangram compiler correctness; no mathematical novelty; no external publication or artifact-v1.6/Zenodo/alphaXiv metadata change. Liveness scope explicitly safety-only finite-trace. |
| 8. Novelty wording | `REFORMALIZATION` / artifact-library extension; no mathematical novelty; bounded negative prior art only; honest caveat and no external publication/metadata changes. Ledger row appended separately. |

## 4. Prior-art table

| # | Work | Identifier / URL | Establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| 1 | van Berkel–Rem 1994, *Handshake Circuits* | `10.1017/cbo9780511585777` (Crossref/OpenAlex verified) | Classical four-phase handshake circuits, Tangram synthesis/compiler correctness theory | Book/program-transformation theory, not a Lean 4 kernel-checked event-trace capture-safety/exact-reachability/guard-necessity artifact; full handshake compiler is a non-claim. |
| 2 | Lin–Cai–Surbatovich 2026, *Let It Flow* (Wavelet) | `10.1145/3808263`, arXiv `2608.05451v1` (verified) | Lean 4 compiler passes for latency-insensitive dataflow; forward simulation, determinacy, deadlock-freedom | Different layer (compiler/dataflow language); arXiv HTML has `four-phase`/`4-phase`/`bundled`/`capture`/`req/ack` zero occurrences; no four-phase bundled-data req/ack event-trace API/guard counterexample/witness artifact. |
| 3 | Blunno et al. 2004, de-synchronization 4-phase protocols | `10.1109/async.2004.1299296` (verified) | 4-phase protocol de-synchronization/desynchronization circuits | Hardware synthesis/transformation semantics, not a Boolean atomic-event Lean trace model with exact 12/16 reachability, phase/determinism and guard necessity counterexample. |
| 4 | Joyce 1990 HOL; Cerone–Milne 2000 | `10.1007/978-1-4471-3534-0_19`; `10.1007/3-540-40922-x_16` (verified) | HOL mechanizations of asynchronous/speed-independent circuit behaviors and protocol verification | Classical HOL models/proofs at circuit/process layer; no reusable Lean 4 four-phase bundled-data event-trace API, exact reachability table, guard counterexample, vacuity/mutant/crosscheck artifact. |
| 5 | WORKCRAFT ASYNC 2020 | `10.1109/async49171.2020.00016` (verified) | Workcraft tool/framework for asynchronous circuit verification/analysis | Tool/modeling framework, not Lean 4 kernel-checked event-trace theorem artifact. |
| 6 | Peeters–van Berkel 1995; Hu–Li QRS-C 2019 | `10.1109/wcadm.1995.514642`; `10.1109/qrs-c.2019.00092` (verified) | Handshake circuit design/verification and reliability/quality-of-service formal analysis | Different modeling/analysis targets; no Lean 4 4-phase bundled-data trace capture-safety/guard-adequacy artifact. |
| 7 | Bozga et al. 2002 timed automata; Sakib et al. 2019 PCHB; Gimenez et al. 2018 bundled-data STA | `10.1016/s1571-0661(04)80468-7`; `10.1109/tvlsi.2019.2937087`; `10.1109/async.2018.00036` (verified) | Timed-automata/PCHB/bundled-data static timing analysis for asynchronous pipelines | Timing/hardware/workload analysis and timed models; our claim explicitly excludes analog delay/metastability/electrical timing and full async circuits. |
| 8 | Verbeek–Schmaltz ACL2 2013; Nielsen et al. Yak 2023 | `10.4204/eptcs.114.6`; `10.1109/async58294.2023.10239566`, arXiv `2308.04189v1` (verified) | ACL2 formalization and Yak framework for asynchronous pipelines/verification | Different prover/tool and pipeline semantics; no Lean 4 Boolean four-phase req/ack exact-reachability/guard-necessity contract artifact. |
| 9 | LeanDY `2607.03406`; Axilicon `2612.18767v1` (Lean near-misses) | arXiv (Stage 1 checked) | Lean 4 crypto protocol type/trace verification; Yosys netlist→Lean 4 framework with clock/async-reset/metastable capture/CDC vicinity | Different domains/layers (crypto protocol types; two-state/free-input netlist framework); no four-phase bundled-data req/ack event-trace capture-safety/exact-reachability/guard-necessity artifact. |
| 10 | Own frozen protocol library: `Core/Circuit`, `Protocol/CdcFifo`, `Protocol/CdcLatency`, `Spec/PrimFifoAsyncModel`, `Spec/CdcFifoAsync`, `Protocol/ValidReady`, `Protocol/SkidBuffer` | Frozen SHAs in `contract.json#definitions_frozen` | Clocked/sampled synchronous circuit invariants, CDC FIFO/latency, Gray/resolve semantics, clocked valid/ready backpressure | All clocked/sampled/sync and different layers; none models clock-free atomic-event four-phase bundled-data req/ack traces with exact state reachability and guard necessity. Untouched substrate/boundary, not a re-skin. |
| 11 | Own Stage 0 probe `research/tasks/next-motif-rfc/sketches/Stage0Probe.lean` (HS section) | local file | Probe definitions (`HsState`, `HsEvent`, `HsStep`, `HsTrace`, `hsInit`, `HsInv`), `hs_trace_ack_captured`, `hs_step_payload_stable`, `hs_complete_transaction_witness`, `hs_rejects_data_change_during_req` | Stage 1 diagnosed `hs_trace_ack_captured` as 5-case one-step + List induction, `hs_step_payload_stable` as 5-case rfl/simp, negative witness as constructor contradiction, and complete-transaction endpoint `ack = false` making `HsInv` conclusion vacuous. Stage 2 strengthens with exact reachability, phase/event-order, determinism, active trace stability, explicit weak-relation guard counterexample and non-vacuous `ack = true` endpoint witness (or KILL under F2). |
| 12 | Adjacent own tasks: #124 `I2cArbitration`, #114 `ScopedPowerRetained`, #112 paused, etc. | Internal issues/SHAs | Open-drain multi-master arbiter, X/retention latency protocols, separate worktrees | Separate models/tasks; no async handshake event-trace model; untouched and no declaration/namespace reuse. |

## 5. Scope / out-of-scope

**In scope (additive only):** one new Lean module
`SilicaMine/Protocol/AsyncHandshake.lean` (module/namespace
`SilicaMine.Protocol.AsyncHandshake`, no imports beyond the Lean prelude) with
definitions `HsState`, `HsEvent`, `HsStep`, `HsTrace`, `hsInit`, `HsInv`,
`HsPhase`, `HsPhaseStep`, `HsActiveTrace`, `HsWeakStep`, `HsWeakTrace`;
headline `hs_event_trace_safety_and_guard_adequacy` and companion theorems
`hs_step_inv`, `hs_trace_inv`, `hs_trace_ack_captured`,
`hs_step_payload_stable`, `hs_active_trace_sound`, `hs_trace_append`,
`hs_step_phase`, `hs_step_deterministic`, `hs_stable_trace_data`,
`hs_inv_iff_reachable`, `hs_weakened_setData_guard_breaks_capture_safety`,
`hs_ack_endpoint_witness`, `hs_complete_transaction_witness`,
`hs_rejects_data_change_during_req`, `hs_bad_state_unreachable`,
`hs_init_inv`, `hs_empty_trace_witness`; Stage 3 audit (vacuity with 12-state
constructive enumeration and `ack = true` endpoint, >=9 implementer mutants +
>=1 independent mutant, stdlib crosscheck with sabotage detection, axiom
whitelist, `verify.sh`).

**Out of scope / non-claims:** no mathematical novelty (REFORMALIZATION /
artifact-library extension); analog delay lines, wire capacitance, metastability,
synchronizers, bundled-data timing margins, electrical timing, C-elements or
physical async circuit realization; full asynchronous circuit/RTL/netlist/
Yosys/synthesis/hardware-description refinement; SVA/SystemVerilog property
language; Tangram/handshake-circuit compiler correctness; multi-bit or arbitrary
payload (Bool fixed); reset origin/initialization; fairness, liveness,
deadlock-freedom, progress, termination or completion under arbitrary
environment scheduling (safety-only / finite-trace scope explicit); no frozen
definition edit or Gate 1 RFC; no unrelated dirty main-tree file or
#112/#114/#123/#124/#126 file/worktree touched; no external publication or
artifact-v1.6/Zenodo/alphaXiv metadata change without explicit user approval.

## 6. Falsifier / kill criteria (frozen at Stage 2 G0)

1. **F1 (direct duplicate).** If a live re-check finds an existing Lean 4
   mechanized four-phase bundled-data req/ack event-trace capture-safety/guard
   adequacy theorem artifact, abort as DUPLICATE and retract novelty claim.
   (Bounded Stage 1 search found none; LeanDY/Axilicon near-misses are different
   layers.)
2. **F2 (wrapper-only / probe re-package / tautology collapse).** If the
   contract or Stage 3 result reduces the headline to the Stage 0 probe's
   5-case one-step invariant, 5-case payload stability leaf, constructor guard
   contradiction, or vacuous `ack = false` witness alone without genuine exact
   reachability (12/16 states), phase/event-order/determinism, trace-level
   active payload stability, explicit weakened-relation guard counterexample,
   and non-empty `ack = true` endpoint witness, **STOP and KILL** rather than
   freeze a weak wrapper. Stage 2 feasibility already closed all 18 statements
   in scratch Lean (exit 0, axioms `[propext]`), including the strengthened
   headline.
3. **F3 (frozen edit / scope violation / namespace collision).** If Stage 3
   requires editing any frozen protocol module/definition/theorem/generated
   file, changing an append-only anchor beyond the single import/axiom block,
   importing or modifying another task's module, or claiming analog timing/
   metastability/full async circuit/RTL/synthesis/liveness/fairness/SVA/Tangram
   correctness, stop and escalate; new additive pure-prelude module only.
4. **F4 (vacuity / audit failure).** If concrete witnesses are missing or
   vacuous (including no `ack = true` endpoint witness, no explicit 12-state
   reachability, or missing weakened-guard counterexample), fewer than 3
   implementer mutants (planned 9) or any mutant kill fails, Stage 4
   independent mutant absent/un-killed, stdlib crosscheck or sabotage detection
   fails, or axioms exceed `[propext, Classical.choice, Quot.sound]`, kill/fix.
5. **F5 (overclaim).** If any prose/paper/intro claims mathematical novelty,
   full async circuit/RTL/synthesis, analog delay/metastability/electrical
   timing, multi-bit payload, liveness/fairness/deadlock-freedom, SVA, Tangram
   correctness, or unapproved publication/metadata change, revise/kill.
6. **F6 (rewrite of frozen model to prove / signature weakening).** Never
   weaken a frozen signature (e.g., add assumptions to headline clauses,
   replace exact reachability by subset, omit weakened guard counterexample,
   alter the `ack = true` witness endpoint to vacuous `ack = false`, or change
   `HsStep` guards). If a frozen statement cannot close, report
   `STUCK`/KILL rather than silently altering the contract.
7. **F7 (liveness scope creep).** If Stage 3 or review re-evaluates liveness/
   fairness as required, stop and require a separate RFC/Gate 1 with
   infinite-trace/fairness semantics; this task remains safety-only finite-trace.
8. **Escalation/fallback**: 3 consecutive compile retries without progress on
   one lemma -> `STUCK: <file> <lemma> <error>` to Geologist/Foreman; keep the
   closed prefix, never weaken a frozen signature.

## 7. Decision

**G0 PASS — NOT DUPLICATE; classification REFORMALIZATION / artifact-library
extension of the existing SilicaMine protocol library.** No direct external
duplicate in the queried surfaces (bounded negative evidence); the Stage 1
probe triviality/vacuity diagnosis is addressed by a strengthened safety-only
finite-trace headline with arbitrary-trace capture safety, exact 12/16-state
reachability characterization, phase/event-order and determinism, active-trace
payload stability, trace append closure, explicit weakened-relation `setData`
guard counterexample, and a non-empty `ack = true` endpoint witness, all closed
in scratch Lean feasibility (exit 0, axioms only `[propext]`) and reproduced as
G2 skeleton signatures (exit 0, 18 expected `sorry` warnings only). Stage 2
artifacts `contract.json`, `blueprint.md` and `sketches/Skeleton.lean` are
committed on `main`; contract lint PASS and G2 skeleton typecheck PASS before
the label moves to `stage:3-mining`. Fairness/liveness/deadlock-freedom are
explicitly out of scope under the safety-only finite-trace scope decision.

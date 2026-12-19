# G0 novelty — issue #112 `scoped-reset-sync` (Scoped Recovery A1: additive `ScopedLatencyRefines`, reset-synchronizer clean-release positive recovery, clause-wise protocol necessity)

- **Task id**: `scoped-reset-sync` (candidate A1 of #109 `scoped-recovery-yosys-x`)
- **Issue**: [#112](https://github.com/kyama17/SilicaMine/issues/112)
- **Date**: 2026-12-19 (Stage 2)
- **Stage 0 / Stage 1 record**: `research/tasks/scoped-recovery-yosys-x/STAGE0.md` §3 A1;
  `research/tasks/scoped-recovery-yosys-x/sketches/Stage0Probe.lean` (typechecked, exit 0);
  issue #112 body, human Gate 1 approval comment `2026-12-19T01:03:41Z`, and Stage 1 survey comment
  `2026-12-19T01:19:09Z` (ledger commit `adfb15b`), read in full.
- **Public claim (one sentence)**: on the already-frozen #100 reset-synchronizer boundary, add in a
  new module only the protocol-scoped latency relation `ScopedLatencyRefines P obs ε l C F` with
  exact conservativity/monotonicity laws against frozen `LatencyRefines`, kernel-check positive
  zero-error recovery under the three-clause clean-release protocol
  `ResetSyncCleanProtocol` (`arstN = .one`, `nearEdge = false`, known `din`) for all positive
  `W, S`, lane `j`, and shift `l`, and kernel-check clause-wise necessity witnesses — above all a
  **nearEdge-only** stream (all cycles `arstN = .one`, known `din`, only pending resolution tick
  `nearEdge = true`) plus `arstN`-only and known-`din`-only streams — showing that omitting any
  single protocol clause admits a witness blocking every sub-unity scoped claim. Frozen
  `LatencyRefines`, the 9 boundary modules and generated files are untouched. **Not** a full
  Verilog X semantics and **not** a mathematical novelty claim.

The authoritative machine-readable value is also recorded in `contract.json`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE** in the queried surfaces. Stage 1 live API / GitHub code-search results and Stage 2 local / live spot-check found four-state Verilog semantics, Bool two-state reset-synchronizer verification (CDCForge), LID / timing-physics reset recovery/removal work, Lean 4 hardware frameworks and own X-boundary artifacts, but no lean mechanization of a protocol-scoped latency-refinement relation with exact conservativity against a frozen universal relation, positive clean-release recovery, and independent clause-wise (`nearEdge`-only / `arstN`-only / known-`din`-only) necessity witnesses. Bounded negative evidence only. |
| **Classification** | **REFORMALIZATION / artifact-library extension** of #100 (`XResetSync`), #73 (`XStickyLatency`), #27 (`LatencyRefinement`), #7 (`cdc-latency`) and #14/#53 (`XState`). **No mathematical novelty, no timing-physics novelty, no full Verilog X semantics novelty claimed.** |
| **確実な新規性 (certainty of novelty)** | The contribution is an **additive interface + clause-wise protocol characterization artifact**, not a new theorem template. Certainty comes from: (a) exact interface conservativity `ScopedLatencyRefines UnrestrictedProtocol ↔ LatencyRefines` plus protocol/error monotonicity, so the new relation is a conservative extension and provably does not weaken frozen `LatencyRefines`; (b) the nearEdge-only witness shifts the frozen window stream by one input cycle (drops the confounded reset-assert cycle), satisfying `arstN = .one` and known `din` everywhere while violating only `nearEdge = false`; (c) `arstN`-only (unknown `.x` at cycle 0) and known-`din`-only (`.x` sampled at cycle `S + 1`) witnesses show all three protocol clauses are independently necessary; (d) all hypotheses are satisfiable with concrete clean/negative witnesses, and frozen files are not edited. If the clause-wise isolation disappears or the contract collapses to the probe's thin wrapper, the claim is killed (§6). |
| **Value statement** | Value is the *certainty* that the protocol-scoped recovery interface and its clause necessity boundaries close additively over the frozen reset-synchronizer model with concrete, non-vacuous, kernel-checkable witnesses — not the size of the result (Morihata-lab memo). |
| **Exact remaining gap** | "Frozen reset-synchronizer boundary #100 + frozen `LatencyRefines`/`xTopObs`: additive `ScopedLatencyRefines` relation with conservativity and monotonicity laws; positive zero-error recovery for all `W, S, j, l` under `ResetSyncCleanProtocol`; independent clause-wise necessity streams isolating `nearEdge = false` (mandatory nearEdge-only pending-resolution tick with all `arstN = .one` and known `din`), `arstN = .one` (unknown `.x` at cycle 0), and known `din` (`.x` at cycle `S + 1`); and concrete `W = 2, S = 2, j = 0` clean/negative witnesses." |
| **Proceed to stage 3?** | **Yes**, subject to the kill criteria in §6 and contract lint + G2 skeleton typecheck (`contract.json`, `blueprint.md`, `sketches/Skeleton.lean`; skeleton exit 0 with `sorry` warnings only). |
| **Gate 1 RFC** | **Granted 2026-12-19** by human approval for additive `ScopedLatencyRefines`; existing frozen definitions, 9 boundary modules and generated files must not be edited. The contract freezes full SHA-256 anchors in `definitions_frozen`. |
| **Publication** | **Prohibited** without explicit user approval: no new arXiv version, no Zenodo deposit, no external posting, no change to artifact-v1.6/Zenodo/alphaXiv metadata. |

## 2. Query log (dates, surfaces, results)

### Stage 1 live survey (2026-12-19, recorded in issue #112 Stage 1 comment; not re-fabricated)

- **Local registry** `python3 scripts/mine_map.py check "<topic>" --external`:
  `protocol-scoped latency refinement reset synchronizer clean release recovery` → SIMILAR_EXISTS
  (exit 12, own X substrate only); `ScopedLatencyRefines` / `ResetSyncCleanProtocol` / witness names
  → CLEAR_TO_MINE (exit 0); first lemma / sharpness → SIMILAR_EXISTS (exit 12, own
  `spec_x_reset_sync` only); no `ALREADY_MINED` / `IN_PROGRESS`.
- **arXiv API HTTP 200**: 16 topical queries, including `all:"reset synchronizer" AND
  all:"four-state"`=0, `all:"reset synchronizer" AND all:"verification"`=0,
  `all:"reset synchronizer" AND all:"X-propagation"`=0, `all:"latency refinement" AND all:"protocol"`=0,
  `all:"protocol-scoped" AND all:"refinement"`=0, `all:"four-state" AND all:"Verilog" AND all:"theorem"`=0,
  `all:"four-state" AND all:"Lean" AND all:"hardware"`=0, `all:"clean release" AND all:"reset" AND all:"verification"`=0,
  `all:"recovery removal" AND all:"reset" AND all:"formal"`=0, `all:"four-valued" AND all:"Verilog"`=0,
  `all:"X-optimism" AND all:"formal"`=0; non-zero hits were unrelated AI/neuroscience plus
  `all:"reset synchronizer"` 2 unrelated entries. IDs checked: Axilicon `2612.18767v1`,
  Rtl2lean `2607.16855v1`, CircuitProver `2607.27259v1`, LeanHardware `2612.05355v3`,
  systemc-lp `2611.36723v2`, gate-level X propagation `2012.02791v1`, Lööw `2502.19348v2`.
- **OpenAlex HTTP 200**: `title_and_abstract.search:"reset synchronizer"`=16 (implementation/ASIC
  material, no direct hit), `"latency insensitive protocols"`=40 (Carloni LID etc.),
  `"protocol-scoped"`=202 (noise), `"latency refinement"`=111 (ML noise),
  `"four-state" AND "Verilog"`=0, `"reset recovery" AND "formal"`=0, `"reset removal"`=11 (noise),
  `"X-propagation"`=157 (DFT/SAT etc., no Lean latency).
- **Crossref / OpenAlex DOI**: Carloni CAV 1999 `10.1007/3-540-48683-6_13` HTTP 200,
  DATE 2011 `10.1109/DATE.2011.5763286` HTTP 200, EWDTS 2020 `10.1109/ewdts50664.2020.9224763`
  HTTP 200, ACSD 2017 `10.1109/acsd.2017.22` HTTP 200, Chen OOPSLA 2023 `10.1145/3622805`
  HTTP 200, Lööw PACMPL 2025 `10.1145/3720484` HTTP 200; PRIME 2014 `10.1109/PRIME.2014.6872652`
  and Choi 2025 `10.1145/3763084` confirmed via OpenAlex DOI HTTP 200 after Crossref 429.
- **GitHub code search** (`gh api search/code`): `"ScopedLatencyRefines" language:Lean`=0,
  `"ResetSyncCleanProtocol" language:Lean`=0, `"ScopedLatencyRefines"`=0,
  `"protocol-scoped" "refinement" language:Lean`=0, `"reset synchronizer" language:Lean`=0,
  `"FourState" "reset synchronizer" language:Lean`=0,
  `"reset synchronizer" "LatencyRefines" language:Lean`=0, `"nearEdge" "reset" language:Lean`=1
  (unrelated), `"clean release" "reset" language:Lean`=3 (unrelated quantum noise);
  `"LatencyRefines" language:Lean` was HTTP 403 rate-limited and remains UNVERIFIED.
- **CDCForge** `lean/CDCForge/ResetSync.lean` raw HTTP 200: async-assert/sync-deassert N-stage
  formalized in **Bool two-state only** (`reset_sync_inv_preserved`, `async_assert_immediate`,
  `clean_release_bounded`, etc.); `FourState` count 0; no persistent four-state X / `LatencyRefines`
  and no protocol-scoped latency recovery. Closest reset-synchronizer relative, not a duplicate.

### Stage 2 live spot-check and local verification (2026-12-19, this agent)

- **Local registry** `python3 scripts/mine_map.py check "<query>" --external`:
  - `ScopedLatencyRefines` → **CLEAR_TO_MINE (exit 0)**
  - `ResetSyncProtocolWithoutNearEdge` → **CLEAR_TO_MINE (exit 0)**
  - `resetSyncNearEdgeOnlyStream` → **CLEAR_TO_MINE (exit 0)**
  - `scopedLatencyRefines_unrestricted_iff` → **CLEAR_TO_MINE (exit 0)**
  - `protocol-scoped latency refinement reset synchronizer clean release recovery` →
    **SIMILAR_EXISTS (exit 12)** — matches own skid-buffer / reset-sync substrate rows only;
    no `ALREADY_MINED` / `IN_PROGRESS`.
  - `scoped reset sync clean release nearEdge only arstN din necessity witness` →
    **SIMILAR_EXISTS (exit 12)** — only own `proto_sync_fifo`, Yosys FIFO links and
    `spec_x_reset_sync`/`spec_x_reset_sticky` substrate. Exit-code convention verified in
    `scripts/mine_map.py`: 0 = CLEAR_TO_MINE, 10 = ALREADY_MINED, 11 = IN_PROGRESS,
    12 = SIMILAR_EXISTS.
- **arXiv API live (Stage 2)**: `all:"protocol-scoped" AND all:"latency"` = **0**;
  `all:"reset synchronizer" AND all:"four-state"` = **0**; `all:"ScopedLatencyRefines"` = **0**.
- **OpenAlex live (Stage 2)**: `title_and_abstract.search:"reset synchronizer"` = 16 (generic);
  `title_and_abstract.search:"protocol-scoped" AND title_and_abstract.search:"refinement"` = **0**;
  `title_and_abstract.search:"four-state" AND title_and_abstract.search:"Verilog"` = **0**;
  broad unfiltered searches `protocol-scoped latency refinement reset synchronizer` (3003) and
  `four-state reset synchronizer formal verification` (18769) are broad noise, not direct matches.
- **GitHub authenticated code search live (Stage 2)**: `ScopedLatencyRefines language:Lean` = **0**;
  `ResetSyncCleanProtocol language:Lean` = **0**; `resetSyncNearEdgeOnlyStream language:Lean` = **0**;
  `protocol-scoped refinement language:Lean` = **0**.
- **Frozen SHA-256 re-measured locally**: `XResetSync.lean`
  `da7a574a379b99bf05cf63eb99065db6bf4cffd454ef70f97e5b21b0a7356b39`,
  `Core/LatencyRefinement.lean` `32e8de4cac54f204f689f0b2107a1109d21fc081e72745b7d7fda1e9cfed18d0`,
  `XStickyLatency.lean` `bc098be6a3243cfe08416c7bb70fa926e9e25d96e0a0b3b345b9865d14b7cf2d`,
  `StatefulXDetector.lean` `b596f06cc62618b965404802a4a0697a6775d81081dc05ad4ef933d59fa7e3e1`,
  `StatefulXDetectorWidth.lean` `ceb81a30bab85d3ef6af9f52c498df814da090cfbced21c53258cc16d451455c`,
  `XFreeRefinement.lean` `a1667ac4e87ce921312975710b28eb5b270c2a412f1ee8be2a24e6f586f3390a`;
  full list for all boundary modules and anchors is in `contract.json#definitions_frozen`.
- **Local verification of Stage 2 artifacts**: `sketches/Skeleton.lean` typechecks with
  `lake env lean` exit 0 under `set_option autoImplicit false` (only `sorry` warnings); a scratch
  Lean file outside the repo (not committed) typechecked exit 0 the interface conservativity law,
  clean witness, and all three clause-witness taint/failure proofs (nearEdge-only via shifted
  window run identity, arstN-only via cycle-0 unknown `.x` merge, din-only via release-pipeline
  last stage `.one` + live sampling of `.x` at cycle `S + 1`), confirming feasibility without
  frozen edits.
- **Bounded negative evidence caveat**: zero-hit searches are bounded to the queried API
  surfaces and are not a proof of absence. Yosys / Verilog semantics and 4-state value tables
  are background, not novelty evidence; the trusted base is the frozen Lean model.

## 3. Stage 1 safeguards mapped to Stage 2 frozen contract

| Safeguard | How frozen |
| --- | --- |
| 1. Frozen untouched | `definitions_frozen` records full SHA-256s for `LatencyRefinement`, `Circuit`, `CostRefinement`, `XResetSync`, `XStickyLatency`, `StatefulXDetector`, `StatefulXDetectorWidth`, `XFreeRefinement`, `XOptimismCheck`, `RtlCost`, `RtlSkid`, `SyncFifo`, the 9 boundary modules (#73/#85/#87/#89/#90/#95/#96/#99/#100), and fixed anchors. New module `SilicaMine/Spec/ScopedLatencyRefines.lean` is additive only; generated files and Gen directory off-limits. |
| 2a. Interface laws (not wrapper-only) | Frozen supporting theorems `scopedLatencyRefines_unrestricted_iff` (`P := UnrestrictedProtocol` where `UnrestrictedProtocol inp := inp = inp`, exact iff frozen `LatencyRefines`), `latencyRefines_to_scopedLatencyRefines`, `scopedLatencyRefines_mono_protocol`, `scopedLatencyRefines_mono_error`. |
| 2b. Clause-wise necessity witnesses | Mandatory **nearEdge-only** stream `resetSyncNearEdgeOnlyStream` + `resetSyncNearEdgeOnlyStream_clauses` + stream sharpness + protocol-level `resetSync_drops_nearEdge_counterexample`; plus **arstN-only** `resetSyncArstOnlyStream` (`.x` at cycle 0) and **known-din-only** `resetSyncDinOnlyStream` (`.x` at cycle `S + 1`), each with clauses theorem, stream sharpness and protocol-level counterexample. Feasibility confirmed in scratch Lean (exit 0). |
| 3. `xTopObs` limitation | Explicit in `nl_spec`, headline `statement_note`, and `non_claims`: `.top` vs known only, not known 0/1 data-value equality; positive theorem has both sides observing 0 so `l` is arbitrary but observationally degenerate; no real `S+1` latency/cost equality; data-value observer extension (`xDefObs` etc.) out of scope requiring separate Gate 1. |
| 4. Vacuity / negative witnesses | Production supporting theorems `resetSyncCleanProtocol_witness`, `resetSyncCleanProtocol_rejects_window`, `resetSync_scoped_nonvacuous` (`W=2,S=2,j=0` both top observations 0 at cycle 5, nearEdge-only admitted by `WithoutNearEdge` and violating nearEdge clause); G4 `audit/vacuity.lean` required to instantiate clean, window, all three clause-omission and `ε=1/2` rejection witnesses. All hypotheses satisfiable. |
| 5. Audit plan | Implementer mutants plan 7 covering clause removal (nearEdge/arstN/din), sharpness hypothesis weakening, observer data-value substitution, nearEdge event cleared, positive theorem clause dropping; Stage 4 independent mutant plan ≥1 `indep_*.lean`; stdlib exact-arithmetic crosscheck `scripts/crosscheck/scoped-reset-sync.py` with small `W,S` four-state transitions, clean/window/nearEdge-only/arstN-only/din-only matching, protocol/interface checks, sabotage detection; axiom whitelist `[propext, Classical.choice, Quot.sound]`; `verify.sh` exit 0. |
| 6. Non-claims | No external publication or artifact-v1.6/Zenodo/alphaXiv metadata change; no new pin/Yosys re-run; no full Verilog X semantics (Z/tri-state/multiple drivers/delay/scheduling); no analog reset recovery/removal slack/MTBF physics; no new known-bit value observer; no frozen edit. |

## 4. Prior-art table

| # | Work | Identifier / URL | Establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| 1 | Own #100 `x-reset-sync`: `XResetSync` | issue #100; `SilicaMine/Spec/XResetSync.lean`; frozen SHA `da7a574a…` | reset-synchronizer boundary FSM; window-taint negative `LatencyRefines` obstruction for all `ε<1`; clean-release knownness; sticky persistence; window witness stream | Negative obstruction only for `∀ inp`; no `ScopedLatencyRefines` relation, no protocol-scoped positive theorem, no interface conservativity laws, no nearEdge-only witness (its window stream also violates `arstN=.one` at cycle 0). **Substrate imported only, not the claim.** |
| 2 | Own #73 `XStickyLatency` | issue #73; `SilicaMine/Spec/XStickyLatency.lean`; SHA `bc098be6…` | `xTopObs` (`.top`→1 else 0), `xFreeStreamSpec`, sticky X latency blind spot | Static X-free ideal/observer only; no protocol-scoped relation or clause necessity; `xTopObs` is not a data-value equality observer. |
| 3 | Own #27 `LatencyRefinement` | issue #27; `Core/LatencyRefinement.lean`; SHA `32e8de4c…` | frozen `LatencyRefines`, weakening/register/seq composition, pipeline latency | Universal `∀ inp`; no input protocol predicate, no conservativity theorem with a scoped relation. |
| 4 | Own #7 `cdc-latency` / #14 `XFreeRefinement` | #7 `cdc-fifo`+, #14 scoped `XFree` | bounded-gap latency under protocol assumptions; scoped predicate precedent on 4-state skid abstraction | Different protocol (FIFO bounded gap) and value-layer abstraction; no reset-synchronizer clean-release protocol clause characterization or nearEdge-only witness. |
| 5 | Own 9 boundary modules (#85/#87/#89/#90/#95/#96/#99/#100) | `SilicaMine/Spec/` boundary modules; SHAs in contract | negative `LatencyRefines` obstructions per physical boundary | All negatives for universal `∀ inp`; none adds an additive scoped positive relation + clause-wise necessity artifact. |
| 6 | CDCForge `lean/CDCForge/ResetSync.lean` | raw HTTP 200 Stage 1; closest external reset-synchronizer formalization | async-assert / sync-deassert N-stage Bool reset synchronizer invariants and bounded clean release | **Bool two-state only**, `FourState` count 0; no persistent X, no `LatencyRefines`/observer, no protocol-scoped latency recovery/necessity. |
| 7 | Carloni et al. CAV 1999 LID; DATE 2011 `10.1109/DATE.2011.5763286`; PRIME 2014 `10.1109/PRIME.2014.6872652`; EWDTS 2020 `10.1109/ewdts50664.2020.9224763` | live Crossref/OpenAlex Stage 1 | latency-insensitive design theory; reset recovery/removal slack / analog timing physics; reset synchronizer implementation/verification | No four-state persistent X, no Lean 4 kernel theorem, no protocol-scoped latency refinement with clause necessity witnesses. |
| 8 | Chen et al. OOPSLA 2023 `10.1145/3622805`; Lööw PACMPL 2025 `10.1145/3720484`; Choi–Kim–Kang `10.1145/3763084` | live Crossref Stage 1 | four-state Verilog operational/simulation semantics; two-state foundational Verilog | General semantics foundations; no reset-synchronizer scoped latency recovery theorem or clause-wise witness artifact. |
| 9 | Axilicon `2612.18767v1`; Rtl2lean `2607.16855v1`; CircuitProver `2607.27259v1`; LeanHardware `2612.05355v3`; systemc-lp `2611.36723v2`; InFormal `2612.05161v2` | live arXiv Stage 1 | Lean 4 hardware verification frameworks, generated-model proofs, fixed-instance FIFO/AXI properties, 4-state power/contracts | Undefined values are two-state free inputs or non-Lean FPV contracts; no protocol-scoped `LatencyRefines` recovery over a reset-synchronizer boundary, no nearEdge-only clause isolation. |
| 10 | ACSD 2017 `10.1109/acsd.2017.22`; X-optimism methodology (Sutherland DVCon 2013, Greene–Salz–Booth SNUG 2012) | live DOI / Stage 1 | memory-controller/interface formal properties; X-optimism taxonomy/removal | Different domain / methodology only; not a kernel-checked scoped latency recovery + clause necessity theorem. |

## 5. Scope / out-of-scope

**In scope (additive only):** one new Lean module
`SilicaMine/Spec/ScopedLatencyRefines.lean`; new additive definitions
`ScopedLatencyRefines`, `UnrestrictedProtocol`, three clause predicates,
`ResetSyncCleanProtocol`, three clause-omission protocols, clean + three
witness streams; interface conservativity/monotonicity laws; positive
clean-release recovery theorem for all `W, S, j, l`; stream-level and
protocol-level clause-wise necessity theorems for nearEdge-only (mandatory),
arstN-only and known-din-only; probe companions retained as leaves; concrete
vacuity/non-vacuity/negative witnesses; Stage 3 audit (vacuity, ≥3 implementer
mutants + ≥1 reviewer independent mutant, stdlib exact crosscheck with
sabotage detection, axiom whitelist).

**Out of scope / non-claims:** no mathematical novelty claimed
(REFORMALIZATION / artifact-library extension); no known-bit 0/1 data-value
observer (`xTopObs` only tests `.top`), no known-bit value equality, no real
pipeline latency `S+1`/cycle-cost equality (both sides observe 0, so `l` is
observationally degenerate), no new observer such as `xDefObs` (separate Gate 1
required); no full Verilog X semantics (no Z strength, tri-state resolution,
multiple drivers, gate/transport delay, event scheduling, IEEE-1800
conformance); no RTL parser/emitter or new pin/Yosys re-run; no analog reset
recovery/removal slack/MTBF physics or timing/synthesis/resource claim; no
edit or weakening of any frozen definition, theorem, boundary module,
generated file or checked-in data; no external publication or
artifact-v1.6/Zenodo/alphaXiv metadata change without explicit user approval.

## 6. Falsifier / kill criteria (frozen at Stage 2 G0)

1. **F1 (wrapper-only / probe re-package).** If the contract or Stage 3 result
   reduces to the Stage 0 probe's two theorems (positive clean-release wrap +
   generic window sharpness), without independent `ScopedLatencyRefines`
   conservativity/monotonicity laws and clause-wise necessity witnesses
   (especially nearEdge-only), kill and demote to an engineering note.
2. **F2 (frozen edit / observer overreach).** If Stage 3 requires editing any
   frozen file/module/theorem/generated file, weakening frozen definitions,
   changing `xTopObs`, or claiming known 0/1 data-value equality / a new
   observer / real `S+1` latency or cost equality, stop and escalate as a
   scope violation.
3. **F3 (clause witnesses infeasible).** If the nearEdge-only (mandatory) or
   arstN-only / known-din-only necessity statements cannot be proved within
   the frozen model, stop and report for KILL/narrow; do not invent a wrapper
   contract. (Scratch Lean feasibility check already passed exit 0.)
4. **F4 (vacuity / audit failure).** If concrete clean/negative vacuity
   witnesses are missing or vacuous, implementer mutants (<3 or any kill
   failure), Stage 4 independent mutant (0 killed), stdlib crosscheck /
   sabotage detection fails, or axioms exceed `[propext, Classical.choice,
   Quot.sound]`, kill/fix.
5. **F5 (prior-art duplicate).** If a live re-check finds an existing Lean 4
   mechanized protocol-scoped latency recovery theorem with clean-release +
   clause-necessity content, abort as DUPLICATE and retract the novelty claim.
6. **F6 (overclaim).** If any prose/paper/intro claims data-value equality,
   real pipeline latency equality, analog reset physics, full Verilog X
   semantics, or unapproved publication/metadata change, revise/kill.
7. **Escalation/fallback**: 3 consecutive compile retries without progress on
   one lemma → `STUCK: <file> <lemma> <error>` to Geologist/Foreman; keep the
   closed prefix, never weaken a frozen signature.

## 7. Decision

**G0 PASS — NOT DUPLICATE; classification REFORMALIZATION / artifact-library
extension of #100 + #73 + #27 + #7 + #14/#53.** No direct external duplicate in
the queried surfaces (bounded negative evidence); exact remaining gap, wrapper
critique safeguards, clause-wise isolation and kill criteria are frozen above.
Stage 2 artifacts `contract.json`, `blueprint.md` and `sketches/Skeleton.lean`
are committed on `main`; contract lint and G2 skeleton typecheck (exit 0,
sorry warnings only) pass before the label moves to `stage:3-mining`.

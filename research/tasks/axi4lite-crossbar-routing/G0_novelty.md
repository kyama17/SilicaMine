# G0 novelty — issue #126 `axi4lite-crossbar-routing` (Parametric AXI4-Lite crossbar: response-owner routing, multi-cycle owner lock/non-preemption and frozen findGrant idle-grant specification)

- **Task id**: `axi4lite-crossbar-routing`
- **Issue**: [#126](https://github.com/kyama17/SilicaMine/issues/126)
- **Date**: 2026-12-19 (Stage 2)
- **Stage 0 / Stage 1 record**: issue #121 Stage 0 RFC and typechecked probe
  `research/tasks/next-motif-rfc/sketches/Stage0Probe.lean` (XB section,
  exit 0, no `sorry`/custom axioms; `xbar_witness` concrete `N = 2` trace);
  issue #126 Stage 1 survey comment (2026-12-19) and
  `docs/novelty_ledger.md` Stage 1 row at ledger commit `121113f`, read in
  full.
- **Public claim (one sentence)**: in a new additive module only
  (`SilicaMine/Protocol/Axi4LiteCrossbar.lean`, module/namespace
  `SilicaMine.Protocol.Axi4LiteCrossbar`, unique `Xbar*`/`xbar_*` prefix,
  importing only frozen `SilicaMine.Protocol.RoundRobinArbiter`), define the
  parametric `N > 0` transaction-level single-slave AXI4-Lite crossbar
  control model (`XbarState`, `xbarStep` with busy-owner lock and idle
  `findGrant`, `xbarOut`, `XbarInv`, `xbarRun`) and kernel-check the
  strengthened headline `xbar_routing_owner_lock_and_grant_spec`: init/step/
  run invariant preservation; arbitrary `k`-cycle busy owner lock/
  non-preemption independent of requests; completed-transaction origin
  (`resp` at `t+1` implies prior `busy` and `slaveResp`, `respOwner = prior
  owner`, range, `busy = false`); combined non-preemption corollary routing
  the response to the locked owner only even if other masters request while
  busy; idle grant specification tied to frozen `findGrant` (`j < N`,
  `inp.req j = true`, `owner = j`, `ownerReq = true`, `ptr = (j+1) % N`,
  `resp = false`, `respOwner = j`); idle no-request stays idle; exactly-one/
  zero response routing; and the explicit concrete `N = 2` non-preemption
  witness (`xbar_witness`).  Scope is the transaction-level single-slave
  safety-routing slice only.  **Not** a mathematical novelty claim, **not** a
  full AXI4/AXI4-Lite channel-level/burst/ID/outstanding/multi-slave/liveness
  claim, **not** RTL/Yosys/SeqCircuit/Tick/X/four-state, and **not** a
  publication or metadata change.
- **Authoritative machine-readable values** are in `contract.json`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE** in the queried surfaces.  Stage 1 bounded live APIs/GitHub code search and Stage 2 local registry/namespace/frozen-boundary checks found no Lean 4 mechanized arbitrary-`N` multi-master AXI4-Lite crossbar response-routing/owner-lock invariant artifact.  Nearest external works are a fixed default-parameter 4→8 `wb2axip` crossbar instance with two Yosys-netlist properties (Axilicon), single-subordinate/manager SVA VIP (eXpect), single-slave AXI4-Lite Lean FSM properties (Sparkle), simulation/UVM/Chisel/RTL benchmark/hardware works (SV vs UVM, ToPoNoC, AXI4 VIP, TVLSI monitoring, relAXI, DRR), and a Coq refinement framework with a non-AXI4-Lite-routing crossbar example (Fjfj).  Bounded negative evidence only. |
| **Classification** | **REFORMALIZATION / artifact-library extension** of the existing frozen SilicaMine protocol library (`RoundRobinArbiter`, `Axi4Lite`, `TileLinkUL`, `Core/Circuit`, `ValidReady`, etc.).  **No mathematical novelty**, no new crossbar or arbitration theory, no full AXI4/AXI4-Lite protocol compliance, no multi-slave, no liveness/starvation-free/fairness, no RTL/Yosys netlist link, no full `SeqCircuit`/`Tick`/X/four-state refinement. |
| **確実な新規性 (certainty of novelty)** | The contribution is an **additive reusable Boolean/Nat parametric crossbar control model + owner-lock/routing/frozen-grant specification API + concrete witness and independent audit artifact**, not a new theorem template.  Certainty comes from: (a) the Stage 1 probe weaknesses are explicitly removed — the probe `xbar_response_routes_to_owner` is a definitional wrapper over `xbarOut` plus `resp → respOwner < N`, `ownerReq` is a latent field unused in the headline, and `xbar_witness` is indirect (does not explicitly assert cycle-2 busy/owner or cycle-1 master-1 request); the Stage 2 headline instead conjoins multi-cycle owner lock/non-preemption, completed-transaction origin, combined non-preempt response-to-locked-owner, frozen `findGrant` idle-grant specification that makes `ownerReq` meaningful, no-request stays idle, exactly-one/zero response routing, init/step/run invariant preservation, and the explicit `N = 2` witness; (b) all definitions and all 12 frozen theorem statements close in a scratch Lean file outside the repo (`/tmp/opencode/Axi4LiteCrossbarFeasibility.lean`, `lake env lean` exit 0, zero `sorry`, no Mathlib import, headline `#print axioms` `[propext, Quot.sound]`), and the G2 skeleton typechecks with `set_option autoImplicit false` (exit 0, 12 expected `sorry` warnings only); (c) `N = 0` edge is documented as essential (`¬ XbarInv 0 xbarInit`, `findGrant 0 = none`, no idle grant), and the `N = 2` witness explicitly asserts cycle-1 master-1 request, cycle-2 busy/owner, and cycle-3 response/one-hot `mresp`; (d) the model is finite-state/Boolean/Nat and exactly reconstructible by a stdlib-only Python crosscheck with sabotage variants; (e) the claim is additive with unique names, no frozen edits, transactional single-slave safety-only scope, honest non-claims, and no external publication.  Bounded search supports the gap only; it is not a proof of absence. |
| **Value statement** | Value is the *certainty* that the parametric crossbar owner-lock/routing/idle-grant slice closes additively over the frozen `RoundRobinArbiter` specification with exact, non-vacuous, kernel-checkable statements, concrete `N = 2` witness, `N = 0` edge documentation, and a precise non-claim boundary — not the size of the result (Morihata-lab memo). |
| **Exact remaining gap** | "Frozen protocol library models a concentrated round-robin arbiter (`findGrant`/`scanFrom`/starvation-free), single-slave AXI4-Lite (`Axi4Lite` five-channel register-file slave) and single-slave TileLink-UL (`TileLinkUL`) separately; it has no multi-master single-slave crossbar model tying round-robin grant selection to a locked owner, non-preemption over arbitrary busy cycles, one-cycle response owner tag and one-hot response routing": additive uniquely named `SilicaMine.Protocol.Axi4LiteCrossbar` Boolean/Nat transaction-level model (`XbarInput`/`XbarOutput`/`XbarState`, `xbarInit`/`xbarStep`/`xbarOut`/`XbarInv`/`xbarRun`, `xbar_witness_input`); headline `xbar_routing_owner_lock_and_grant_spec`; supporting `xbar_init_inv`, `xbar_step_inv`, `xbar_run_inv`, `xbar_busy_lock_until_resp`, `xbar_resp_is_completed_owner`, `xbar_nonpreempt_response_to_locked_owner`, `xbar_idle_grant_spec`, `xbar_idle_no_req_stays_idle`, `xbar_response_exactly_one`, `xbar_response_routes_to_owner` (probe wrapper retained only as supporting corollary), `xbar_witness`; vacuity witness with N=2 explicit assertions/headline instantiations/N=0 edge/preemption-mutant refutation, 13 implementer mutants + >=1 reviewer independent mutant, stdlib exact crosscheck with sabotage detection, axiom whitelist and `verify.sh` gate. |
| **Proceed to stage 3?** | **Yes**, subject to the kill criteria in §6 and contract lint + G2 skeleton typecheck (`contract.json`, `blueprint.md`, `sketches/Skeleton.lean`; skeleton exit 0 with `sorry` warnings only).  Contract lint PASS; skeleton typecheck PASS; scratch closed feasibility PASS. |
| **Gate 1 RFC** | **Not needed**: strictly additive new module `SilicaMine/Protocol/Axi4LiteCrossbar.lean` with unique namespace `SilicaMine.Protocol.Axi4LiteCrossbar` and unique `Xbar*`/`xbar_*` prefix; no existing frozen protocol definition/theorem is changed; imports only frozen `SilicaMine.Protocol.RoundRobinArbiter`.  Frozen SHA-256 anchors re-measured on current `main` and recorded in `contract.json#definitions_frozen` (appendix anchors `SilicaMine.lean` and `scripts/check_axioms.lean` advanced from Stage 1 due to recent merged tasks' append-only lines; no frozen edit by this task). |
| **N = 0 / scope decision** | **Explicit transaction-level single-slave safety-routing slice; 0 < N essential.**  `XbarInv 0 xbarInit` is false (`0 < 0` fails), `findGrant 0 p req = scanFrom 0 req p 0 = none`, and no idle grant occurs from `xbarInit`; the `N = 0` edge is documented and checked in the vacuity plan only, never claimed as a non-vacuous headline instance.  Full AXI4 bursts/IDs/outstanding ordering/interleaving, address/data channels, multi-slave, response data/error, liveness/starvation-free, fairness/backpressure, RTL/Yosys netlist link, full `SeqCircuit`/`Tick`/X/four-state and mathematical novelty are explicit non-claims. |
| **Cross-task hazard** | Issue #112 (paused, scoped recovery) and all other tasks' files/worktrees are separate and untouched; Lead-related #114/#125/#123/#124 are separate.  Unrelated dirty main-tree files (`docs/paper_radar.md`, `research/seeds.jsonl`, `research/logs/seed_digest.md`, `research/logs/auto_refill.jsonl`, untracked `research/paper_drafts/silicon-boundary-x-motif-saturation.md`) are untouched and never swept into commits.  No external publication, artifact-v1.6, Zenodo or alphaXiv metadata changes. |
| **Publication** | **Prohibited** without explicit user approval: no new arXiv version, no Zenodo deposit, no external posting, no change to artifact-v1.6/Zenodo/alphaXiv metadata. |

## 2. Query log (dates, surfaces, results)

### Stage 1 live survey (2026-12-19, recorded in issue #126 Stage 1 comment; not re-fabricated at Stage 2)

- **Local registry / corpus**:
  - `python3 scripts/mine_map.py check "axi4-lite crossbar" --external` →
    **SIMILAR_EXISTS (exit 12)** only for `proto_axi4_lite` (single-slave
    AXI4-Lite) and `spec_rtl_cost`; no `ALREADY_MINED` or `IN_PROGRESS`.
  - `xbar_response_routes_to_owner` → **CLEAR_TO_MINE (exit 0)**;
    `parametric AXI4-Lite crossbar response routing` → **SIMILAR_EXISTS
    (exit 12)** with the same two vocabulary neighbours.
  - `xbar_busy_lock_until_resp` / `xbar_resp_is_completed_owner` /
    `xbar_response_exactly_one` / `XbarState` → **CLEAR_TO_MINE (exit 0)**;
    `xbar_idle_grant_spec` → **SIMILAR_EXISTS (exit 12)** only arbiter-target
    vocabulary neighbours (no duplicate).
  - Production grep over `SilicaMine/` found no `Xbar*`/`xbar*` collision;
    local models are `Protocol/RoundRobinArbiter.lean`
    (`scanFrom`/`findGrant`/`scanFrom_some_spec`/`findGrant_some_of_req`),
    single-slave `Protocol/Axi4Lite.lean` / `Protocol/TileLinkUL.lean`,
    `Core/Circuit.lean` `SeqCircuit`/`Tick`, `Spec/RtlCost.lean`,
    `Spec/XBusArbiter.lean` (different X/backpressure motif),
    `docs/survey_next_themes.md` C04, `docs/survey_itp_hardware.md`.
- **arXiv API HTTP 200** (8 queries, bounded):
  `all:"AXI4-Lite" AND all:crossbar` = 1 (Axilicon `2612.18767v1` only);
  `all:"AXI4-Lite" AND all:Lean` = 1 (Axilicon only);
  `all:"AXI4" AND all:"Lean 4"` = 1 (Axilicon only);
  `all:crossbar AND all:Lean` = 2 (Axilicon + unrelated MLP ReLU
  `1805.07734v2`); `all:"AXI4-Lite" AND all:arbitration` = 0;
  `all:AXI AND all:crossbar AND all:"formal verification"` = 0;
  `all:"AXI4-Lite" AND all:"formal verification"` = 0;
  `all:"parametric" AND all:AXI4` = 0.
- **OpenAlex HTTP 200** (6 searches + DOI lookups, bounded):
  `AXI4-Lite crossbar Lean` count 7 (top Axilicon `W7251732894`; plus
  Cheshire/RISC-V/CGRA etc.); `AXI4-Lite crossbar formal verification` count
  36 (AXI4 VIP 2025 `W7133013798`, monitoring TVLSI 2026
  `10.1109/tvlsi.2026.3732014`, Axilicon, survey, etc.); `AXI4-Lite
  arbitration verification` count 142 (SV vs UVM arbitration 2023
  `W4375853833`, ToPoNoC 2026 `W7214566220`, SRAM controller 2025, VIP 2025,
  hybrid AXI4-Lite/ACE 2026 `W7203836071`); `parametric crossbar Lean
  theorem` count 16 (optics/polynomials/misc, none relevant); `AXI4 crossbar
  response routing` count 134 (relAXI `arXiv:2612.24640`, QoS NoC 2021, DRR
  `arXiv:2611.12979`, FlooNoC, etc.); `AXI4-Lite Lean 4` count 31 (SRAM
  controller/Axilicon/misc).  DOI direct:
  `10.1109/southeastcon51012.2023.10115141` → `W4375853833`,
  `10.1145/3676536.3676844` → `W4409282636`,
  `10.48550/arxiv.2612.24640` → `W7252547293`.
- **Crossref**: free-text 4+2 queries returned **HTTP 429 (UNVERIFIED)**.
  DOI direct HTTP 200: eXpect ICCAD 2024 `10.1145/3676536.3676844`, Fjfj
  PACMPL 2025 `10.1145/3729331`, TileLink Murphi ICCD 2023
  `10.1109/ICCD58817.2023.00015`; Southeastcon DOI verified via OpenAlex
  title/abstract/year/DOI.
- **Axilicon e-print scope re-check (`arXiv abs` HTTP 200, HTML 404, e-print
  `main.tex` read)**: crossbar in evaluation is a default-parameter 4→8
  `wb2axip` netlist instance ("4 masters to eight slaves through address
  decoders, arbiters and skid buffers", each at default parameters).  Table:
  Crossbar 1 clock / R 4,116 cells / G 10,698 cells / Properties 2 / Proved 1.
  Text: "On R we proved two properties of the crossbar from its
  documentation: every VALID is low once reset is sampled, and a falling
  clock edge changes no output. ... gate netlist has 2,244 flip-flops".
  **Only fixed default-parameter 4→8 instance design-local netlist properties
  (reset VALID low / falling-edge output unchanged); no ∀N/∀W protocol
  routing theorem, round-robin grant spec, owner lock invariant,
  response-owner routing or liveness/starvation-free theorem.**  No direct
  duplicate.
- **eXpect SVA VIP** (`axi-security/eXpect` commit `60b61a19cc3a`,
  `assert_axi4lite_sub/man.sv`, `assert_axi4full_sub/man.sv` checked):
  single subordinate/manager SVA VIP (valid/address/prot stability, reset
  values, response codes, burst ordering).  No multi-master crossbar
  arbitration/owner lock/response routing; not a Lean kernel theorem.
- **GitHub code search (authenticated bounded, 2026-12-19)**:
  `"AXI4-Lite" crossbar language:Lean` = 0, `AXI4 crossbar language:Lean`
  = 0, `"RoundRobinArbiter" language:Lean` = 0, `"XbarState" language:Lean`
  = 0, `AXI4-Lite arbitration language:Lean` = 0; `"AXI4-Lite"
  language:Lean` = 2 only `Verilean/sparkle IP/Bus/AXI4Lite/Props.lean`
  (mirror `gosuda/sloplint-corpus`).  Sparkle `IP/Bus/AXI4Lite/` contains
  `Master.lean`/`Props.lean`/`Slave.lean`; `Props.lean` has single-slave
  handshake FSM properties (`mutual_exclusion`/`no_spurious_bvalid/rvalid`/
  `valid_persistence_*`/`write_produces_response`/`deadlock_free_*`/
  `write_priority` etc.), no crossbar/owner lock/response routing.
  `crossbar language:Lean` = 10 capped (geometry/Hilbert/MLP/memristor
  unrelated); `"findGrant" language:Lean` = 3 (unrelated Rust Stacked
  Borrows).  Subsequent 5 queries hit **HTTP 403 rate limit (UNVERIFIED,
  bounded)**.  **No direct Lean 4 arbitrary-N crossbar routing/owner-lock
  theorem found in the bounded surfaces**; bounded negative, not universal
  absence.
- **Other external works checked in Stage 1**: ToPoNoC 2026 thesis (Chisel
  NoC + AXI4-Lite bridges, simulation/monitor/scoreboard/assertion/coverage;
  no Lean theorem); SV vs UVM AXI4-Lite arbitration 2023 (3→6 interconnect
  SV/UVM testcase verification); AXI4 VIP 2025 (simulation VIP); AXI4
  monitoring TVLSI 2026 (runtime hardware IP); relAXI 2026 (TMR-ECC crossbar
  hardware); DRR 2026 (RTL benchmark); FlooNoC (NoC hardware/generator); QoS
  NoC 2021; hybrid AXI4-Lite/ACE 2026; TileLink Murphi ICCD 2023 (Murphi
  protocol model, not Lean, TileLink not crossbar owner-lock/routing API);
  Fjfj PACMPL 2025 (Coq refinement framework, crossbar example but not
  AXI4-Lite routing/owner lock).

### Stage 2 observation record and local verification (2026-12-19, this agent)

- **No new live searches fabricated**: Stage 1 live evidence above is the
  live survey carried into Stage 2; Stage 2 performed local checks only.
- **Local namespace / collision check**: `grep -rn "Xbar\|xbar" SilicaMine/`
  returned no production hits; `SilicaMine/Protocol/Axi4LiteCrossbar.lean`
  does not exist.  `SilicaMine/Protocol/` has `Axi4Lite`, `CdcFifo`,
  `CdcLatency`, `I2cArbitration`, `RoundRobinArbiter`, `SkidBuffer`,
  `SyncFifo`, `TileLinkUL`, `ValidReady` — no crossbar module.
- **Stage 2 local `mine_map.py check`** (read-only):
  `xbar_response_exactly_one`, `xbar_nonpreempt_response_to_locked_owner`,
  `XbarState` → **CLEAR_TO_MINE (exit 0)**;
  `xbar_routing_owner_lock_and_grant_spec`, `xbar_idle_grant_spec` →
  **SIMILAR_EXISTS (exit 12)** only arbiter/X vocabulary neighbours
  (`spec_*` liveness/arbiter/X modules), no `ALREADY_MINED`/`IN_PROGRESS`;
  `axi4-lite crossbar` → **SIMILAR_EXISTS (exit 12)** only
  `proto_axi4_lite` and `spec_rtl_cost`.
- **Frozen boundary check and SHA-256 anchors**: current `main` measured
  read-only:
  `SilicaMine/Protocol/RoundRobinArbiter.lean`
  `eabfcaf2970f528310afe9e70284c434df9ce8bdd6636e3fa4813ba4eafbf372`,
  `SilicaMine/Protocol/Axi4Lite.lean`
  `f748d62683524031ab36dee268ac02dab4539aefebfaf118b860016b5a08ed8c`,
  `SilicaMine/Protocol/TileLinkUL.lean`
  `9e44671161d55daa70d93caf0ea5e95a071be0ab05b9304c6bcb516f66b68318`,
  `SilicaMine/Core/Circuit.lean`
  `05160f8a2aa5e8a22b4189ea205ee8167ad7fb90f123f8cc0b270a389596230b`,
  `SilicaMine/Protocol/ValidReady.lean`
  `e5416a80502432091755385bff7ec2ac25fd635078831cec4544e8cc3da34e5e`,
  `SilicaMine.lean`
  `96cedd9785058c6bdb5b7b521a42416455486e74b9ed2c2c4278d6ff1bca3451`,
  `scripts/check_axioms.lean`
  `e85a855231da29891544d818b8f01d0057c7a6eefeafe0c0ae37dcd1ef7d41b2`.
  The latter two advanced from Stage 1 prefixes (`77fb524b…` /
  `8747de01…` on `3a4a9cf`) because of recent merged tasks' append-only
  imports/axiom prints; no frozen file was edited by this task, and the
  current full hashes are recorded in `contract.json#definitions_frozen`.
- **Stage 2 scratch feasibility (outside repo, not committed)**:
  `/tmp/opencode/Axi4LiteCrossbarFeasibility.lean` defines the full model and
  closes all 12 frozen theorem statements (including the strengthened
  conjunction headline, multi-cycle owner lock induction, completed-owner
  response case split, frozen `findGrant` idle-grant specification and
  concrete `N = 2` witness) with `lake env lean` **exit 0**, zero `sorry`, no
  Mathlib import; `#print axioms xbar_routing_owner_lock_and_grant_spec`
  reports only `[propext, Quot.sound]` (inside the whitelist).
- **G2 skeleton check**:
  `lake env lean research/tasks/axi4lite-crossbar-routing/sketches/Skeleton.lean`
  → **exit 0**, exactly 12 expected `sorry` warnings (one per frozen theorem
  statement), under `set_option autoImplicit false`; imports only frozen
  `SilicaMine.Protocol.RoundRobinArbiter`.
- **Contract lint**: `scripts/audit_runner.py` `lint_contract` on
  `research/tasks/axi4lite-crossbar-routing/contract.json` → `errors: []`,
  **PASS**; headline and supporting statements contain no
  `True`/`False`/`sorry`/`admit`/`by trivial` forbidden patterns and
  `formal.theorem` is present in `formal.statement`.
- **Bounded negative caveat**: no live duplicate was found in the queried
  Stage 1 surfaces; this remains bounded negative evidence, not a proof of
  universal absence.  Stage 1 GitHub later queries and Crossref free-text
  queries were rate-limited (403/429 UNVERIFIED).

## 3. Stage 1 safeguards mapped to Stage 2 frozen contract

| Safeguard | How frozen |
| --- | --- |
| 1. Additive / frozen, unique namespace | New module path `SilicaMine/Protocol/Axi4LiteCrossbar.lean`, module/namespace `SilicaMine.Protocol.Axi4LiteCrossbar`, declarations prefixed `Xbar*` / `xbar_*` (`XbarInput`, `XbarOutput`, `XbarState`, `XbarInv`, `xbarInit`, `xbarStep`, `xbarOut`, `xbarRun`, `xbar_witness_input`, `xbar_*`); imports only frozen `SilicaMine.Protocol.RoundRobinArbiter`; no frozen protocol module/generated file edited; `SilicaMine.lean` and `scripts/check_axioms.lean` only append at Stage 3/G5; `definitions_frozen` records measured SHA-256 anchors and `null` for the new module. Gate 1 RFC not needed. |
| 2. Strengthened non-wrapper headline | Headline `xbar_routing_owner_lock_and_grant_spec` conjoins init/step/run `XbarInv` preservation; arbitrary-`k` owner lock `xbar_busy_lock_until_resp`; completed-transaction origin `xbar_resp_is_completed_owner`; combined non-preempt response-to-locked-owner; frozen `findGrant` idle-grant spec with `ownerReq = true`, `inp.req j = true`, `ptr = (j+1) % N`; idle no-request stays idle; exactly-one/zero routing; and `xbar_witness`.  Probe `xbar_response_routes_to_owner` is supporting corollary only.  `ownerReq` is meaningful in `XbarInv` and grant spec (not unused).  Headline is closed by structural proofs, not `decide`/finite enumeration. |
| 3. Vacuity / N = 0 edge | `audit/vacuity.lean` plan freezes explicit N=2 assertions (cycle1 master1 request true, cycle2 busy/owner0, cycle3 resp/respOwner0/mresp0 true/mresp1,2 false, `XbarInv 2`), headline conjunct instantiations, preempting-mutant refutation, N=1/N=3 concrete traces, N=0 edge (`¬XbarInv 0 xbarInit`, `findGrant 0 = none`, no grant), `ownerReq` non-vacuity and no-request/response-false instances; no empty/`False` assumptions or vacuous request stream. |
| 4. Mutants / reviewer plan | Acceptance requires 13 implementer mutants covering busy owner overwrite/preempt, wrong `respOwner`, dropped `resp`, leaving `busy`, idle `ownerReq := false`, idle wrong owner, no-request still busy, `mresp` broadcast, `mresp` always false, pointer no modulo, pointer no increment, owner/resp range out of range, and witness input alteration; all must fail `lake env lean` (killed). Stage 4 reviewer must author >=1 `indep_*.lean` from contract only (`--require-independent-mutants 1`), all killed. |
| 5. Independent exact crosscheck | `scripts/crosscheck/axi4lite-crossbar-routing.py` (stdlib only, no Lean import) independently re-implements `scanFrom`/`findGrant` and crossbar step/out/inv/run; checks N ∈ {1,2,3,4} and N=0 edge over deterministic + fixed-seed request/slaveResp streams, invariant, owner lock, response owner=locked owner, exactly-one iff resp, grant spec/ptr mod, witness; sabotage variants (owner overwrite, wrong respOwner, broadcast, no modulo, ignore slaveResp, drop grant request check, ownerReq false, resp always false) must fail and be detected; ends with `Checker.finish()` JSON. |
| 6. Axioms / build / purity | Axiom whitelist `[propext, Classical.choice, Quot.sound]`; append-only `#print axioms` block planned in `scripts/check_axioms.lean` at Stage 3/G5 for headline + 11 companions; no `sorry`/`admit`/custom axiom/`native_decide`/`bv_decide`; `lake build SilicaMine.Protocol.Axi4LiteCrossbar` and `bash scripts/verify.sh` exit 0 at Stage 3/G5. |
| 7. Scope non-claims / hygiene | Non-claims freeze: transaction-level single-slave safety-routing slice only; no full AXI4 bursts/IDs/outstanding ordering/interleaving, address/data channels, multi-slave, response data/error, liveness/starvation-free (frozen arbiter theorem separate), fairness/backpressure, RTL/Yosys netlist link, full `SeqCircuit`/`Tick`/X/four-state, mathematical novelty; N=0 vacuous edge only; no external publication or artifact-v1.6/Zenodo/alphaXiv metadata changes; #112 and other task files/worktrees untouched; unrelated dirty main files untouched. |

## 4. Prior-art table

| # | Work | Identifier / URL | Establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| 1 | Axilicon (2026) | arXiv `2612.18767v1`, OpenAlex `W7251732894` (verified; e-print `main.tex` checked) | Yosys/Verilog→Lean 4 netlist proof framework; evaluation includes fixed default-parameter 4→8 `wb2axip` crossbar with 2 design-local properties (reset VALID low; falling clock edge changes no output) | Fixed instance netlist properties only; no parametric ∀N/∀W protocol routing theorem, round-robin `findGrant` grant spec, multi-cycle owner-lock invariant, completed-owner response routing or witness/audit artifact. |
| 2 | eXpect ICCAD 2024 | DOI `10.1145/3676536.3676844`, OpenAlex `W4409282636`, `axi-security/eXpect` commit `60b61a19cc3a` (DOI verified, SVA checked) | Single subordinate/manager AXI4-Lite/AXI4-Full SVA verification VIP (valid/address/prot stability, reset values, response code, burst ordering) | Single manager/subordinate SVA protocol assertions, not multi-master crossbar arbitration/owner lock/response-owner routing; not Lean kernel theorem; bursts explicitly a non-claim here. |
| 3 | SV vs UVM AXI4-Lite arbitration 2023 | DOI `10.1109/southeastcon51012.2023.10115141`, OpenAlex `W4375853833` (verified) | SystemVerilog/UVM testcase verification of AXI4-Lite arbitration for a 3→6 interconnect | Simulation/UVM testbench, not a mechanized parametric Lean model/invariant theorem; no owner-lock/non-preemption/frozen `findGrant` spec. |
| 4 | ToPoNoC 2026 | OpenAlex `W7214566220` (Stage 1 verified metadata) | Chisel NoC with AXI4-Lite bridges plus simulation/monitor/scoreboard/assertion/coverage infrastructure | Hardware-generation/simulation/verification instrumentation; no Lean theorem, no parametric crossbar owner-lock/routing API. |
| 5 | AXI4 VIP 2025; AXI4 monitoring TVLSI 2026 | OpenAlex `W7133013798`; DOI `10.1109/tvlsi.2026.3732014` | Simulation VIP; runtime hardware monitoring IP | Simulation/hardware IP, not a mechanized Lean routing/owner-lock specification. |
| 6 | relAXI 2026 | arXiv `2612.24640`, OpenAlex `W7252547293` | TMR-ECC crossbar hardware architecture | Hardware design dependability/crossbar; no Lean kernel parametric routing/owner-lock theorem. |
| 7 | DRR 2026 | arXiv `2611.12979`, OpenAlex `W7225815385` | RTL benchmark for a DRR-style arbiter | Benchmark/RTL artifact; not Lean theorem and not AXI4-Lite response-owner routing/owner lock. |
| 8 | Sparkle `Verilean/sparkle IP/Bus/AXI4Lite/Props.lean` | GitHub checked (`Master.lean`/`Props.lean`/`Slave.lean`; mirror `gosuda/sloplint-corpus`) | Lean 4 single-slave AXI4-Lite handshake FSM properties (mutual exclusion, no spurious valid, persistence, write response, deadlock-free, write priority) | Single slave FSM only; no multi-master crossbar arbitration, owner lock, response-owner tag/routing, parametric `findGrant` connection or crossbar witness. |
| 9 | Fjfj PACMPL 2025 | DOI `10.1145/3729331` (Crossref DOI 200) | Coq refinement framework with a crossbar example | Coq refinement framework, not Lean 4; crossbar example is not an AXI4-Lite response-owner routing / owner-lock specification or audit artifact. |
| 10 | TileLink Murphi ICCD 2023 | DOI `10.1109/ICCD58817.2023.00015` (Crossref DOI 200) | Murphi protocol model/verification for TileLink | Different protocol/model checker, not Lean 4; not AXI4-Lite crossbar response-owner/owner-lock API. |
| 11 | QoS NoC 2021; FlooNoC; hybrid AXI4-Lite/ACE 2026 | OpenAlex `W7203836071` and Stage 1 search results | NoC/hardware interconnect and hybrid protocol work | Hardware/NoC architecture; no Lean 4 parametric crossbar routing/owner-lock theorem. |
| 12 | Local frozen SilicaMine library | `Protocol/RoundRobinArbiter.lean`, `Protocol/Axi4Lite.lean`, `Protocol/TileLinkUL.lean`, `Spec/RtlCost.lean`, `Spec/XBusArbiter.lean`, `docs/survey_next_themes.md` C04, `docs/survey_itp_hardware.md` | Concentrated `findGrant`/round-robin arbiter specs; single-slave AXI4-Lite/TileLink-UL models; RTL cost/X-bus-arbiter motif; C04 unstarted theme survey | No multi-master single-slave crossbar control model tying grant selection to locked owner, non-preemption, response owner tag and one-hot routing; this task is the additive extension. |

## 5. Bounded negative caveat and honest novelty wording

- **No direct Lean 4 arbitrary-`N` multi-master AXI4-Lite crossbar
  response-routing/owner-lock theorem artifact** was found in the bounded
  Stage 1 arXiv/OpenAlex/Crossref/GitHub surfaces and Stage 2 local registry
  checks.  Axilicon is a fixed default-parameter netlist instance with two
  design-local properties; eXpect is single-subordinate/manager SVA; Sparkle
  is single-slave Lean FSM properties; ToPoNoC/SV-UVM/VIP/relAXI/DRR are
  simulation/hardware/RTL; Fjfj is Coq with a non-AXI4-Lite-routing crossbar
  example; TileLink Murphi is a different protocol/model checker.  This is
  bounded negative evidence, not proof of universal absence; GitHub later
  queries and Crossref free-text queries were rate-limited (403/429
  UNVERIFIED).
- **Classification is REFORMALIZATION / artifact-library extension**, with
  **no mathematical novelty** claimed.  The contribution is an additive
  reusable parametric Boolean/Nat transaction-level crossbar control model
  and owner-lock/routing/frozen-`findGrant` specification API with an explicit
  `N = 2` non-preemption witness, `N = 0` edge documentation, implementer and
  independent mutants, stdlib exact crosscheck with sabotage detection, and
  axiom/vacuity audit plan.
- **No external publication or metadata changes**: artifact-v1.6/Zenodo/
  alphaXiv metadata untouched; no new arXiv version, Zenodo deposit or
  external posting without explicit user approval.

## 6. Falsifier / kill criteria

- **F1 direct duplicate**: live re-check finds an existing Lean 4 mechanized
  parametric multi-master AXI4-Lite crossbar response-routing/owner-lock
  theorem artifact or a fixed-instance work claiming the same parametric
  routing/owner-lock specification ⇒ abort as DUPLICATE and retract novelty
  claim (bounded Stage 1 search found none; Axilicon scope rechecked as fixed
  default-parameter 4→8 netlist 2 properties only).
- **F2 wrapper or weak headline collapse**: if Stage 2 contract/Stage 3
  result reduces the headline to the probe `xbar_response_routes_to_owner`
  definitional wrapper, omits genuine multi-cycle owner lock/non-preemption,
  completed-owner origin or frozen `findGrant` idle-grant specification,
  leaves `ownerReq` unused, or closes the headline by `decide`/`native_decide`
  /finite enumeration alone ⇒ STOP and KILL rather than freeze a weak contract
  (Stage 2 scratch feasibility closed all 12 statements structurally with
  exit 0, zero sorry, axioms `[propext, Quot.sound]`).
- **F3 frozen edit or scope violation**: if Stage 3 requires editing any
  frozen file/module/theorem, changing frozen definitions, importing/modifying
  another task's module, or claims full AXI4 bursts/IDs/outstanding ordering/
  interleaving, address/data channels, multi-slave, response data/error,
  liveness/starvation-free, fairness/backpressure, RTL/Yosys netlist link, or
  full `SeqCircuit`/`Tick`/X/four-state correctness ⇒ stop and escalate; new
  additive module importing only frozen `RoundRobinArbiter` only.
- **F4 audit failure**: if concrete witnesses are missing/vacuous (including
  missing N=2 cycle1 master1 request / cycle2 busy owner0 / cycle3 resp
  respOwner0 mresp0/1/2 explicit assertions, missing headline conjunct
  instantiation, missing N=0 edge documentation, or a preempting mutant not
  failing the witness), fewer than 3 implementer mutants or any mutant kill
  fails, no reviewer independent mutant, stdlib crosscheck/sabotage detection
  fails, or axioms exceed `[propext, Classical.choice, Quot.sound]` ⇒
  kill/fix.
- **F5 overclaim**: if any prose/paper/intro claims mathematical novelty, full
  AXI4-Lite compliance, bursts/IDs/outstanding ordering, multi-slave,
  response data/error, liveness/starvation-free/fairness, RTL/Yosys netlist,
  full `SeqCircuit`/`Tick`/X/four-state, or unapproved publication/metadata
  change ⇒ revise/kill.
- **F6 namespace collision or signature weakening**: if the new module/
  namespace/prefix collides with an existing module or another task's
  declaration, resolve before Stage 3; never weaken a frozen signature (e.g.,
  add assumptions to headline clauses, drop N=2 witness assertions or N=0
  edge, turn exactly-one into at-most-one, omit `ownerReq` specification, or
  alter the non-preemption witness).  Current local production grep and Stage
  2 `mine_map` checks found no collision.

## 7. Stage 2 deliverables and verification

- `research/tasks/axi4lite-crossbar-routing/G0_novelty.md` (this file)
- `research/tasks/axi4lite-crossbar-routing/contract.json` — task_id
  `axi4lite-crossbar-routing`, formal module
  `SilicaMine.Protocol.Axi4LiteCrossbar`, path
  `SilicaMine/Protocol/Axi4LiteCrossbar.lean`, headline theorem
  `xbar_routing_owner_lock_and_grant_spec`, 11 supporting theorem statements,
  frozen definitions, measured SHA-256 anchors, acceptance plan (vacuity,
  mutants 13 + independent >=1, stdlib crosscheck, axiom whitelist), budget,
  non-claims, falsifiers.  Contract lint PASS (`errors: []`).
- `research/tasks/axi4lite-crossbar-routing/blueprint.md` — leaf-first proof
  DAG, exact definitions/statements, N=0 edge/witness plan, frozen hashes,
  Stage 2 verification record, audit plan, kill criteria, non-claims.
- `research/tasks/axi4lite-crossbar-routing/sketches/Skeleton.lean` — G2
  typecheck sketch under `set_option autoImplicit false`, importing frozen
  `SilicaMine.Protocol.RoundRobinArbiter`; `lake env lean` exit 0 with
  exactly 12 expected `sorry` warnings.
- Scratch closed feasibility outside repo (not committed):
  `/tmp/opencode/Axi4LiteCrossbarFeasibility.lean`, exit 0, zero `sorry`, no
  Mathlib import, headline axioms `[propext, Quot.sound]`.
- Ledger: append G0 row to `docs/novelty_ledger.md` per convention; commit
  only Stage 2 task artifacts and ledger row on `main`.

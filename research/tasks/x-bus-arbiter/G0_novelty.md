# G0 novelty — issue #95 `x-bus-arbiter` (bus arbitration / backpressure boundary × X)

Date: 2026-12-16. Stage 2 (novelty gate G0). Classification:
**REFORMALIZATION** (artifact / library extension; no mathematical novelty
claimed). Not DUPLICATE in the queried scope. Stage 0 + Stage 1 record:
issue #95 body and its Stage 1 survey comment (read in full). Stage 1 verdict:
PASS to G0 as a `REFORMALIZATION / artifact-extension` candidate A1
`x-bus-arbiter`; CDC FIFO backup candidate B1 was not adopted and is not
mixed in. This document freezes A1 in `contract.json` / `blueprint.md` /
`sketches/Skeleton.lean` (G2 typecheck exit 0, `sorry` warnings only;
feasibility probe `/tmp/opencode/BusProbe.lean` exit 0 with all nine frozen
statements closed, not committed).

The seed's warning is respected: A1 is **not** a one-step request-sampling
re-skin, **not** a pointwise frozen `xStepW` wrapper, and **not** a CDC FIFO
`resolve` rename. The candidate freezes a genuine bus-arbitration /
backpressure FSM with independent state variables `reqLatch`, `grant`,
`inFlight`, `ptr`, a stalled-withdrawal known `.one` → `.x` taint transition
absent from frozen absorbing `xStep`, and an all-known witness stream (no
input `.x`/`.z`) that blocks sub-unity `LatencyRefines`.

## Query log

### Stage 1 record (from issue #95 survey comment, 2026-12-16)

Authenticated `gh api search/code`, arXiv API, OpenAlex, Crossref and
`mine_map.py --external` were run in Stage 1. Key Stage 1 results:

- `gh api search/code` (authenticated): `FourState arbiter language:Lean` =
  0; `FourState FIFO language:Lean` = 0; `FourState arbitration language:Lean`
  = 0; `X-optimism arbiter language:Lean` = 1
  (`thomasnormal/svgolf :: tests/arbiter/negative/Refute.lean`,
  content-checked: N-client Boolean fair-arbiter task with `xopt_refuted` /
  `ring_refuted` / `reset_edge_refuted` refuting never-reset register power-up
  from 2-state init; no FourState sticky in-flight grant / backpressure
  request-grant separation / CDC FIFO X); `backpressure X language:Lean` =
  152 (non-hardware Lean noise; not exhaustively inspected);
  `arbiter unknown language:Lean` = 6 (EVM/artifact/virtio noise).
- arXiv API (HTTP 200 queries): `"four-valued" AND "arbiter"` = 0;
  `"four-valued" AND "FIFO"` = 0; `"X-propagation" AND "arbiter"` = 0;
  `"X-optimism" AND "bus"` = 0; `"CDC FIFO" AND "formal verification"` = 0;
  `"arbiter" AND "backpressure" AND "formal verification"` = 0;
  `"four-state" AND "hardware" AND "Lean"` = 0; `"X propagation" AND
  "arbitration"` = 0; `"bus arbitration" AND verification` = 0;
  `"asynchronous FIFO" AND "formal"` = 3 (unrelated); `"X-optimism"` = 10
  (unrelated); `"X-pessimism"` = 0. Stage 1 recorded arXiv 429 UNVERIFIED for
  `"Lean" AND arbiter`, `"Lean" AND FIFO AND hardware`, `"backpressure" AND
  "formal" AND hardware`, `"X propagation" AND "formal verification"`;
  Stage 2 re-queried several of these below.
- OpenAlex `title_and_abstract.search`: `four-valued arbiter` = 164 (PUF
  noise etc.), `X-propagation arbiter` = 6 (unrelated), `X-optimism X-pessimism
  verification` = 2 (ISQED 2014 hits), `four-state Verilog formal
  verification` = 10 (Reveal/2611.36723 etc.), `CDC FIFO formal verification`
  = 2, `asynchronous FIFO metastability formal verification` = 2, `arbiter
  backpressure formal verification` = 0, `Lean 4 arbiter hardware
  verification` = 0, `bus arbitration protocol verification X` = 0.
  Counts are broad/noisy and treated as bounded evidence.
- Crossref DOI resolution HTTP 200 confirmed 13 DOIs (see prior-art table).
- Live arXiv abs pages fetched: arXiv:2612.18767 (Axilicon), arXiv:2406.06533
  (CDC methodology), arXiv:2612.05161 (InFormal), arXiv:2612.05355
  (LeanHardware), arXiv:2607.16855 (Rtl2lean), arXiv:2607.27259
  (CircuitProver), arXiv:2012.02791 (gate-level X/IFT), and arXiv:2611.36723
  (Power-Aware Simulation/Formal Equivalence for SystemC/SV RTL; metadata/abs
  confirmed in Stage 1 survey).
- Local `mine_map.py check --external`: `bus_x_sticky_persistence` =
  SIMILAR_EXISTS (12, own #85 `spec_x_reset_sticky` and #90
  `spec_x_power_retention` only); `bus arbitration backpressure CDC FIFO X` =
  SIMILAR_EXISTS (12, own 2-state CDC FIFO / latency / FIFO primitives only);
  `bus arbiter X propagation formal` = CLEAR_TO_MINE (0); `backpressure X
  persistence arbiter` = SIMILAR_EXISTS (12, own 2-state arbiter / N=8
  backpressure links); `CDC FIFO four-state X` = SIMILAR_EXISTS (12, own
  `spec_xfree_refinement`, `spec_xoptimism_check`, `spec_x_*` and own CDC
  substrate); `arbiter unknown grant formal verification` = SIMILAR_EXISTS
  (12, own 2-state arbiter); `bus protocol X-optimism arbitration` =
  SIMILAR_EXISTS (12, own `proto_tilelink_ul` only). No ALREADY_MINED /
  IN_PROGRESS.

### Stage 2 live re-spot-check (2026-12-16, this agent)

- `python3 scripts/mine_map.py check --external` (live re-run):
  - `bus arbiter X backpressure taint` = **SIMILAR_EXISTS (12)**; only own
    2-state `spec_prim_arbiter_ppc` and N=8 backpressure/index-lock links.
  - `bus_x_sticky_persistence` = **SIMILAR_EXISTS (12)**; only own
    `spec_x_reset_sticky` and `spec_x_power_retention`.
  - `bus arbiter backpressure X latency` = **SIMILAR_EXISTS (12)**; only own
    2-state arbiter links. No new conflicts.
- Authenticated `gh api search/code` (gh CLI logged in as kyama17):
  - `FourState arbiter language:Lean` = **0**
  - `FourState backpressure language:Lean` = **0**
  - `FourState FIFO language:Lean` = **0**
  - `FourState bus language:Lean` = **34**; top hits only
    `lonaparte/powerlib-personal` power-electronics `FourState.lean` /
    `FourStateBoundary.lean` and `facebookresearch/atlas-lean`
    `BusyBeaverStepsFour`, no bus-arbiter protocol theorem.
  - `FourState CDC language:Lean` = **5**; all hits are
    `lonaparte/powerlib-personal` power-electronics `FourState` / `PLLDC`,
    no CDC protocol theorem.
  - `"X propagation" arbiter language:Lean` = **0**
  - `bus arbiter language:Lean` = **6**; hits:
    `Verilean/sparkle :: IP/Bus/AXI4Lite/Props.lean` (content-checked below),
    `Blobicue/thermo_sim`, `gosuda/sloplint-corpus` (copy of Sparkle),
    `Mesabloo/fugue` PlusCal, `fxeqxmulfx/transformer`,
    `Nova-Violet-Role/RoT-MoE` — no FourState bus-arbiter X theorem.
  - Content check of `Verilean/sparkle IP/Bus/AXI4Lite/Props.lean` (via
    `gh api repos/.../contents`): pure state-machine model of an AXI4-Lite
    slave handshake controller with `SlaveInputs` fields all `Bool`
    (`awvalid`, `wvalid`, `bready`, `arvalid`, `rready`), safety / compliance
    / liveness / fairness proofs in 2-state Bool; grep found no
    `FourState`, `backpressure` X, sticky `.x` or `LatencyRefines` theorem.
- arXiv API HTTP 200 (six queries, 2026-12-16):
  - `all:"four-valued" AND all:"arbiter"` = 0
  - `all:"four-state" AND all:"bus" AND all:"formal"` = 0
  - `all:"X propagation" AND all:"arbitration"` = 0
  - `all:"backpressure" AND all:"within" AND all:"formal"` = 1
    (urban traffic intersection control — irrelevant)
  - `all:"Lean 4" AND all:"arbiter"` = 0 (Stage 1 429 query now completed)
  - `all:"Lean" AND all:"bus arbiter"` = 0
- OpenAlex API HTTP 200:
  - `search=four-valued arbiter formal verification` = 15366 (broad noisy;
    top hits Newtonian arbiters / hardware synthesis / ARBITER policy, none
    FourState bus X) — bounded/noisy.
  - `search=bus arbiter backpressure formal verification` = 84; top hits
    QoS on-chip networks / NoC modular verification / timing isolation of
    hardware enclaves — no FourState in-flight grant X persistence theorem.
  - `search=FourState bus arbiter Lean` = **0**.
  - `search=X propagation bus arbitration` = 2480 (broad noisy; top hits
    multiaccess bus arbitration schemes / SoC bus verification methodology /
    round-robin protocols — no kernel-checked FourState X persistence).
  - `title_and_abstract.search` for `FourState arbiter Lean` and
    `FourState backpressure Lean` returned **HTTP 400 Bad Request**
    (recorded UNVERIFIED; syntax not valid for this endpoint).
- Crossref metadata re-resolution 2026-12-16 (HTTP 200 / 429 honest split):
  - HTTP 200 confirmed: `10.1145/337292.337384` (Goel & Lee, CoreConnect bus
    arbiter core), `10.1109/isqed.2014.6783381` (Chang/Liu/Browy, X bugs),
    `10.1145/3622805` (Essence of Verilog), `10.1007/3-540-55676-1_12`
    (Genrich & Shapiro, arbiter cascade), `10.1109/conit55038.2022.9848195`
    (Gray-code async FIFO metastability coverage).
  - HTTP 429 Too Many Requests on this run (Stage 1 resolved/verified;
    recorded UNVERIFIED here): `10.1109/async.2010.25`,
    `10.1145/309847.310024`, `10.1109/tc.2018.2808185`,
    `10.1007/bfb0028766`. Other Stage 1 DOIs not requeued.

Bounded negative evidence caveat: zero-hit / noisy-count results are bounded
to the queried API surfaces and cannot prove absence. Stage 4 may still fire
the duplicate abort if a mechanised FourState bus-arbiter/backpressure
persistent-X theorem is found.

## Prior-art table

| Source | What it proves/shows | FourState bus-arbiter/backpressure in-flight grant persistence + LatencyRefines? | URL / DOI |
|---|---|---|---|
| Goel & Lee, DAC 2000, *Formal verification of an IBM CoreConnect processor local bus arbiter core* | Formal verification of a real 2-state bus arbiter core | No — 2-state model checking; no FourState `.x` in-flight grant taint/persistence, no backpressure request/grant state separation theorem, no `LatencyRefines` obstruction | https://doi.org/10.1145/337292.337384 (Crossref 200 re-confirmed 2026-12-16) |
| Yan, Greenstreet, Eisinger, ASYNC 2010, *Formal Verification of an Arbiter Circuit* | Continuous-time arbiter circuit verification, almost-sure liveness | No — continuous-time circuit model; no discrete FourState `.x` persistence / taint or bus backpressure witness | https://doi.org/10.1109/async.2010.25 (Stage 1 verified; Stage 2 Crossref 429) |
| Emerson & Namjoshi 1998; Genrich & Shapiro 1992; Chehaibar et al. 1996; Hafaiedh et al. 2018 | Parameterized bus arbitration / arbiter cascade / algebraic & model-checking protocol verification | No — 2-state / algebraic / model-checking; no FourState X carrier or kernel-checked in-flight grant persistence | https://doi.org/10.1007/bfb0028766 , https://doi.org/10.1007/3-540-55676-1_12 (200), https://doi.org/10.1007/978-0-387-35079-0_28 , https://doi.org/10.1504/ijccbs.2018.096193 |
| Chang, Liu, Browy, ISQED 2014, *Automated methods for eliminating X bugs* | Simulation X-bug elimination, X-optimism / X-pessimism RTL masked-X detection and gate false-X elimination | No — simulation/EDA method; no Lean kernel bus-arbiter in-flight grant FSM persistence or `LatencyRefines` theorem | https://doi.org/10.1109/isqed.2014.6783381 (Crossref 200 re-confirmed 2026-12-16) |
| Bening, DAC 1999, *A two-state methodology for RTL logic simulation* | Methodology eliminating X-state in RTL simulation | No — 2-state methodology; no FourState formal persistence theorem | https://doi.org/10.1145/309847.310024 (Stage 1 verified; Stage 2 Crossref 429) |
| Chen et al., OOPSLA 2023, *The Essence of Verilog: A Tractable and Tested Operational Semantics for Verilog* | Four-state operational semantics for Verilog | No — executable 4-value semantics; no bus arbiter/backpressure state machine, no in-flight grant taint/persistence, no Lean `LatencyRefines` | https://doi.org/10.1145/3622805 (Crossref 200 re-confirmed 2026-12-16) |
| arXiv:2012.02791, *A Unified Model for Gate Level Propagation Analysis* | Unified gate-level X/fault/IFT propagation model | No — gate-level propagation analysis; no Lean 4 / bus arbiter FSM | https://arxiv.org/abs/2012.02791 (abs verified Stage 1) |
| arXiv:2611.36723 (v2 2026-12-06), *Power-Aware Simulation and Formal Equivalence for Unmodified SystemC and SystemVerilog RTL* | Four-state X/Z simulation + Btor2/SystemVerilog equivalence, power-domain focus | No — C++/Btor2 tool for power-aware RTL; no kernel-checked FourState bus arbiter/backpressure in-flight grant persistence theorem | https://arxiv.org/abs/2611.36723 (abs verified Stage 1) |
| arXiv:2612.18767, *Axilicon: Lean 4 Framework for Multi-Level Hardware Verification* | Lean 4 framework for Yosys netlist modeling; undefined values treated as free inputs, metastability as old/new bit mixture; dual-clock FIFO 12 properties / AXI4-Lite crossbar | No — persistent FourState `.x` in-flight grant, backpressure request/grant state separation, protocol-violation taint and stateful persistence are not its claims; closest Lean hardware framework, not a duplicate | https://arxiv.org/abs/2612.18767 (abs verified Stage 1) |
| `thomasnormal/svgolf` (`tasks/arbiter/Spec.lean`, `tests/arbiter/negative/Refute.lean`) | Lean 4 N-client Boolean fair arbiter task (G0–G4, XSafe, MooreOut, power-up from any state, known stimulus); negative refutations for never-reset registers | No — 2-state Bool arbiter task; refutations are power-up 2-state init, no FourState `.x` in-flight grant sticky persistence / backpressure separation / CDC FIFO X | https://github.com/thomasnormal/svgolf (Stage 1 authenticated content check) |
| `thomasnormal/proglib` (`LeanModels/Sv/Basic.lean`, `Known2.lean`) | Lean 4 4-state SV logic/LVec operations and known-2-state simplification | No — expression-level 4-state semantics; no arbiter/FIFO UI-level persistence/refinement theorem | https://github.com/thomasnormal/proglib (Stage 1 authenticated content check) |
| `Verilean/sparkle` (`IP/Bus/AXI4Lite/Props.lean`) | Lean 4 AXI4-Lite slave FSM: Bool safety/compliance/liveness/fairness proof | No — all inputs `Bool`; no FourState, backpressure X, sticky grant or `LatencyRefines`; content-checked Stage 2 2026-12-16 | https://github.com/Verilean/sparkle (Stage 2 `gh api` content check) |
| Shivali & Khosla, CONIT 2022 | Gray-code async FIFO metastability coverage with delay-buffer injection, JasperGold | No — 2-state Gray FIFO equivalence/coverage; no FourState `.x` persistence/Lean theorem | https://doi.org/10.1109/conit55038.2022.9848195 (Crossref 200 re-confirmed 2026-12-16) |
| arXiv:2406.06533 (DVCon Europe 2023), *Pragmatic Formal Verification Methodology for Clock Domain Crossing (CDC)* | CDC verification methodology with metastability injection | No — methodology; no Lean / FourState bus arbiter persistence theorem | https://arxiv.org/abs/2406.06533 (abs verified Stage 1) |
| Friedrichs, Fugger, Lenzen, IEEE TC 2018, *Metastability-Containing Circuits* | Time/value-discrete metastability-containing circuits model | No — circuit theory for metastability; no Lean `LatencyRefines` bus arbiter FSM persistence | https://doi.org/10.1109/tc.2018.2808185 (Stage 1 Crossref verified; Stage 2 429) |
| Own #53/#67/#73/#85/#87/#89/#90 and own 2-state Protocol (#50/#56/#66/#71 arbiter, #7/#58 CDC) | Frozen `xStep` absorbing `.x`, width lift, `xTopObs` / `xFreeStreamSpec` / `LatencyRefines` blind spot, reset-origin sticky (#85), SRAM collision (#87), uninit array (#89), power retention (#90), 2-state arbiter/backpressure/CDC models | Reusable substrate only. None has a bus-arbitration / backpressure FSM with independent `reqLatch` vs `grant`/`inFlight`/`ptr`, stalled withdrawal known→`.x` taint, and all-known witness persistence; own 2-state arbiter links (#71/#50 etc.) have no FourState `.x`. | local `SilicaMine/Spec/*`, `SilicaMine/Protocol/*` |

Reusable frozen names verified by source grep (Stage 2): `FourState` /
`mux4` / `SkidInput4` (XFreeRefinement), `XState` / `xStep` / `xDet`
(StatefulXDetector), `XStateW` / `SkidInput4W` / `xStepW`
(StatefulXDetectorWidth), `xTopObs` / `xFreeStreamSpec` /
`xTopObs_reg_x_eq_one` (XStickyLatency), `StreamSpec` / `LatencyRefines`
(Core/LatencyRefinement), `SeqCircuit` / `run` / `eval` /
`invariant_holds` (Core/Circuit). The committed `lemma_index.json` is
intentionally stale re recent tasks and is not rebuilt by this Stage 2 task.

## Classification and frozen design

**REFORMALIZATION / artifact extension** (library / benchmark /
engineering). Not DUPLICATE: no mechanised Lean FourState bus-arbitration /
backpressure model with independent request-latch vs in-flight grant state,
stalled-withdrawal known → `.x` taint, forall-input multi-cycle persistence,
and a sub-unity `LatencyRefines` obstruction was found in the queried scope
(bounded negative evidence above). No `verified-novel-candidate` /
mathematical novelty is claimed.

**Public claim (one sentence).** In a new module only, a bus-arbitration /
backpressure state machine over frozen `XStateW N` separates the sampled
pending-request register `reqLatch` from the registered in-flight grant
vector `grant` (plus `inFlight` and round-robin pointer `ptr`), holds the
grant under backpressure while `reqLatch` updates independently, taints a
stalled in-flight known `.one` grant whose requester withdraws/changes to
`.x` (a new transition absent from frozen absorbing `xStep`), refuses to
retire any grant containing `.x` so that every `.x` grant persists for every
input stream and cycle count, and blocks every sub-unity `LatencyRefines`
claim against the frozen transported X-free ideal along an explicit all-known
withdrawal/backpressure witness stream with observation gap exactly 1.

**Frozen new definitions (new module only, importing `XStickyLatency`).**
- `BusInput N := { req : Fin N → FourState, ready : FourState }`.
- `BusState N := { reqLatch : Fin N → FourState, grant : XStateW N,
  inFlight : Bool, ptr : Nat }` — at least two independent state-variable
  groups: request-latch register vs grant/inFlight/pointer.
- `zeroGrantX N`; cyclic scan `scanReq N req p k` / `busFindGrant N p req`;
  pointer update `busNextPtr N p sel`; `latchGrant N sel req` (known `.one`
  request -> known `.one` grant; other nonzero `.x`/`.z` selected -> `.x`
  unknown-owner grant; others/none -> known zero); `grantUnknownB g :=
  decide (∃ k, (g k).reg = .x ∨ (g k).reg = .z)`; `taintGrant g req`
  (preserve `.x`, hold `.one` when `req j = .one`, taint known `.one` to
  `.x` when `req j ≠ .one`, leave `.zero`/`.z` unchanged).
- `busInit N`: all `reqLatch .zero`, known-zero grant, `inFlight false`,
  `ptr 0`.
- `busStep N s i`: idle samples requests and latches/scans if any non-zero
  request (entering flight and advancing pointer); in-flight updates
  `reqLatch := i.req`, retires to idle with known-zero grant only when
  `ready = .one` and the grant has no unknown `.x`/`.z` entry, otherwise
  holds/taints the grant via `taintGrant` and stays in flight. Deliberately
  NOT frozen absorbing `xStep`: frozen `xStep` never generates `.x` from a
  known register and known input.
- `busCircuit N : SeqCircuit (BusState N) (BusInput N) (XStateW N)` with
  `out s := s.grant`.
- `busToSkidInput` and definitional transport `busFreeStreamSpec j d`
  (transports frozen `xFreeStreamSpec` along `busToSkidInput`; proved by
  `rfl` as `busFreeStreamSpec_apply`; never a redefinition/weakening).
- `busAbortStream j`: explicit all-known witness stream (cycle 0 requester `j`
  `.one`, `ready = .one`; cycle 1 `ready = .zero`, all requests `.zero`;
  cycles ≥ 2 requester `j` `.one`, `ready = .one`; no input `.x`/`.z`).
- Reuses frozen `FourState`, `SkidInput4`, `XState`, `xStep`, `xDet`,
  `XStateW`, `SkidInput4W`, `xStepW`, `xTopObs`, `xFreeStreamSpec`,
  `xTopObs_reg_x_eq_one`, `SeqCircuit` / `run` / `eval`, `LatencyRefines`,
  `StreamSpec` verbatim by import; never redefines them.

**First lemma (Stage 0/1 seed name mapping).** Seed
`bus_x_sticky_persistence` is frozen verbatim as the forall-input multi-cycle
theorem (`∀ inp t k j`, grant `j` `.x` at `t` → `.x` at `t + k`). The
new-transition leaf is `bus_request_withdrawal_taints_inflight`; state
separation is `bus_backpressure_holds_grant`; supporting standalone theorems
freeze unbounded persistence, all-known witness persistence, ideal-spec
companion, definitional spec transport, and an `N = 2` non-vacuity witness;
the headline is `busArbiter_blocks_latencyRefines`.

## Falsifiers (何が分かれば「新規でない / KILL」か)

- **F1 (mandatory kill / re-skin falsifier):** if the headline proof collapses
  to one-step unfolding / pointwise frozen `xStepW` re-application /
  re-instantiation of #73 `xSticky_blocks_latencyRefines` or a #85/#87/#89/#90
  rename because the bus FSM, state separation and known→`.x` withdrawal
  taint do not contribute, **or** fewer than two of
  {`bus_backpressure_holds_grant` state separation,
  `bus_request_withdrawal_taints_inflight` new known→`.x` leaf,
  `bus_x_sticky_persistence` forall-input multi-cycle persistence} survive as
  standalone theorems → KILL the task and demote it to a note.
- **F2 (vacuity witness):** the `N = 2` witness `bus_x_nonvacuous` must
  instantiate: all-known `busAbortStream 0` gives cycle-1 known `.one` grant
  0 -> cycle-2 known `.one` → `.x` via stalled withdrawal/backpressure,
  clean requester 1 remains known `.zero`, `inFlight = true`,
  `reqLatch 0 = .zero`, ideal observation 0, circuit top observations 1 at
  cell 0 and 0 at cell 1. Absence of any such witness → KILL.
- **F3 (scope / frozen boundary):** if Stage 3 needs to edit any off-limits
  file, redefine `xTopObs`/`xFreeStreamSpec`/`busFreeStreamSpec` as a
  non-definitional weakening, add a new pin/cost API/external tool, or claim
  full Verilog X semantics (Z strength/multiple drivers/delay/scheduling),
  resolution-after-window, fairness/starvation/liveness, or electrical/
  analog timing/MTBF physics → stop and escalate (KILL/blocked).
- **DUPLICATE abort:** if any live re-check finds a mechanised (Lean or
  comparable kernel-checked) FourState bus-arbiter / backpressure in-flight
  grant persistence theorem → abort as DUPLICATE. Stage 2 live re-check
  2026-12-16 found none in the queried scope (bounded negative evidence).

## Kill criterion (seed kill made concrete)

1. 1-step unfolding / pointwise re-application, with no independent
   persistence / state-separation / latency conclusions (seed's explicit
   kill) → Stage 1/2 KILL.
2. Two or more independent state variables (`reqLatch` vs
   `grant`/`inFlight`/`ptr`) do not yield an independent separation theorem,
   or backpressure grant hold and independent request-latch update cannot be
   distinguished → KILL.
3. No bus-specific known→`.x` transition (stalled withdrawal/change taint),
   and only frozen `xStep` / init `.x` is carried around (#73/#85 re-skin) →
   KILL.
4. Multi-cycle persistence (`∀ k` or `∀ B ∃ k`) or input quantification
   (`∀ inp` or explicit `∃ witness`) is missing, or no `N = 2` non-vacuous
   witness exists → KILL.
5. Mixing CDC FIFO backup B1 / renaming `resolve` / reducing to a 1-step
   injection → separate or KILL.
6. Frozen file edit, new pin/cost API, redefinition of `LatencyRefines` /
   `xTopObs` / `xFreeStreamSpec`, or a proof that needs
   resolution-after-window / MTBF / electrical timing physics → blocked /
   escalate.
7. Live API re-check finds the exact mechanised FourState bus/CDC X theorem
   → DUPLICATE abort.

## Boundary against neighbouring tasks

- **#85 `xResetSticky`**: reset-origin `.x` in a single register; no bus
  request/grant state machine, no backpressure, no withdrawal taint.
- **#87 `XSramCollision`**: same-address SRAM R/W collision taints array cell;
  no bus flight/backpressure FSM.
- **#89 `XSramUninit`**: uninitialized SRAM array cleared by sparse write;
  opposite direction / array model, no bus arbitration.
- **#90 `XPowerRetention`**: power mode save→off→restore FSM; taint at
  power-off, retention shadow; no request latch/grant/backpressure/round-robin
  pointer.
- **#73 `XStickyLatency`**: reset-free input-injection witness (`xInjectStream`)
  into a single register; this task uses an all-known witness with no input
  `.x` and a stateful bus FSM.
- **Own 2-state Protocol (#50/#56/#66/#71 arbiter, #7/#58 CDC FIFO)**:
  2-state liveness/backpressure lock and 2-state CDC `resolve`; no FourState
  `.x` in-flight grant persistence.
- **CDC FIFO backup B1**: not mixed into A1; remains uninclaimed here.

## Evidence caveats

Negative evidence is **bounded**: authenticated `gh api` code searches over
the queried scopes, live arXiv/OpenAlex/Crossref re-checks, plus local
`mine_map --external`. Zero-hit / noisy-count results are not a completeness
proof. Stage 2 OpenAlex endpoint syntax produced HTTP 400 for two
`title_and_abstract.search` queries and Stage 2 Crossref rate-limited four
DOIs (HTTP 429); these are recorded as UNVERIFIED at Stage 2, relying on
Stage 1's broader verified queries for the full prior-art table. The claim is
scoped to: no mechanised Lean FourState bus-arbitration / backpressure
in-flight grant persistence + `LatencyRefines` theorem in the queried scope,
and no such theorem in frozen SilicaMine.

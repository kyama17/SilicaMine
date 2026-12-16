# G0 novelty — issue #96 `x-dft-scan` (DFT / scan-enable / observation boundary × X)

Date: 2026-12-16. Stage 2 (novelty gate G0). Classification:
**REFORMALIZATION** (artifact / library extension; no mathematical novelty
claimed). Not DUPLICATE in the queried scope. Stage 0 + Stage 1 record:
issue #96 body and its Stage 1 survey comment (read in full). Stage 1 verdict:
PASS to G0 as a `REFORMALIZATION / artifact-extension` candidate A1
`x-dft-scan` (DFT / scan-enable / observation boundary × X). This document
freezes A1 in `contract.json` / `blueprint.md` / `sketches/Skeleton.lean`
(G2 typecheck exit 0, `sorry` warnings only; feasibility probe
`/tmp/opencode/DftProbe.lean` exit 0 with all eleven frozen statements closed,
not committed).

The seed's warning is respected: A1 is **not** a pointwise frozen `xStepW`
wrapper, **not** a one-step `Function.update` unfolding re-skin, and **not** a
#85/#87/#89/#90/#95 rename. The candidate freezes a genuine DFT scan-boundary
FSM with two independent state-variable groups: registered scan-enable mode
`seQ : FourState` and scan-chain data `chain : XStateW W`; a new unknown-select
known→`.x` taint via frozen `mux4`; a directional scan-shift X-bleed along the
chain; mode/chain state separation; forall-input multi-cycle persistence; and
an explicit witness stream (all `din`/`sin` known, only the cycle-0
scan-enable boundary sample `.x`) that blocks sub-unity `LatencyRefines`.

## Query log

### Stage 1 record (from issue #96 survey comment, 2026-12-16)

Authenticated `gh api search/code`, arXiv API, OpenAlex, Crossref and
`mine_map.py --external` were run in Stage 1. Key Stage 1 results:

- `gh api search/code` (authenticated): `FourState scan language:Lean` = 5
  (FiniteStateNormality / Magma DDT / finite-state-randomness / powerlib /
  CFSG; no hardware DFT/scan-chain theorem); `FourState dft language:Lean` = 0;
  `scan-enable language:Lean` = 0; `"scan enable" language:Lean` = 4
  (JS debundle noise); `"scan chain" language:Lean` = 11 (L4YAML /
  project-euler noise); `"boundary scan" language:Lean` = 21 (math/general
  software noise); `X-optimism scan language:Lean` = 1
  (`thomasnormal/svgolf :: tests/seq_counter/negative/Refute.lean`,
  content-checked: seq_counter x-optimism / never-reset power-up refutation,
  no DFT scan); `X propagation scan language:Lean` = 355 (non-hardware noise;
  top hits checked, not exhaustive); `JTAG language:Lean` = 116 (noise);
  `DFT hardware language:Lean` = 16 (GPU/TPU compute noise); `scan multiplexer
  language:Lean` = 18 (noise); `X-propagation language:Lean` = 1 unrelated.
  Repo scans `thomasnormal/svgolf scan` = 81, `thomasnormal/proglib scan` =
  142, `zhanghongce/verilog-diff scan` = 4, `jeffadickson/CDCForge scan` = 0,
  `hkust-zhiyao/LeanHardware scan` = 44: tooling/lexer/audit scripts, no
  hardware DFT scan-chain X persistence theorem.
- arXiv API (HTTP 200 queries): 0-hit queries included
  `all:"four-valued" AND all:"scan"`, `all:"four-valued" AND all:"DFT"`,
  `all:"four-state" AND all:"hardware" AND all:"Lean"`,
  `all:"X-propagation" AND all:"scan"`, `all:"X-optimism" AND all:"scan"`,
  `all:"scan" AND all:"formal verification" AND all:"X"`,
  `all:"boundary scan" AND all:"formal verification"`,
  `all:"DFT" AND all:"four-valued"`, `all:"scan chain" AND all:"formal
  verification"`, `all:"test" AND all:"X propagation" AND all:"hardware"`.
  `all:"scan chain" AND all:"X"` = 1 (arXiv:1801.10333, metal-contact-opening
  scan-chain fault analysis; unrelated); `all:"scan enable" AND all:"X"` = 2
  (medical/muon tomography; unrelated). Direct abs pages fetched:
  arXiv:2012.02791, 2611.36723, 2612.18767, 2612.05355, 2607.16855,
  2607.27259, 2612.05161, 2612.15219.
- OpenAlex `search`: `four-valued scan chain X formal verification` count
  113611 (broad noisy; top: RSN formal verification 2014), `X-propagation
  scan chain test` 168713 (top: X-masked compactor 2012), `X-optimism
  X-pessimism scan DFT` 16, `boundary scan JTAG formal verification` 455
  (top: RSN formal verification), `formal verification scan chain` 172271
  (top: BIST formal verification 2007 / RSN 2014), `unknown values test
  automation Boolean reasoning` 9647 (Kochte 2014), `X-masking unknown test
  response scan` 103811 (X-Align / masking), `X-optimism X-pessimism hardware
  verification` 681. Counts are noisy and treated as bounded evidence.
- Crossref individual DOI resolution HTTP 200 confirmed 14 DOIs in Stage 1
  (see prior-art table); `10.18419/opus-3325` Crossref 404 (OpenAlex metadata
  /abstract confirmed), `10.18419/opus-3246` OpenAlex confirmed (Crossref
  429). Stage 1 hit many Crossref HTTP 429s and used individual DOI lookup +
  OpenAlex to supplement.
- Local `mine_map.py check --external`: `dft_x_sticky_persistence` =
  SIMILAR_EXISTS (12, own #85 `spec_x_reset_sticky` and #90
  `spec_x_power_retention` only); `DFT scan-enable observation X refinement`
  = CLEAR_TO_MINE (0); `scan chain X propagation persistence` =
  CLEAR_TO_MINE (0); `scan boundary four-state X` = SIMILAR_EXISTS (12, own
  X substrate only); `boundary scan JTAG X propagation` = CLEAR_TO_MINE (0);
  `scan multiplexer X-optimism` = CLEAR_TO_MINE (0); `scan_enable unknown
  taint register` = CLEAR_TO_MINE (0). No ALREADY_MINED / IN_PROGRESS.

### Stage 2 live re-spot-check (2026-12-16, this agent)

- `python3 scripts/mine_map.py check --external` (live re-run):
  - `dft_x_sticky_persistence` = **SIMILAR_EXISTS (12)**; only own
    `spec_x_reset_sticky` and `spec_x_power_retention`.
  - `DFT scan-enable observation X refinement` = **CLEAR_TO_MINE (0)**.
  - `scan chain X propagation persistence` = **CLEAR_TO_MINE (0)**.
  No new conflicts.
- Authenticated `gh api search/code`:
  - `FourState scan language:Lean` = **5** (Stage-1 same noise families; no
    DFT/scan-chain hardware theorem).
  - `FourState dft language:Lean` = **0**
  - `"scan-enable" language:Lean` = **0**
  - `"scan chain" X language:Lean` = **11** (L4YAML/project-euler noise)
  - `X-optimism scan language:Lean` = **1** (`thomasnormal/svgolf`
    seq_counter refutation fixture; no DFT scan)
  - `FourState "scan boundary" language:Lean` = **0**
- arXiv API HTTP 200 (six queries, 2026-12-16):
  - `all:"four-valued" AND all:"scan"` = 0
  - `all:"four-state" AND all:"DFT"` = 5 (all first-principles magnetism /
    condensed-matter DFT noise — "DFT" = density functional theory)
  - `all:"X-propagation" AND all:"scan"` = 0
  - `all:"scan-enable" AND all:"formal"` = 1 (VLBI geodetic session; unrelated)
  - `all:"scan chain" AND all:"formal verification"` = 0
  - `all:"DFT" AND all:"formal verification" AND all:"unknown"` = 0
- OpenAlex API HTTP 200:
  - `search=four-valued scan chain formal verification` count 129854 (broad
    noisy; top hits smart-contract survey, Baranowski RSN thesis, neural-net
    verification — no Lean FourState DFT theorem).
  - `search=DFT scan-enable X propagation formal` count 4349 (top: DFT
    materials review, power-aware DFT scan reordering survey, large-SoC DFT
    implementation — no mechanised scan-enable X persistence theorem).
  - `search=scan boundary four-state X persistence` count 53913 (broad noisy;
    top hits unrelated boundary-state calculus / quantum / gravity).
  - `search=X-optimism X-pessimism scan DFT` count 16 (top hits trace+scan
    debuggability, parametric IC testing, Kochte 2014 unknown-value Boolean
    reasoning — none Lean FourState DFT persistence).
  - `search=Lean 4 DFT scan chain hardware verification` count 143 (top hits
    generic DFT/security surveys — no Lean kernel scan-chain X theorem).
- Crossref metadata re-resolution 2026-12-16 (HTTP 200 / 429 honest split):
  - HTTP 200 confirmed: `10.1109/ets.2016.7519290` (Kochte et al., formal
    verification of secure reconfigurable scan network infrastructure),
    `10.1109/isqed.2014.6783381` (Chang/Liu/Browy, X bugs),
    `10.1145/3622805` (Essence of Verilog).
  - HTTP 429 Too Many Requests on this run (Stage 1 resolved/verified;
    recorded UNVERIFIED here): `10.1145/2699863`,
    `10.1109/test.2012.6401555`, `10.1109/ats.2014.28`,
    `10.1109/vlsid.2007.112`, `10.1109/tvlsi.2008.2004589`,
    `10.1109/tcad.2011.2181847`, `10.1007/s10836-018-5717-x`,
    `10.1109/tc.2018.2808185`. Other Stage 1 DOIs not requeued.

Bounded negative evidence caveat: zero-hit / noisy-count results are bounded
to the queried API surfaces and cannot prove absence. Stage 4 may still fire
the duplicate abort if a mechanised FourState DFT/scan-chain X persistence
theorem is found.

## Prior-art table

| Source | What it proves/shows | FourState DFT scan-chain / scan-enable X persistence + LatencyRefines? | URL / DOI |
|---|---|---|---|
| Baranowski, Kochte, Wunderlich, ITC 2012, *Modeling, verification and pattern generation for reconfigurable scan networks* | 2-state model checking / access-pattern generation for IEEE 1687/IJTAG reconfigurable scan networks | No — 2-state RSN model checking; no FourState `.x` scan-enable taint, shift X-bleed, sticky persistence or `LatencyRefines` | https://doi.org/10.1109/test.2012.6401555 (Stage 1 verified; Stage 2 Crossref 429) |
| Baranowski, Kochte, Wunderlich, ACM TODAES 2015, *Reconfigurable Scan Networks: Modeling, Verification, and Optimal Pattern Generation* | 2-state RSN modeling, verification and optimal access sequences | No — 2-state RSN; no FourState scan mux known→.x or refinement obstruction | https://doi.org/10.1145/2699863 (Stage 1 verified; Stage 2 Crossref 429) |
| Baranowski 2014, *Reconfigurable scan networks: formal verification, access optimization, and protection* (PhD thesis) | RSN formal verification, access optimization, security/protection | No — 2-state RSN verification; no Lean FourState scan-chain X persistence theorem | https://doi.org/10.18419/opus-3246 (OpenAlex verified Stage 1) |
| Kochte et al., ETS 2016, *Formal verification of secure reconfigurable scan network infrastructure* | 2-state safety/security properties of reconfigurable scan infrastructure | No — 2-state security verification; no FourState `.x` persistence / `LatencyRefines` | https://doi.org/10.1109/ets.2016.7519290 (Crossref 200 re-confirmed 2026-12-16) |
| Ghani Zadegan et al., ATS 2014, *Design, Verification, and Application of IEEE 1687* | IEEE 1687 design/verification methodology and applications | No — 2-state standard-compliant RSN; no FourState X carrier or kernel theorem | https://doi.org/10.1109/ats.2014.28 (Stage 1 verified; Stage 2 Crossref 429) |
| Roy & Parekhji, VLSID 2007, *Modeling Techniques for Formal Verification of BIST Controllers and Their Integration into SOC Designs* | Symbolic model checking and abstraction of BIST controllers / scan chain / LFSR | No — 2-state BIST property verification; no FourState scan-enable `.x` taint or persistence | https://doi.org/10.1109/vlsid.2007.112 (Stage 1 verified; Stage 2 Crossref 429) |
| Kochte 2014, *Boolean reasoning for digital circuits in presence of unknown values: application to test automation* | Boolean reasoning with X values for test automation / ATPG / diagnosis | No — ATPG/EDA Boolean reasoning; no Lean FourState scan-chain FSM persistence or `LatencyRefines` | https://doi.org/10.18419/opus-3325 (OpenAlex verified Stage 1; Crossref 404) |
| Chang, Liu, Browy, ISQED 2014, *Automated methods for eliminating X bugs* | Simulation X-bug elimination / X-optimism-X-pessimism detection | No — EDA simulation method; no kernel-checked DFT scan-chain persistence theorem | https://doi.org/10.1109/isqed.2014.6783381 (Crossref 200 re-confirmed 2026-12-16) |
| ICMRA 2015, *Eliminate the X-Optimization during RTL Verification* | EDA technique for X-optimization in RTL verification | No — tool methodology; no Lean FourState DFT model | https://doi.org/10.2991/icmra-15.2015.75 (Stage 1 verified) |
| Sinanoglu & Almukhaizim, TVLSI 2009, *X-Align: Improving the Scan Cell Observability of Response Compactors* | Scan response compactor architecture optimizing observability of scan cells under X | No — hardware compaction architecture; no FourState scan-enable taint / persistence / refinement theorem | https://doi.org/10.1109/tvlsi.2008.2004589 (Stage 1 verified; Stage 2 Crossref 429) |
| Rabenalt et al., TCAD 2012, *Highly Efficient Test Response Compaction Using a Hierarchical X-Masking Technique* | Hierarchical X-masking compaction architecture | No — silicon test-compaction method; no formal FourState scan-chain X persistence or Lean theorem | https://doi.org/10.1109/tcad.2011.2181847 (Stage 1 verified; Stage 2 Crossref 429) |
| Shantagiri & Kapur, JETTA 2018, *Handling Unknown with Blend of Scan and Scan Compression* | Scan/scan-compression hybrid handling of unknown response values | No — DFT test method; no kernel-checked persistence or `LatencyRefines` obstruction | https://doi.org/10.1007/s10836-018-5717-x (Stage 1 verified; Stage 2 Crossref 429) |
| TVLSI 2021, *X-Tolerant Compactor maXpress for In-System Test Applications With Observation Scan* | In-system-test X-tolerant compactor with observation scan | No — DFT hardware architecture; no formal FourState scan-chain X model or Lean theorem | https://doi.org/10.1109/tvlsi.2021.3092421 (Stage 1 verified; Stage 2 Crossref 429) |
| DFT 2012, *Using partial masking in X-chains to increase output compaction for an X-canceling MISR* | Partial masking in X-chains for MISR compaction | No — DFT compaction method; no FourState scan-enable/chain persistence theorem | https://doi.org/10.1109/dft.2012.6378193 (OpenAlex verified Stage 1) |
| Chen et al., OOPSLA 2023, *The Essence of Verilog: A Tractable and Tested Operational Semantics for Verilog* | Four-state operational semantics for Verilog | No — executable 4-value semantics; no DFT scan FSM / mode-data state separation / in-kernel `LatencyRefines` | https://doi.org/10.1145/3622805 (Crossref 200 re-confirmed 2026-12-16) |
| arXiv:2012.02791, *A Unified Model for Gate Level Propagation Analysis* | Unified gate-level X / fault / IFT propagation model | No — gate-level propagation analysis; no Lean 4 DFT scan-chain FSM | https://arxiv.org/abs/2012.02791 (abs verified Stage 1) |
| arXiv:2611.36723 (v2 2026-12-06), *Power-Aware Simulation and Formal Equivalence for Unmodified SystemC and SystemVerilog RTL* | Four-state X/Z simulation + Btor2/SystemVerilog equivalence, power-domain focus | No — C++/Btor2 power-aware RTL tool; no Lean FourState DFT scan-enable/chain persistence theorem | https://arxiv.org/abs/2611.36723 (abs verified Stage 1) |
| arXiv:2612.18767, *Axilicon: Lean 4 Framework for Multi-Level Hardware Verification* | Lean 4 framework for Yosys netlist modeling; undefined values as free inputs; metastability old/new mixture; dual-clock FIFO / AXI4-Lite crossbar | No — persistent FourState scan-enable mode vs chain data separation, unknown-select known→`.x` taint, shift X-bleed and stateful persistence are not its claims | https://arxiv.org/abs/2612.18767 (abs verified Stage 1) |
| arXiv:2612.05355, *LeanHardware*; arXiv:2607.16855, *Rtl2lean*; arXiv:2607.27259, *CircuitProver*; arXiv:2612.05161, *InFormal* | Lean 4 hardware verification frameworks / RTL-to-Lean / proving / 4-state semantics | No — generic frameworks or generated-model theorems; no DFT scan-boundary FourState persistence theorem | https://arxiv.org/abs/2612.05355 , https://arxiv.org/abs/2607.16855 , https://arxiv.org/abs/2607.27259 , https://arxiv.org/abs/2612.05161 (abs verified Stage 1) |
| `thomasnormal/svgolf` (`tests/seq_counter/negative/Refute.lean`; arbiter fixture) | Lean 4 hardware tasks and negative refutations (x-optimism / never-reset power-up) | No — 2-state Bool counter/arbiter fixtures; no FourState DFT scan chain / scan-enable X persistence | https://github.com/thomasnormal/svgolf (Stage 1 authenticated content check) |
| `thomasnormal/proglib` (`LeanModels/Sv/Basic.lean`); `zhanghongce/verilog-diff`; `jeffadickson/CDCForge`; `hkust-zhiyao/LeanHardware` | Lean 4 4-state SV core / tool divergence / Bool BitVec CDC / hardware framework | No — expression/tool/framework level; no DFT scan-chain persistence or scan-enable taint theorem | github.com repositories (Stage 1 auth repo scans / content check) |
| Friedrichs, Fugger, Lenzen, IEEE TC 2018, *Metastability-Containing Circuits* | Time/value-discrete metastability-containing circuits model | No — circuit theory for metastability; no Lean `LatencyRefines` DFT scan FSM | https://doi.org/10.1109/tc.2018.2808185 (Stage 1 verified; Stage 2 Crossref 429) |
| Own #14/#53/#67/#73/#85/#87/#89/#90/#95 and own 2-state protocol/RTL (#7/#50/#56/#58/#66/#71/arbiter) | Frozen `FourState` / `mux4` / `XStateW` / `xTopObs` / `xFreeStreamSpec` / `LatencyRefines`; reset-sticky (#85), SRAM collision (#87), uninit SRAM (#89), power retention (#90), bus arbiter/backpressure (#95), 2-state protocol/RTL | Reusable substrate only. None has a DFT scan-enable/scan-chain FSM with registered mode `seQ` vs `chain` separation, unknown-select `mux4` known→`.x` taint, scan-shift X-bleed, and witness-stream persistence; own reset/SRAM/power/bus tasks are different state machines. | local `SilicaMine/Spec/*`, `SilicaMine/Protocol/*` |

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
engineering). Not DUPLICATE: no mechanised Lean FourState DFT / scan-chain /
scan-enable model with independent registered scan-enable mode and chain data,
unknown-select known→`.x` taint, shift-chain X-bleed, forall-input multi-cycle
persistence, and a sub-unity `LatencyRefines` obstruction was found in the
queried scope (bounded negative evidence above). No `verified-novel-candidate`
/ mathematical novelty is claimed.

**Public claim (one sentence).** In a new module only, a DFT scan-boundary
finite-state machine over frozen `XStateW W` separates the registered
scan-enable mode state `seQ` from the scan-chain data registers `chain`; an
unknown registered scan-enable selection generates a known→`.x` taint through
frozen `mux4`, scan shift mode `.one` bleeds `.x` along the chain into the
next known cell, known scan-enable updates the mode independently while
already-`.x` chain data persists, every chain-cell `.x` persists for every
input stream and cycle count (`∀ inp t k`), and the explicit witness stream
`dftXSelectStream j` (all functional/scan-in data known; only the cycle-0
scan-enable boundary sample `.x`) blocks every sub-unity `LatencyRefines`
claim against the frozen transported X-free ideal with observation gap
exactly 1.

**Frozen new definitions (new module only, importing `XStickyLatency`).**
- `DftInput W := { scanEn : FourState, sin : FourState, din : Fin W → FourState }`.
- `DftState W := { seQ : FourState, chain : XStateW W }` — two independent
  state-variable groups: registered scan-enable mode vs scan-chain data.
- `dftShiftSource W s i j`: cell 0 takes `i.sin`; cell `j > 0` takes
  `(s.chain (j - 1)).reg` (directional shift coupling).
- `dftStep W s i`: `seQ := i.scanEn`; for each cell `j`, hold `.x` if the
  current register is `.x` (flags false), else
  `reg := mux4 s.seQ (dftShiftSource W s i j) (i.din j)` (flags false).
  Deliberately NOT frozen absorbing `xStep`: frozen `xStep` never generates
  `.x` from known register/input.
- `dftInit W`: `seQ = .zero`, all chain cells known `.zero`.
- `dftCircuit W : SeqCircuit (DftState W) (DftInput W) (XStateW W)` with
  `out s := s.chain`.
- `dftToSkidInput` and definitional transport `dftFreeStreamSpec j d`
  (transports frozen `xFreeStreamSpec` along `dftToSkidInput`; proved by
  `rfl` as `dftFreeStreamSpec_apply`; never a redefinition/weakening).
- `dftXSelectStream j`: explicit witness stream (cycle 0 `scanEn=.x`,
  `sin=.zero`, all `din=.zero`; cycle 1 `scanEn=.zero`, `sin=.zero`,
  `din j=.one`, other `din=.zero`; cycles ≥ 2 `scanEn=.zero`, `sin=.zero`,
  all `din=.zero`; all functional/scan-in data known, only the cycle-0
  boundary scan-enable sample `.x`).
- Reuses frozen `FourState`, `mux4`, `SkidInput4`, `XState`, `xStep`,
  `xDet`, `XStateW`, `SkidInput4W`, `xStepW`, `xTopObs`, `xFreeStreamSpec`,
  `xTopObs_reg_x_eq_one`, `SeqCircuit` / `run` / `eval`, `LatencyRefines`,
  `StreamSpec` verbatim by import; never redefines them.

**First lemma (Stage 0/1 seed name mapping).** Seed
`dft_x_sticky_persistence` is frozen verbatim as the forall-input multi-cycle
theorem (`∀ inp t k j`). The new-transition leaf is
`dft_x_scan_enable_taint` (plus shift-bleed leaf
`dft_x_shift_bleeds_next_cell`); state separation is `dft_x_mode_separation`
(plus `dft_functional_mode_samples_din`); supporting standalone theorems
freeze unbounded persistence, witness persistence, ideal-spec companion,
definitional spec transport, and a `W = 2` non-vacuity witness; the headline
is `dftScan_blocks_latencyRefines`.

## Falsifiers (何が分かれば「新規でない / KILL」か)

- **F1 (mandatory kill / re-skin falsifier):** if the headline proof collapses
  to one-step unfolding / pointwise frozen `xStepW` re-application /
  re-instantiation of #73 `xSticky_blocks_latencyRefines` or a
  #85/#87/#89/#90/#95 rename because the DFT FSM, state separation and
  known→`.x` transitions do not contribute, **or** fewer than two of
  {`dft_x_mode_separation` mode/chain state separation,
  `dft_x_scan_enable_taint` new unknown-select known→`.x` leaf,
  `dft_x_shift_bleeds_next_cell` shift X-bleed leaf,
  `dft_x_sticky_persistence` forall-input multi-cycle persistence} survive as
  standalone theorems → KILL the task and demote it to a note.
- **F2 (vacuity witness):** the `W = 2` witness `dft_x_nonvacuous` must
  instantiate: on `dftXSelectStream 0`, cycle 2 target chain 0 is `.x`
  (synthesized from known `din 0 = .one` and known zero shift source under
  unknown registered mode `.x`), clean neighbour chain 1 remains `.zero`,
  registered `seQ = .zero`, ideal observation 0, circuit top observations 1 at
  cell 0 and 0 at cell 1. Absence of any such witness → KILL.
- **F3 (scope / frozen boundary):** if Stage 3 needs to edit any off-limits
  file, redefine `xTopObs` / `xFreeStreamSpec` / `dftFreeStreamSpec` as a
  non-definitional weakening, add a new pin/cost API/external tool, or claim
  full Verilog X semantics (Z strength/multiple drivers/delay/scheduling),
  scan ATPG/pattern generation/compaction, resolution-after-window,
  fairness/liveness, or electrical/analog DFT timing/MTBF → stop and escalate
  (KILL/blocked).
- **DUPLICATE abort:** if any live re-check finds a mechanised (Lean or
  comparable kernel-checked) FourState DFT / scan-chain / scan-enable X
  persistence theorem → abort as DUPLICATE. Stage 2 live re-check 2026-12-16
  found none in the queried scope (bounded negative evidence).

## Kill criterion (seed kill made concrete)

1. 1-step unfolding / pointwise re-application, with no independent
   persistence / state-separation / latency conclusions (seed's explicit
   kill) → Stage 1/2 KILL.
2. Two or more independent state variables (`seQ` vs `chain`, target vs
   neighbour cell) do not yield independent separation theorems, or normal /
   scan / unknown mode transitions are indistinguishable → KILL.
3. No DFT-specific known→`.x` transition (unknown scan-enable `mux4` taint,
   scan-shift X-bleed), and only frozen `xStep` / init `.x` is carried around
   (#73/#85 re-skin) → KILL.
4. Multi-cycle persistence (`∀ k` or `∀ B ∃ k`) or input quantification
   (`∀ inp` or explicit `∃ witness`) is missing, or no `W = 2` non-vacuous
   witness exists → KILL.
5. Frozen file edit, new pin/cost API, redefinition of `LatencyRefines` /
   `xTopObs` / `xFreeStreamSpec`, or a proof that needs
   resolution-after-window / MTBF / electrical DFT timing physics → blocked /
   escalate.
6. Live API re-check finds the exact mechanised FourState DFT/scan-chain X
   theorem → DUPLICATE abort.

## Boundary against neighbouring tasks

- **#85 `xResetSticky`**: reset-origin `.x` in a single register; no
  registered scan-enable mode or scan-chain shift coupling.
- **#87 `XSramCollision`**: same-address SRAM R/W collision taints array cell;
  no DFT scan-enable / chain shift FSM.
- **#89 `XSramUninit`**: uninitialized SRAM array cleared by sparse write;
  opposite direction / array model, no scan boundary.
- **#90 `XPowerRetention`**: power mode save→off→restore FSM; taint at
  power-off with retention shadow; no scan-enable mode vs chain separation.
- **#95 `x-bus-arbiter`** (concurrent Stage 3 in its own worktree/branch):
  bus arbitration/backpressure with request-latch vs in-flight grant and
  withdrawal taint; this task is DFT scan-enable/scan-chain with shift bleed
  and observation boundary; no bus/FIFO machinery.
- **#73 `XStickyLatency`**: reset-free input-injection witness
  (`xInjectStream`) into a single register; this task uses a single boundary
  scan-enable `.x` sample to latch an unknown mode and then generate the cell
  `.x` at cycle 2 via `mux4`, with a multi-cell chain FSM.
- **Own 2-state protocol/RTL (#7/#50/#56/#58/#66/#71 arbiter/FIFO/CDC)**:
  two-state liveness/backpressure/CDC models; no FourState DFT scan-chain X
  persistence.
- **DFT/EDA prior art (RSN/BIST/compactor/masking/Kochte)**: 2-state model
  checking or silicon DFT architecture/methods; no kernel-checked FourState
  scan-enable taint, shift X-bleed, forall-input persistence, or
  `LatencyRefines` obstruction.

## Evidence caveats

Negative evidence is **bounded**: authenticated `gh api` code searches over
the queried scopes, live arXiv/OpenAlex/Crossref re-checks, plus local
`mine_map --external`. Zero-hit / noisy-count results are not a completeness
proof. Stage 2 Crossref rate-limited eight DOIs (HTTP 429); these are recorded
as UNVERIFIED at Stage 2, relying on Stage 1's broader verified queries for
the full prior-art table. OpenAlex total counts are broad/noisy due to "DFT"
ambiguity with density-functional theory. The claim is scoped to: no
mechanised Lean FourState DFT scan-chain / scan-enable X persistence +
`LatencyRefines` theorem in the queried scope, and no such theorem in frozen
SilicaMine.

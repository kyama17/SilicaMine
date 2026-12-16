# G0 novelty — issue #99 `x-clock-gate` (ICG / gated-clock / glitch boundary × X)

Date: 2026-12-16. Stage 2 (novelty gate G0). Classification:
**REFORMALIZATION** (artifact / library extension; no mathematical novelty
claimed). Not DUPLICATE in the queried scope. Stage 0 + Stage 1 record:
issue #99 body and its Stage 1 survey comment (read in full). Stage 1 verdict:
PASS to G0 as a `REFORMALIZATION / artifact-extension` candidate A1
`x-clock-gate` (ICG / gated-clock / glitch boundary × X); no backup candidate
adopted. This document freezes A1 in `contract.json` / `blueprint.md` /
`sketches/Skeleton.lean` (G2 typecheck exit 0, `sorry` warnings only;
feasibility probe `/tmp/opencode/clock-probe/ClockProbe.lean` exit 0 with all
fifteen frozen statements closed, not committed).

The seed's warning is respected: A1 is **not** a pointwise frozen `xStepW`
wrapper, **not** a one-step `Function.update` unfolding re-skin, **not** the
#87 Stage 0 unadopted 1-step "ICG enable `.x` × group separation" backup, and
**not** a #85/#90/#95/#96 rename. The candidate freezes a genuine ICG /
gated-clock boundary FSM with independent state-variable groups: the
level-sensitive enable latch `enQ : FourState`, the previous gated-clock level
`clkQ : FourState` (edge/glitch history), and the gated-domain data registers
`data : XStateW W`. It has transparency / hold / unknown-phase latch
branches, an `and4` gated clock, edge/glitch classification from `clkQ`,
frozen-`xStep` capture on a rising edge, and an old/new `mux4` merge on
unknown/glitch capture that taints only differing lanes known→`.x` (a
transition absent from frozen absorbing `xStep`). Low-phase unknown enable is
masked by `and4 .zero .x = .zero` without over-tainting, high phase holds the
latch, known latch clear leaves already-`.x` data `.x`, and a `W = 2`
non-vacuity witness exists. On the explicit witness stream `clockXStream j`
(all `din` known; only the cycle-0 low-phase enable sample is `.x`, which
causes an unknown gated clock in cycle 1) the frozen transported X-free ideal
observes 0 at cycle 3 while the circuit observes 1 at `3 + l`, blocking every
sub-unity `LatencyRefines` claim with observation gap exactly 1.

## Query log

### Stage 1 record (from issue #99 survey comment, 2026-12-16)

Authenticated `gh api search/code`, arXiv API, OpenAlex, Crossref and
`mine_map.py --external` were run in Stage 1. Key Stage 1 results:

- `gh api search/code` (authenticated): `FourState "clock gating"
  language:Lean` = 0; `FourState glitch language:Lean` = 0; `"integrated clock
  gating" language:Lean` = 0; `X-propagation clock language:Lean` = 0;
  `"clock domain" FourState language:Lean` = 0; `FourState clock
  language:Lean` = 2 (`thomasnormal/svgolf` add/seq_counter x-optimism /
  never-reset fixtures, content-checked, no clock gating); `clock gating
  language:Lean` = 222 (top hits math/organoid/LeanHardware Syntax noise;
  no hardware clock-gating theorem); `"clock gate" language:Lean` = 25
  (TCP/metronome/CSD/Shor/MoE noise); `"clock gating" X language:Lean` = 6
  (`hkust-zhiyao/LeanHardware :: .../Syntax.lean` + unrelated repos);
  `glitch clock language:Lean` = 32 (top: `cslib-community/cslib-frontier ::
  .../GlitchCone.lean`, `emberian/obend ::
  lean/Obend/Hardware/GlitchAndTempestSafe.lean`,
  `facebookresearch/atlas-lean :: .../ContaminationDelay.lean`,
  `Blobicue/thermo_sim`); `"multi-clock" language:Lean` = 6 (`google/anneal`,
  `lambdaclass/lambda-hdl :: LambdaHDL/Core/Type.lean`,
  `hkust-zhiyao/LeanHardware :: .../Syntax.lean`, `Blobicue/thermo_sim`,
  `jeffadickson/CDCForge :: lean/CDCForge/Transition.lean`);
  `"clock glitch" formal verification language:Lean` = 1
  (`Blobicue/thermo_sim` noise); `FourState latch language:Lean` = 1
  (`lonaparte/powerlib-personal :: powerlib.lean`); `"gated clock"
  language:Lean` = 7; `"clock gating" hardware language:Lean` = 4;
  `"X propagation" "clock" language:Lean` = 1 (`google-deepmind/formal-papers-2021`
  SpikePaths noise). Repo scans: `repo:hkust-zhiyao/LeanHardware "clock
  gating"` = 2 (Syntax.lean and spec text), `repo:hkust-zhiyao/LeanHardware
  FourState` = 55 (encoding/tooling), `repo:hkust-zhiyao/LeanHardware
  "multi-clock"` = 7 (`clockNet` syntax/co-sim), `repo:jeffadickson/CDCForge
  FourState` = 0, `repo:cslib-community/cslib-frontier glitch clock` = 5
  (GlitchCone/DualRail/Netlist). Content checks found no kernel-checked Lean
  FourState ICG clock-gating persistence theorem.
- arXiv API (HTTP 200; Stage 1 22+ queries, mostly 0):
  0-hit queries included `all:"integrated clock gating" AND all:"formal"`,
  `all:"clock gate" AND all:"X" AND all:"simulation"`,
  `all:"four-valued" AND all:"clock"`, `all:"four-state" AND all:"clock
  gating"`, `all:"glitch" AND all:"clock gating" AND all:"formal"`,
  `all:"multi-clock" AND all:"formal verification"`, `all:"X-propagation" AND
  all:"clock"`, `all:"X-optimism" AND all:"clock"`, `all:"clock glitch" AND
  all:"formal"`, `all:"Lean 4" AND all:"clock gating"`, `all:"four-state" AND
  all:"hardware" AND all:"Lean"`, `all:"three-valued" AND all:"clock gating"`,
  `all:"3-valued" AND all:"clock gating"`, `all:"clock gating" AND
  all:"unknown"`, `all:"clock gating" AND all:"glitch"`, `all:"gated clock"
  AND all:"formal"`, `all:"four-valued" AND all:"latch"`, `all:"X propagation"
  AND all:"gated clock"`, `all:"unknown values" AND all:"clock gating"`,
  `all:"glitch-free clock" AND all:"formal"`, `all:"gated clock" AND
  all:"Lean"`, `ti:"Verification and Synthesis of Clock-Gated Circuits"`.
  Non-zero: `all:"clock gating" AND all:"formal verification"` = 2
  (arXiv:1110.4675 iterative low-power x86 multiplier; arXiv:2507.14471
  Timetide distributed logically synchronous; no clock-gating X theorem);
  `all:"clock gating" AND all:"equivalence"` = 3 (arXiv:2611.29461 LLM
  Verilog clock-gating refinement; arXiv:2608.30954 MSP430 clock-gating
  insertion / gate-level simulation caveat; arXiv:2010.15991 reversible
  fluxon logic); `all:"clock gating" AND all:"X"` = 3 (X-HEEP / photon readout
  / clock-network design-intent recovery; unrelated); `all:"clock gating" AND
  all:"Lean"` = 1 (arXiv:2107.07983 S2TA CNN accelerator; unrelated);
  `all:"clock gating" AND all:"latch"` = 3 (LOCO latch / 2608.30954 /
  single-phase clocking flow). Direct abs pages fetched: arXiv:2612.15219,
  2012.02791, 2607.16855, 2607.27259, 2612.05161, 2611.36723, 2612.18767,
  2612.05355, 2608.30954.
- OpenAlex API (HTTP 200): broad noisy counts (`clock gating formal
  verification` 43210, `X propagation clock gating simulation` 36372,
  `four-state Verilog clock gating formal` 3134, `multi-clock formal
  verification hardware` 44584, `X-optimism clock gating` 3538, `lean 4
  hardware clock gating verification` 2636, etc.); individual DOI
  metadata/abstract resolution confirmed the clock-gating verification,
  glitch-free ICG, CDC, glitch-propagation and 4-state semantics works in the
  table below.
- Crossref: batch `query.bibliographic` all hit HTTP 429; individual DOI
  lookup confirmed `10.1109/tcad.2018.2808231` and
  `10.3850/9783981537079_0405` (HTTP 200), others 429 and supplemented with
  OpenAlex metadata/abstract.
- Local `mine_map.py check --external`: `clock_x_sticky_persistence` =
  SIMILAR_EXISTS (12, only own #85 `spec_x_reset_sticky` and #90
  `spec_x_power_retention`); `ICG integrated clock gating glitch X four-state
  formal verification` = SIMILAR_EXISTS (12, own X substrate only);
  `multi-clock glitch clock gate X persistence refinement` =
  SIMILAR_EXISTS (12, own X substrate only); `gated clock unknown X latch
  taint latency` = SIMILAR_EXISTS (12, own `proto_cdc_latency` #7 and
  `x_sram_collision` #87 only). No ALREADY_MINED / IN_PROGRESS.
- Local `SilicaMine/` / `rtl/` grep: no ICG / clock-gating / glitch model.

### Stage 2 live re-spot-check (2026-12-16, this agent)

- `python3 scripts/mine_map.py check --external` (live re-run):
  - `clock_x_sticky_persistence` = **SIMILAR_EXISTS (12)**; only own
    `spec_x_reset_sticky` and `spec_x_power_retention`.
  - `ICG integrated clock gating glitch X four-state formal verification` =
    **SIMILAR_EXISTS (12)**; own X substrate (`spec_xfree_refinement`,
    `spec_xoptimism_check`, `spec_x_sticky_latency`, `spec_x_reset_sticky`,
    `spec_x_sram_collision`, `spec_x_sram_uninit`, `spec_x_power_retention`)
    only.
  - `gated clock unknown X latch taint latency` = **SIMILAR_EXISTS (12)**;
    only own `proto_cdc_latency` (#7) and `spec_x_sram_collision` (#87).
  No new conflicts; no ALREADY_MINED / IN_PROGRESS.
- Authenticated `gh api search/code` (live re-query via local authenticated
  `gh` CLI; top hits match Stage 1 families):
  - `FourState "clock gating" language:Lean` = **0**
  - `FourState glitch language:Lean` = **0**
  - `"integrated clock gating" language:Lean` = **0**
  - `"clock gating" X language:Lean` = **6** (`hkust-zhiyao/LeanHardware ::
    method/stage2/framework/LeanRTL/Core/Syntax.lean` plus unrelated
    rebac/haptics noise)
  - `glitch clock language:Lean` = **32** (`cslib-frontier GlitchCone.lean`,
    `obend GlitchAndTempestSafe.lean`, `atlas-lean ContaminationDelay.lean`,
    noise)
  - `"multi-clock" language:Lean` = **6** (`google/anneal`, `lambda-hdl
    Core/Type.lean`, `LeanHardware Syntax.lean`, noise)
  - `FourState clock language:Lean` = **2** (`thomasnormal/svgolf`
    add/seq_counter negative fixtures; Stage 1 content-checked, no clock
    gating)
  - `"gated clock" language:Lean` = **7** (metronome/csd-lean4 noise +
    `LeanHardware Syntax.lean`)
- arXiv API HTTP 200 (five queries, 2026-12-16):
  - `all:"integrated clock gating" AND all:"formal"` = **0**
  - `all:"four-valued" AND all:"clock"` = **0**
  - `all:"clock gating" AND all:"unknown"` = **0**
  - `all:"X propagation" AND all:"gated clock"` = **0**
  - `all:"clock gating" AND all:"Lean"` = **1** (arXiv:2107.07983 S2TA CNN
    accelerator; unrelated)
- OpenAlex API HTTP 200 (broad noisy counts; top hits inspected):
  - `clock gating formal verification X propagation` count **12839**; top:
    *Verification and Synthesis of Clock-Gated Circuits* (TCAD 2018) and
    *Conclusive formal verification of clock domain crossing properties*
    (thesis 2018) — no Lean FourState clock-gate persistence theorem.
  - `integrated clock gating latch glitch four-state simulation` count
    **1091**; top: improved low-power synchronous counter with ICG/power
    gating (2026) and synchronous clock-glitch security effects (2025) — no
    kernel-checked ICG FSM theorem.
  - `Lean 4 hardware clock gating verification` count **2636**; top:
    *Axilicon* arXiv:2612.18767 and a Zenodo Q27 Lean safety-proof artifact
    — generic framework/other domain, no FourState ICG clock-gate theorem.
- Crossref individual DOI re-resolution 2026-12-16 (HTTP 200 confirmed):
  - `10.1109/tcad.2018.2808231` = *Verification and Synthesis of Clock-Gated
    Circuits*
  - `10.1109/iscas.2019.8702507` = *A Novel Glitch-Free Integrated Clock
    Gating Cell for High Reliability*
  - `10.1145/3622805` = *The Essence of Verilog: A Tractable and Tested
    Operational Semantics for Verilog*
  Other Stage 1 DOIs not requeued; Stage 1 batch bibliographic queries were
  HTTP 429 and resolved via individual lookup/OpenAlex.

Bounded negative evidence caveat: zero-hit / noisy-count results are bounded
to the queried API surfaces and cannot prove absence. Stage 4 may still fire
the duplicate abort if a mechanised FourState ICG/gated-clock/glitch X
persistence + `LatencyRefines` theorem is found.

## Prior-art table

| Source | What it proves/shows | FourState ICG clock-gate / unknown-gclk merge persistence + LatencyRefines? | URL / DOI |
|---|---|---|---|
| IEEE TCAD 2018, *Verification and Synthesis of Clock-Gated Circuits* | Dependency-graph LTL/PLTL legal clock-gating conditions, monitors and sequential equivalence checking | No — 2-state formal properties; no FourState latch-phase `.x`, unknown gated-clock merge, multi-cycle `.x` persistence or `LatencyRefines` | https://doi.org/10.1109/tcad.2018.2808231 (Crossref 200 live re-confirmed 2026-12-16) |
| HLVDT 2009, *MCBCG: Model Checking Based Sequential Clock-Gating*; 2011 chapter *Model-Checking to Exploit Sequential Clock-Gating* | Model checking / equivalence checking for sequential clock-gating opportunities | No — 2-state clock-gating discovery; no FourState `.x` clock-boundary FSM or latency obstruction | https://doi.org/10.1109/hldvt.2009.5340181 ; https://doi.org/10.1007/978-1-4614-0872-7_11 |
| ISCAS 2019, *A Novel Glitch-Free Integrated Clock Gating Cell for High Reliability* | 45nm CMOS glitch-free ICG cell proposal robust to enable-during-clock-transition glitches | No — transistor/cell hardware proposal; no mechanised FourState clock-gating FSM or `LatencyRefines` | https://doi.org/10.1109/iscas.2019.8702507 (Crossref 200 live re-confirmed 2026-12-16) |
| arXiv:2608.30954 (2026), *Clock-Gating Insertion Strategies on an Open-Source MSP430 Core: A Reproducible PPA Study and a Gate-Level Simulation Caveat* | Measures behavioral latch-based RTL clock gating passing ideal RTL simulation while gate-level gated multiplier misses capture / reads zero | No — empirical PPA/simulation caveat and background motivation; no Lean/FourState proof | https://arxiv.org/abs/2608.30954 (Stage 1 abs verified) |
| MTV 2011, *Achieving Glitch-Free Clock Domain Crossing Signals Using Formal Verification, Static Timing Analysis, and Sequential Equivalence Checking* | EDA formal + STA + SEC detection of CDC glitch hazards | No — 2-state tool method for CDC glitches; no FourState ICG latch/edge merge theorem | https://doi.org/10.1109/mtv.2011.10 |
| DATE 2016, *Formal Verification of Clock Domain Crossing using Gate-level Models of Metastable Flip-Flops* | Gate-level metastability model substitution for cycle-based CDC simulation verification | No — 2-state/timing model tool verification; no FourState clock-gate data-merge persistence theorem | https://doi.org/10.3850/9783981537079_0405 (Crossref 200 Stage 1) |
| ASP-DAC 2009 / HLVDT 2016 / 2017 chapter / 2018 thesis, CDC formal verification meta-model and conclusive CDC properties | Automatic CDC assertion generation, synchronizer meta-model, conclusive CDC formal verification | No — 2-state timing-model formal methods; no FourState `.x` clock-gating state FSM + `LatencyRefines` | https://doi.org/10.1109/aspdac.2009.4796554 ; https://doi.org/10.1109/hldvt.2016.7748267 ; https://doi.org/10.1007/978-3-319-67104-8_6 ; https://doi.org/10.70675/7c2838f7z2fbz4z4d99zaa3ez18e5e32e04db |
| LNCS 2024, *Characterizing and Modeling Synchronous Clock-Glitch Fault Injection* | Characterisation/modelling of synchronous clock-glitch fault injection | No — fault-injection modelling; no Lean FourState RTL clock-gating FSM or persistence theorem | https://doi.org/10.1007/978-3-031-57543-3_1 |
| IEEE TC 2015, *Unfaithful Glitch Propagation in Existing Binary Circuit Models* | Shows continuous-time binary delay models pulse-width/short-pulse glitch issues | No — binary delay-model theory; scope-boundary evidence for excluding pulse-width/delay physics; no FourState clock-gating persistence | https://doi.org/10.1109/tc.2015.2435791 |
| OOPSLA 2023, *The Essence of Verilog: A Tractable and Tested Operational Semantics for Verilog*; PACMPL 2025, *The Simulation Semantics of Synthesisable Verilog* | Four-state operational / simulation semantics for Verilog | No — expression/execution semantics; no ICG transparency/hold FSM with sticky `.x` persistence and `LatencyRefines` obstruction | https://doi.org/10.1145/3622805 (Crossref 200 live re-confirmed 2026-12-16) ; https://doi.org/10.1145/3720484 |
| arXiv:2012.02791, *A Unified Model for Gate Level Propagation Analysis* | Unified gate-level X/fault/IFT propagation model | No — gate-level propagation analysis; no Lean 4 ICG FSM theorem | https://arxiv.org/abs/2012.02791 (Stage 1 abs verified) |
| arXiv:2612.18767 *Axilicon*; arXiv:2612.05355 *LeanHardware*; arXiv:2607.16855 *Rtl2lean*; arXiv:2607.27259 *CircuitProver*; arXiv:2612.05161 *InFormal*; arXiv:2611.36723 *Power-Aware Simulation and Formal Equivalence for Unmodified SystemC and SystemVerilog RTL* | Lean 4 hardware frameworks / RTL-to-Lean / proving / 4-state semantics; Axilicon undefined free inputs and metastability old/new mix; systemc-lp power-aware four-state equivalence | No — generic frameworks / generated-model / power-aware equivalence; no persistent FourState ICG latch transparency-hold vs unknown gated-clock merge and `LatencyRefines` obstruction | arXiv abs pages (Stage 1 verified) |
| `hkust-zhiyao/LeanHardware` `method/stage2/framework/LeanRTL/Core/Syntax.lean` | Lean 4 hardware syntax with `clockNet`, multi-clock / gated-clock (`.and pclk (not clk_gate_en)`) and glitch-free mux syntax + co-sim | No — syntax/co-sim only; `clockNet` regs excluded from single-clock inference; no FourState clock-gating X persistence theorem (repo `FourState` hits are encoding/tooling) | https://github.com/hkust-zhiyao/LeanHardware (Stage 1/2 authenticated content check / query hits) |
| `cslib-community/cslib-frontier` `GlitchCone.lean`; `emberian/obend` `GlitchAndTempestSafe.lean`; `jeffadickson/CDCForge` `Transition.lean`; `lambdaclass/lambda-hdl` `Core/Type.lean`; `thomasnormal/svgolf` fixtures | Glitch conic netlist probe; voltage/clock glitch fault-injection CPU security; Bool/BitVec multi-clock transition; `ClockDomain` metadata; x-optimism/never-reset fixtures | No — none owns FourState ICG latch/gated-clock `.x` persistence + merge + `LatencyRefines` (CDCForge repo `FourState` = 0; svgolf add/seq_counter fixtures content-checked) | github.com repositories (Stage 1/2 query hits; Stage 1 content checks) |
| 1999 symbolic synthesis of clock-gating logic, DOI `10.1145/323480.323482` | Symbolic synthesis of clock-gating logic (related low-power synthesis work) | No — synthesis method; no formal FourState X model or refinement theorem | https://doi.org/10.1145/323480.323482 |
| Own #14/#53/#67/#73/#85/#87/#89/#90/#95/#96 and own 2-state protocol/RTL (#7/#50/#56/#58/#66/#71/arbiter/CdcFifo/CdcLatency) | Frozen `FourState` / `and4` / `mux4` / `XStateW` / `xStep` / `xTopObs` / `xFreeStreamSpec` / `LatencyRefines`; reset-sticky (#85), SRAM collision (#87), uninit SRAM (#89), power retention (#90), bus arbiter/backpressure (#95), DFT scan boundary (#96), 2-state protocol/RTL | Reusable substrate only. None has an ICG enable latch `enQ` vs `clkQ` edge history vs gated-domain data separation, latch transparency/hold/unknown phase, unknown gated-clock/glitch old/new `mux4` merge taint, low-phase `and4` masking, and witness-stream persistence; the #87 Stage 0 unadopted 1-step ICG backup is not this multi-phase FSM. | local `SilicaMine/Spec/*`, `SilicaMine/Protocol/*` |

Reusable frozen names verified by source grep (Stage 2): `FourState` /
`and4` / `mux4` / `SkidInput4` (XFreeRefinement), `XState` / `xStep` / `xDet`
(StatefulXDetector), `XStateW` / `SkidInput4W` / `xStepW`
(StatefulXDetectorWidth), `xTopObs` / `xFreeStreamSpec` /
`xTopObs_reg_x_eq_one` (XStickyLatency), `StreamSpec` / `LatencyRefines`
(Core/LatencyRefinement), `SeqCircuit` / `run` / `eval` /
`invariant_holds` (Core/Circuit). The committed `lemma_index.json` is
intentionally stale re recent tasks and is not rebuilt by this Stage 2 task.

## Classification and frozen design

**REFORMALIZATION / artifact extension** (library / benchmark /
engineering). Not DUPLICATE: no mechanised Lean FourState ICG / gated-clock /
glitch model with independent enable latch / clock history / gated-domain data
state variables, latch transparency/hold/unknown-phase branches, unknown
gated-clock/glitch old/new `mux4` merge known→`.x` taint, low-phase `and4`
masking, forall-input multi-cycle persistence, and a sub-unity `LatencyRefines`
obstruction was found in the queried scope (bounded negative evidence above).
No `verified-novel-candidate` / mathematical novelty is claimed.

**Public claim (one sentence).** In a new module only, an ICG / gated-clock
boundary finite-state machine over frozen `XStateW W` separates the
level-sensitive enable latch `enQ`, the previous gated-clock level `clkQ`, and
the gated-domain data registers `data`; it realises transparent-low /
hold-high / merged-unknown latch phases, an `and4` gated clock with known-low
masking of unknown enable, rising-edge frozen-`xStep` capture, and ambiguous
old/new `mux4` merge on unknown gated clock or glitch that taints only
differing lanes known→`.x`; a known latch clear leaves already-`.x` data `.x`,
every data-lane `.x` persists for every input stream and cycle count
(`∀ inp t k`), and the explicit witness stream `clockXStream j` (all `din`
known; only the cycle-0 lower-phase enable sample `.x`) blocks every sub-unity
`LatencyRefines` claim against the frozen transported X-free ideal with
observation gap exactly 1.

**Frozen new definitions (new module only, importing `XStickyLatency`).**
- `ClockInput W := { clk : FourState, en : FourState, glitch : Bool,
  din : Fin W → FourState }` — clock pin level, functional enable request,
  discrete glitch event (no pulse-width/delay physics), per-lane functional
  data.
- `ClockState W := { enQ : FourState, clkQ : FourState, data : XStateW W }` —
  three independent state-variable groups: level-sensitive ICG enable latch
  output `enQ`, previous sampled gated clock level `clkQ` (edge/glitch
  history), and gated-domain data registers `data`.
- `ClockEdgeKind := none | rise | unknown`.
- `clockLatchNext clk en enQ`: low `clk = .zero` transparent to `en`; high
  `clk = .one` holds `enQ`; unknown `clk` (`.x`/`.z`) merges transparent and
  hold outcomes (`if en = enQ then en else .x`, the `mux4` union semantics).
- `clockGatedClk clk enQ := and4 clk enQ` — frozen `and4` masking; known low
  masks unknown enable.
- `clockEdgeKind oldGated newGated glitch`: `glitch = true` → `.unknown`;
  known-low new gated clock → `.none`; known-high new with known-low old →
  `.rise`; known-high new with known-high old → `.none`; known-high new with
  unknown old or unknown new gated clock → `.unknown`.
- `clockToSkidInput`: definitional transport to frozen `SkidInput4W W`
  (`inValid .one`, `inData := i.din j`, `outReady .one`).
- `clockDataNext s i kind`: `.none` holds `s.data`; `.rise` uses frozen
  `xStep` capture on `clockToSkidInput`; `.unknown` uses per-lane
  `reg := mux4 .x (i.din j) (s.data j).reg` with flags false (equal branches
  keep known, differing lanes known→`.x`).
- `clockStep s i`: `let gclk := clockGatedClk i.clk s.enQ`; `enQ :=
  clockLatchNext i.clk i.en s.enQ`; `clkQ := gclk`; `data := clockDataNext s i
  (clockEdgeKind s.clkQ gclk i.glitch)`.
- `clockInit W`: `enQ = .zero`, `clkQ = .zero`, all data lanes known `.zero`.
- `clockCircuit W : SeqCircuit (ClockState W) (ClockInput W) (XStateW W)` with
  `out s := s.data`.
- `clockFreeStreamSpec j d`: definitional transport of frozen
  `xFreeStreamSpec` along `clockToSkidInput`; proved by `rfl` as
  `clockFreeStreamSpec_apply`; never a redefinition/weakening.
- `clockXStream j`: explicit witness stream. Cycle 0 `clk=.zero, en=.x,
  glitch=false, din all .zero` (low phase transparently latches unknown
  enable while gated clock stays known low); cycle 1 `clk=.one, en=.zero,
  glitch=false, din j=.one, other din=.zero` (unknown latch makes `gclk =
  and4 .one .x = .x`, ambiguous capture taints only target `j` known→`.x`,
  clean neighbours see equal `.zero` branches); cycles ≥ 2 `clk=.zero,
  en=.zero, glitch=false, din all .zero` (known low phase clears `enQ` to
  `.zero`, no edge, target `.x` persists). All `din` are known on every
  cycle; only the cycle-0 lower-phase enable boundary sample is `.x`.
- Reuses frozen `FourState`, `and4`, `mux4`, `SkidInput4`, `XState`, `xStep`,
  `xDet`, `XStateW`, `SkidInput4W`, `xStepW`, `xTopObs`, `xFreeStreamSpec`,
  `xTopObs_reg_x_eq_one`, `SeqCircuit` / `run` / `eval`, `LatencyRefines`,
  `StreamSpec` verbatim by import; never redefines them.

**First lemma (Stage 0/1 seed name mapping).** Seed
`clock_x_sticky_persistence` is frozen verbatim as the forall-input
multi-cycle theorem (`∀ inp t k j`). New-transition leaves are
`clock_x_icg_unknown_enable_taint`, `clock_x_icg_unknown_phase_taint`,
`clock_x_unknown_gclk_taints_data`, `clock_x_glitch_taints_known_data`, and
`clock_x_merge_taints_only_differing_lane`; masking/hold/state-separation
leaves are `clock_x_low_phase_masks_unknown_enable`,
`clock_x_latch_holds_high_phase`, and `clock_x_latch_clears_data_stays_x`;
supporting standalone theorems freeze unbounded persistence, witness
persistence, ideal-spec companion, definitional spec transport, and a `W = 2`
non-vacuity witness; the headline is `clockGate_blocks_latencyRefines`.

## Falsifiers (何が分かれば「新規でない / KILL」か)

- **F1 (mandatory kill / re-skin falsifier):** if the headline proof collapses
  to one-step unfolding / pointwise frozen `xStepW` re-application /
  #87 Stage 0 unadopted 1-step ICG backup / re-instantiation of #73
  `xSticky_blocks_latencyRefines` or a #85/#90/#95/#96 rename because the ICG
  FSM, state separation and known→`.x` transitions do not contribute, **or**
  fewer than two of {`clock_x_latch_clears_data_stays_x` latch/data state
  separation, `clock_x_icg_unknown_enable_taint` +
  `clock_x_icg_unknown_phase_taint` ICG latch known→`.x` transitions,
  `clock_x_unknown_gclk_taints_data` + `clock_x_merge_taints_only_differing_lane`
  ambiguous gated-clock old/new merge taint with clean-neighbour save,
  `clock_x_sticky_persistence` forall-input multi-cycle persistence} survive
  as standalone theorems → KILL the task and demote it to a note.
- **F2 (vacuity witness):** the `W = 2` witness `clock_x_nonvacuous` must
  instantiate: on `clockXStream 0`, cycle 3 target lane 0 is `.x` (synthesized
  from unknown cycle-0 low-phase enable latch -> unknown gated clock in cycle
  1 -> differing old `.zero`/new `.one` merge at lane 0, latch cleared at
  cycle 3), clean neighbour lane 1 remains `.zero`, `enQ = .zero`, ideal
  observation 0, circuit top observations 1 at lane 0 and 0 at lane 1.
  Absence of any such witness, or blanket over-taint where
  `clock_x_low_phase_masks_unknown_enable` fails, → KILL.
- **F3 (scope / frozen boundary):** if Stage 3 needs to edit any off-limits
  file, redefine `xTopObs` / `xFreeStreamSpec` / `clockFreeStreamSpec` as a
  non-definitional weakening, add a new pin/cost API/external tool, or claim
  full Verilog clock/X semantics (pulse width, propagation delay, setup/hold,
  multiple drivers, event scheduling, MTBF/metastability physics), IEEE-1800
  conformance, real ICG cell/RTL, resolution-after-window, fairness/liveness,
  or a 2-state CDC scheduler claim → stop and escalate (KILL/blocked).
- **DUPLICATE abort:** if any live re-check finds a mechanised (Lean or
  comparable kernel-checked) FourState ICG / gated-clock / glitch X
  persistence + latency-obstruction theorem → abort as DUPLICATE. Stage 2
  live re-check 2026-12-16 found none in the queried scope (bounded negative
  evidence).

## Kill criterion (seed kill made concrete)

1. 1-step unfolding / pointwise re-application, with no independent
   persistence / state-separation / latency conclusions (seed's explicit
   kill) → Stage 1/2 KILL.
2. Two or more independent state variables (`enQ` vs `clkQ` vs `data`, target
   vs clean-neighbour lane) do not yield independent separation theorems, or
   ICG transparency/hold and unknown/glitch capture are indistinguishable →
   KILL.
3. No clock-boundary-specific known→`.x` transition (unknown phase/glitch
   old/new merge, ICG latch phase taint), and only frozen `xStep` / init `.x`
   is carried around (#73/#85/#90/#95/#96 re-skin), or the model collapses to
   the #87 Stage 0 unadopted 1-step ICG proposal → KILL.
4. Multi-cycle persistence (`∀ k` or `∀ B ∃ k`) or input quantification
   (`∀ inp` or explicit `∃ witness`) is missing, or no `W = 2` non-vacuous
   witness exists, or clean-neighbour preservation / low-phase masking fails →
   KILL.
5. Frozen file edit, new pin/cost API, redefinition of `LatencyRefines` /
   `xTopObs` / `xFreeStreamSpec`, or a proof that needs
   resolution-after-window / MTBF / pulse-width / delay electrical timing
   physics → blocked / escalate.
6. Live API re-check finds the exact mechanised FourState ICG / clock-gating /
   glitch theorem → DUPLICATE abort.

## Boundary against neighbouring tasks

- **#85 `xResetSticky`**: reset-origin `.x` in a single register, reset flag
  clears in one step; no ICG enable latch transparency/hold/unknown phase,
  gated-clock edge classification or old/new merge.
- **#87 `XSramCollision`**: same-address SRAM R/W collision taints array cell;
  its Stage 0 unadopted ICG backup was a 1-step unfold risk and is NOT this
  candidate. This task has level-sensitive latch phases + `clkQ` edge history
  + old/new merge FSM.
- **#89 `XSramUninit`**: uninitialized SRAM array cleared by sparse write;
  opposite direction / array model, no clock boundary.
- **#90 `XPowerRetention`**: power mode save→off→restore FSM with retention
  shadow/mask; taint at power-off; no ICG clock-gating latch or gated clock
  edge/glitch classification.
- **#95 `x-bus-arbiter`**: bus arbitration/backpressure with request-latch vs
  in-flight grant and withdrawal taint; no clock-gating / edge-merge FSM.
- **#96 `x-dft-scan`**: DFT scan-enable registered mode `seQ` vs scan-chain
  `chain` with shift X-bleed; this task is ICG enable latch vs clock history
  vs gated-domain data with transparency/hold/unknown-phase latch and
  unknown-gclk/glitch old/new merge (no scan shift chain).
- **#73 `XStickyLatency`**: reset-free input-injection witness (`xInjectStream`)
  into a single register; this task uses a single cycle-0 unknown enable
  boundary sample to latch unknown enable and then generate unknown gated
  clock old/new merge taint at cycle 1, with a multi-lane gated-domain FSM.
- **Own 2-state protocol/RTL (#7/#50/#56/#58/#66/#71 arbiter/FIFO/CDC)**:
  two-state liveness/backpressure/CDC models (`Clock.writer`/`reader`
  arbitrary interleaving, bounded-gap latency); no FourState ICG clock-gate X
  persistence.
- **Clock-gating / CDC / EDA prior art (TCAD 2018, MCBCG, glitch-free ICG,
  CDC formal, glitch fault injection, 4-state Verilog semantics, Lean 4
  frameworks)**: 2-state formal properties, cell design, or generic
  semantics/frameworks; no kernel-checked FourState ICG / gated-clock X
  persistence, merge taint or `LatencyRefines` obstruction.

## Evidence caveats

Negative evidence is **bounded**: authenticated `gh api` code searches over
the queried scopes, live arXiv/OpenAlex/Crossref re-checks, plus local
`mine_map --external`. Zero-hit / noisy-count results are not a completeness
proof. Stage 2 did not re-resolve every Stage 1 DOI; Stage 1 verified the
prior-art metadata/abstracts via arXiv/OpenAlex/Crossref and recorded
rate-limit HTTP 429/400 responses honestly. Stage 4 should still perform an
independent prior-art and re-skin audit. The G2 skeleton typechecks with
`lake env lean research/tasks/x-clock-gate/sketches/Skeleton.lean` exit 0
(`sorry` warnings only); a Stage 2 feasibility probe (not committed) closed
all fifteen frozen statements including the headline with exit 0, using only
frozen imports and new-module definitions. This is a Stage 2 document-only
task on `main`: no Lean proof file, no index/registry/claims/dashboard/paper
regeneration, no off-limits file and no uncommitted concurrent-process edit
was touched; corpus counts remain 972/1629/90 (Paper 9 / artifact-v1.6).

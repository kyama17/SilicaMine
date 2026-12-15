# G0 novelty — issue #90 `x-power-retention` (power-domain / retention boundary × X)

Date: 2026-12-15. Stage 2 (novelty gate G0). Classification: **REFORMALIZATION**
(artifact / library extension; no mathematical novelty claimed). Not DUPLICATE.
Stage 0 + Stage 1 record: issue #90 body and its single Stage 1 survey comment
(read in full). Stage 1 verdict: PASS to G0 as a REFORMALIZATION /
artifact-extension candidate, no novelty claim yet. This document freezes the
multi-phase `save -> off -> restore` candidate in `contract.json` /
`blueprint.md` / `sketches/Skeleton.lean` (G2 typecheck exit 0, `sorry`
warnings only; feasibility probe in `/tmp/opencode/PowerProbe.lean` exit 0 with
all frozen statements proved, not committed).

The seed's warning is respected: the #85 G0-killed one-step isolation clamp
re-skin is **not** adopted. The candidate has a real multi-phase mode FSM with
a separate retention shadow and per-cell retention mask, and its core transition
is power-off tainting a known live register to `.x` (known `.one` -> `.x`),
which frozen absorbing `xStep` cannot generate.

## Query log

Stage 1 (2026-12-15, record from issue #90 survey comment; live OpenAlex /
Crossref / arXiv and authenticated `gh api search/code`):
- GitHub code search: `FourState retention language:Lean` = 0;
  `FourState isolation language:Lean` = 1 (unrelated TorusGraphs);
  `"power gating" language:Lean` = 0; `"retention flop" language:Lean` = 0;
  `"level shifter" language:Lean` = 0; `"state retention" language:Lean` = 8
  (all non-hardware); `FourState power language:Lean` = 29 (mostly
  `lonaparte/powerlib-personal` power-system FourState + verilog-diff);
  `"power domain" language:Lean` = 54 (math/quantum/type theory, no hardware
  power domain). `"UPF" language:Lean` = 9040 identifier-substring noise,
  rejected as a query.
- arXiv API: `all:"power domain" AND all:"formal verification"` = 0;
  `all:"power gating" AND all:"formal verification"` = 0;
  `all:"four-valued" AND all:"hardware" AND all:"verification"` = 0;
  `all:"retention register"` = 1 (2512.06643); `all:"four-valued" AND
  all:hardware` = 1 (2604.11352, unrelated coding theory); `all:"UPF" AND
  all:formal` and `all:"X propagation" AND all:verification` timed out
  (**UNVERIFIED**, recorded only).
- OpenAlex/Crossref: broad counts noisy, top hits resolved to the power-intent /
  retention / power-gating works in the table below; nine main DOIs status 200
  at Stage 1.
- Local `mine_map.py check --external` (Stage 1): `power_x_sticky_persistence`
  = CLEAR_TO_MINE (0), `power domain retention X refinement` = CLEAR_TO_MINE
  (0), `power gating X propagation formal` = CLEAR_TO_MINE (0), `power domain
  retention boundary X` = SIMILAR_EXISTS (12, reusable 2-state FIFO depth
  only), `retention register four-state X` = SIMILAR_EXISTS (12, reusable
  frozen `spec_xfree_refinement`/`spec_xoptimism_check` only). No
  ALREADY_MINED / IN_PROGRESS.

Stage 2 live re-spot-check (2026-12-15, this agent):
- `python3 scripts/mine_map.py check --external`:
  - `power_x_sticky_persistence` = **CLEAR_TO_MINE** (exit 0).
  - `power domain retention X refinement` = **CLEAR_TO_MINE** (exit 0).
  - `power gating known to X taint save off restore` = **CLEAR_TO_MINE** (exit 0).
  - `retention register four-state X` = **SIMILAR_EXISTS** (exit 12), only
    reusable targets `spec_xfree_refinement` and `spec_xoptimism_check`.
- arXiv API (HTTP 200, 4 queries, all **0** entries):
  `all:"power domain" AND all:"retention" AND all:"four-valued"`;
  `all:"power gating" AND all:"X propagation" AND all:"formal"`;
  `all:"retention register" AND all:"formal verification"`;
  `all:"FourState" AND all:"power"`.
- OpenAlex API (HTTP 200): `four-valued power domain retention formal
  verification` = 89490 (broad noisy count; top hits include arXiv 2611.36723
  and unrelated Lean/benchmark/power works, no exact match);
  `Lean four-valued hardware power retention` = 7930 (Lean manufacturing /
  unrelated top hits, no exact match).
- Crossref metadata re-resolved HTTP 200 for 5 DOIs:
  `10.1145/3676536.3676758` = *Automatic Verification and Identification of
  Partial Retention Register Sets for Low-Power Designs* (ICCAD 2024);
  `10.1007/s40010-026-01255-3` = *Hybrid Simulation and Formal Verification
  of a Power-Gated RV32I Pipeline with State Retention* (2026);
  `10.1109/tvlsi.2011.2180548` = *Formal Verification of Architectural Power
  Intent* (TVLSI 2013); `10.1145/1837274.1837469` = *Leveraging UPF-extracted
  assertions for modeling and formal verification of architectural power
  intent* (DAC 2010); `10.1109/tcsi.2014.2373031` = *Selective State Retention
  Power Gating Based on Formal Verification* (TCSI 2015).
- arXiv abs page `https://arxiv.org/abs/2611.36723` fetched HTTP 200, title
  confirmed: *Power-Aware Simulation and Formal Equivalence for Unmodified
  SystemC and SystemVerilog RTL* (v2 2026-12-06).
- GitHub code search re-spot-check from this shell returned **HTTP 401
  Unauthorized** (no token in this Stage 2 process), so `FourState retention
  language:Lean`, `"power gating" language:Lean`, `"retention flop"
  language:Lean` are **UNVERIFIED** at Stage 2; the Stage 1 authenticated
  results above are the best available bounded negative evidence. Recorded
  honestly rather than claiming an authenticated zero.

Bounded negative evidence caveat: zero-hit/small counts are bounded to the
queried surfaces and cannot prove absence. Stage 2/4 live re-check may still
fire the duplicate abort.

## Prior-art table

| Source | What it proves/shows | Multi-phase save→off→restore FourState `.x` persistence + retention split + LatencyRefines? | URL / DOI |
|---|---|---|---|
| DAC 2010, *Leveraging UPF-extracted assertions...* | Extracts low-level power assertions from UPF and formally verifies architectural power intent | No — non-Lean UPF assertion translation; no FourState `.x` persistence theorem, no power-domain state semantics with known→`.x` taint | https://doi.org/10.1145/1837274.1837469 |
| IEEE TVLSI 2013, *Formal Verification of Architectural Power Intent* | Translates high-level properties to low-level power-domain control sequences | No — 2-state control property translation; no kernel-checked FourState `.x` persistence or `LatencyRefines` obstruction | https://doi.org/10.1109/tvlsi.2011.2180548 |
| ISQED 2014, *Specification and formal verification of power gating in processors* | Symbolic simulation / property checking of golden ISA vs power-gated CPU | No — 2-state equivalence checking, no FourState `.x` / retention shadow model | https://doi.org/10.1109/isqed.2014.6783382 |
| IEEE TCSI 2015, *Selective State Retention Power Gating Based on Formal Verification* | CTL/model checking to choose retention flop set for sleep mode | No — 2-state retention-set selection; no FourState `.x` taint transition or multi-cycle persistence theorem | https://doi.org/10.1109/tcsi.2014.2373031 |
| VTS 2015, *UPF-based formal verification of low power techniques in modern processors* | Golden model vs UPF implementation correspondence checking | No — 2-state symbolic simulation; no FourState `.x` / Lean refinement | https://doi.org/10.1109/vts.2015.7116288 |
| VLSID 2017, *Formal Verification of Power Management Logic with Mixed-Signal Domains* | Formal verification of power-domain control including analog latency | No — digital properties for analog latency; no FourState `.x` persistence / shadow-phase semantics | https://doi.org/10.1109/vlsid.2017.43 |
| ICCAD 2024, *Automatic Verification and Identification of Partial Retention Register Sets for Low-Power Designs* | Model checking validates and identifies partial-retention register sets (~400K FF) | No — 2-state model checking; no FourState `.x` taint/persistence theorem or `LatencyRefines` gap | https://doi.org/10.1145/3676536.3676758 |
| PNAS India A 2026, *Hybrid Simulation and Formal Verification of a Power-Gated RV32I Pipeline with State Retention* | UVM/SVA/UPF verification; SVA local variables prove PC/31 registers invariant between save/restore strobes | No — 2-state SVA/UPF-aware simulation; no kernel-checked FourState `.x` persistence or multi-cycle mode FSM theorem; closest application prior work | https://doi.org/10.1007/s40010-026-01255-3 |
| arXiv 2611.36723 (v2 2026-12-06), *Power-Aware Simulation and Formal Equivalence for Unmodified SystemC and SystemVerilog RTL* | `systemc-lp`: C++17 IEEE 1801 engine; UPF power gating/isolation/state retention with four-state X/Z simulation and Btor2/SystemVerilog formal equivalence; notes two-state types drop X and hide missing isolation | No — C++ implementation + Btor2/SV proofs, not kernel-checked Lean FourState retention persistence / `LatencyRefines` obstruction; closest X×UPF prior work | https://arxiv.org/abs/2611.36723 |
| IEEE TVLSI 2019, *Exploiting Hardware Unobservability for Low-Power Design and Safety Analysis* | Uses formal verification to derive temporary register unobservability DB for low-power design/safety | No — 2-state unobservability analysis; no FourState `.x` retention persistence or shadow/mode FSM | https://doi.org/10.1109/tvlsi.2019.2906820 |
| arXiv 2512.06643 (2025-12-07), *Functional Reduction to Speed Up Bounded Model Checking* | FRAIG-BMC; application includes partial retention register detection | No — BMC acceleration; no FourState `.x` model or persistence theorem | https://arxiv.org/abs/2512.06643 |
| Own #53/#67/#73/#85/#87/#89 | frozen `xStep` (absorbing `.x`), width lift, `xTopObs` / `xFreeStreamSpec` / `LatencyRefines` blind spot, reset-origin sticky (#85), SRAM collision (#87), uninit array (#89 Stage 2) | Reusable substrate only; none formalises a power mode FSM with save/off/restore, retention-valid flag + shadow + per-cell mask and known→`.x` off taint (#89 is the opposite write-clears-uninit-direction array model; #87 collision is address-R/W; #85 single reset register) | local `SilicaMine/Spec/*` |

Reusable frozen names verified by source grep (Stage 2): `XState`,
`xStep`, `xDet` (StatefulXDetector:42,52,76), `XStateW`, `SkidInput4W`,
`xStepW` (StatefulXDetectorWidth:28-32), `xTopObs` (XStickyLatency:54),
`xFreeStreamSpec` (:60), `xTopObs_reg_x_eq_one` (:102), `StreamSpec` and
`LatencyRefines` (Core/LatencyRefinement:44,52), `SeqCircuit` / `run` / `eval`
(Core/Circuit:4-18), `FourState` / `SkidInput4` (XFreeRefinement). The
committed `lemma_index.json` is intentionally stale re #73/#85/#87 and is not
rebuilt by this Stage 2 task.

## Classification and frozen design

**REFORMALIZATION / artifact extension** (library/benchmark/engineering).
Not DUPLICATE: no mechanised Lean FourState power-domain / retention model
with a multi-phase save→off→restore mode FSM, separate retention-valid flag +
per-cell retention mask + retention shadow, a known→`.x` power-off taint step
(absent from frozen absorbing `xStep`), retained-neighbour preservation,
multi-cycle `.x` persistence for every input stream, and a sub-unity
`LatencyRefines` obstruction was found in the queried scope (bounded negative
evidence above). No verified-novel-candidate / mathematical novelty is claimed.

**Public claim (one sentence).** In a new module only, a multi-phase
save→off→restore power-domain state machine over frozen `XStateW W` separates
the mode FSM, retention-valid flag, per-cell retention mask, retention shadow
and live registers, taints a known non-retained live cell known `.one` -> `.x`
at power-off while preserving retained neighbours, restores only retained
cells from shadow, keeps every lost `.x` cell `.x` for all input streams and
all cycle counts, and blocks every sub-unity `LatencyRefines` claim against the
frozen X-free ideal along an explicit all-known save→off→restore witness stream
with observation gap exactly 1.

**Frozen new definitions (new module only, importing `XStickyLatency`).**
- `PowerMode := active | save | off | restore`; `PowerCmd := run | save | off |
  restore`; mode-gated commands so save→off→restore is a real multi-phase
  sequence (unexpected commands are identity).
- `PowerInput W := { cmd : PowerCmd, keep : Fin W → Bool, din : Fin W →
  FourState }`.
- `PowerState W := { mode : PowerMode, shadowValid : Bool, retMask : Fin W →
  Bool, live : XStateW W, shadow : Fin W → FourState }` — at least two
  independent state variables (mode/retention flag vs live/shadow/mask data).
- `powerRetained s j := s.shadowValid = true ∧ s.retMask j = true`.
- `powerInit W`: active, no valid shadow, no retained cells, live/shadow all
  known `.zero`.
- `powerToSkidInput` and `powerFreeStreamSpec j d`: definitional transport of
  frozen `xFreeStreamSpec` to `PowerInput W` (never a redefinition).
- `powerStep W s i`: active+run samples frozen `xStepW` via
  `powerToSkidInput`; active+save snapshots live regs into `shadow`, sets
  `shadowValid := true`, `retMask := i.keep`, `mode := .save`; save+off sets
  `mode := .off` and taints every non-retained cell to `.x`, preserving
  retained cells cell-for-cell; off+restore sets `mode := .restore`, reloads
  retained cells from `shadow` (`reg := shadow j`) and leaves lost cells `.x`;
  restore+run returns to active with frozen `xStepW`; all other mode/command
  pairs are identity. Deliberately NOT frozen `xStep` for power-off taint:
  frozen `xStep` never generates `.x` from a known register and known input.
- `powerCircuit W`: `SeqCircuit (PowerState W) (PowerInput W) (XStateW W)` with
  `init := powerInit W`, `next := powerStep W`, `out s := s.live`.
- `powerLostStream j`: explicit all-known multi-phase witness stream — cycle 0
  active run `.one`; cycle 1 save retaining all cells except `j`; cycle 2 off;
  cycle 3 restore; cycles ≥ 4 run `.one`. `din` is `.one` everywhere; no input
  `.x` is used.
- Reuses frozen `XState`, `xStep`, `xDet`, `XStateW`, `SkidInput4W`, `xStepW`,
  `xTopObs`, `xFreeStreamSpec`, `xTopObs_reg_x_eq_one`, `SeqCircuit` / `run` /
  `eval`, `LatencyRefines`, `StreamSpec` verbatim by import; never redefines
  them.

**First lemma (Stage 0/1 name mapping).** Seed `power_x_sticky_persistence` is
frozen verbatim as the multi-cycle forall-input theorem
`power_x_sticky_persistence` (∀ inp t k j: if live cell `j` is `.x` at cycle
`t`, it is `.x` at `t + k`). The transition leaf is
`powerOff_taints_known_to_x`; supporting standalone theorems freeze the
neighbour-preservation, save/restore separation, unbounded persistence,
witness-stream persistence, ideal-spec companion and `W = 2` vacuity witness;
the headline is `powerRetention_blocks_latencyRefines`.

**Honest relation to #85/#87/#89 (re-skin check).** #85 is a single
reset-seeded register whose `.x` is seeded by `xReset` and cleared only by
nothing; #87 is an array R/W collision that taints target cell `.x` with known
zero init; #89 is an uninitialized array whose per-cell flag is *cleared* by
sparse writes. This task has a mode FSM (active/save/off/restore), a
retention-valid flag, per-cell retention mask, shadow latch and live array; its
power-off transition creates `.x` from a known `.one` live register for a
non-retained cell while preserving a retained neighbour, restore reloads only
retained cells from shadow, and the multi-cycle persistence proof requires a
mode/shadow/live invariant across all 16 mode×command branches (the
`/tmp/opencode/PowerProbe.lean` feasibility probe closes it without frozen
`xStepW` re-application). If Stage 3 can only prove one-step unfolding without
multi-cycle persistence, state separation and latency surviving as independent
theorems, the task is killed/demoted per F1.

## Feasibility summary (Stage 2 probe)

`/tmp/opencode/PowerProbe.lean` (not committed) copied the frozen definitions
and closed all ten frozen statements with `lake env lean ...` exit 0 (only an
unused-hypothesis warning on `hknown`; no `sorry`). The persistence proof uses
a mode-indexed invariant `powerStickyInv` over the mode FSM, shadow and live
(off/restore invariant: a `.x` live cell has no known retention backup or
shadow `.x`), preserved across every branch. This is feasibility evidence only;
no Lean proof file was added to `SilicaMine/` at Stage 2.

## Falsifier (確実な新規性)

- **F1 (mandatory kill):** if the headline collapses to a one-step unfolding /
  pointwise frozen `xStepW` / `xRst_x_optimism_width` re-application, a #85
  reset-sticky rename, a #87 collision rename, or a #89 uninit-array rename
  because the mode FSM, retention mask/shadow and known→`.x` off transition do
  not contribute, or fewer than two of {∀inp multi-cycle persistence, state
  separation (mode/flag/data + target/neighbour), latency obstruction} survive
  as standalone theorems → **KILL** and demote to a note.
- **F2:** the `W = 2` non-vacuity witness (`powerRetention_nonvacuous`:
  `powerLostStream 0` reaches `.restore`, cell 0 tainted `.one`→`.x` stays `.x`,
  retained neighbour cell 1 restored `.one`, ideal observation 0, top
  observations 1 and 0) must exist; absence → KILL.
- **F3:** if Stage 3 needs to edit any off-limits file/definition, redefine
  `xTopObs` / `xFreeStreamSpec` / `powerCircuit` output / `powerFreeStreamSpec`
  as non-definitional weakening, add an electrical/analog power model, UPF
  semantics, Z strength, multiple drivers, gate/transport delay, new pin or new
  cost API, stop/escalate.
- **Duplicate abort:** a live re-check finding a mechanised (Lean or comparable
  kernel-checked) FourState power-domain retention multi-phase save→off→restore
  persistence / `LatencyRefines` theorem aborts as DUPLICATE. Stage 2
  unauthenticated GitHub search was HTTP 401 UNVERIFIED; Stage 1 authenticated
  zero-hit results and Stage 2 arXiv/Crossref/OpenAlex checks found none in the
  queried scope.

## Non-claims

No one-step isolation clamp re-skin; no real UPF parser/IEEE-1801 conformance;
no electrical power gating physics (retention time, leakage, IR drop, level
shifters, isolation cells, MTBF, analog latency); no Z strength, tri-state
resolution, multiple drivers, gate/transport delay, event scheduling or RTL
parser/emitter; no recovery of a lost cell's known value (only retained cells
reload shadow; lost cells remain `.x`); no new pin/cost API/external tool
(Yosys/BTOR2/pono/bv_decide/native_decide/MetaM trusted tactics); no
mathematical novelty claim (REFORMALIZATION); no publication or new
arXiv/Zenodo version without explicit user approval. `docs/novelty_ledger.md`
is controller-owned and was not touched by this Stage 2 agent.

## Frozen file hashes (measured live 2026-12-15)

```
b596f06cc62618b965404802a4a0697a6775d81081dc05ad4ef933d59fa7e3e1  SilicaMine/Spec/StatefulXDetector.lean
ceb81a30bab85d3ef6af9f52c498df814da090cfbced21c53258cc16d451455c  SilicaMine/Spec/StatefulXDetectorWidth.lean
bc098be6a3243cfe08416c7bb70fa926e9e25d96e0a0b3b345b9865d14b7cf2d  SilicaMine/Spec/XStickyLatency.lean
a1667ac4e87ce921312975710b28eb5b270c2a412f1ee8be2a24e6f586f3390a  SilicaMine/Spec/XFreeRefinement.lean
d6456b5f12ea6ad477457dd95264d83d0dccc6c7cc73e31be57c255a6d1c375b  SilicaMine/Spec/XOptimismCheck.lean
05160f8a2aa5e8a22b4189ea205ee8167ad7fb90f123f8cc0b270a389596230b  SilicaMine/Core/Circuit.lean
32e8de4cac54f204f689f0b2107a1109d21fc081e72745b7d7fda1e9cfed18d0  SilicaMine/Core/LatencyRefinement.lean
2d00a4227d5ae521eeba234b6a074c08a8e0e13f44df78f5f3c5163fba822809  SilicaMine/Core/CostRefinement.lean
47a504e220d5258f52db94c8b51caef6818ad1df92036e159cb10848fb159e97  SilicaMine/Spec/RtlCost.lean
75d3a53f1df009a0f5a886285f2127695749474da674592f95dad0cd4d9b1954  SilicaMine/Spec/XResetSticky.lean
c463da53967072c22a219dcf038a1e4e0880907fa43942da03095c972dbe4a35  SilicaMine/Spec/XSramCollision.lean
d78c9f6b956157694e13994c768e8e2e67211e097fdc1a62511c751d48f80a02  SilicaMine.lean
36749366b989ed2f1b2043dd901b7dfdea673b8b2ce61d6cafcec11e8f725e60  scripts/check_axioms.lean
```

`SilicaMine/Spec/XPowerRetention.lean` is new in Stage 3 (`sha256: null` now;
hash must be recorded in `research/logs/proof_log.jsonl` at G5).

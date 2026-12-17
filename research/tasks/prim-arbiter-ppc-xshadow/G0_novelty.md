# G0 novelty — issue #116 `prim-arbiter-ppc-xshadow` (pinned Yosys `prim_arbiter_ppc` × four-state X: mask `$adff` reset clear / backpressure boundary)

- **Task id**: `prim-arbiter-ppc-xshadow` (candidate B2 of #109 `scoped-recovery-yosys-x`)
- **Issue**: [#116](https://github.com/kyama17/SilicaMine/issues/116)
- **Date**: 2026-12-18 (Stage 2)
- **Stage 0 / Stage 1 record**: `research/tasks/scoped-recovery-yosys-x/STAGE0.md` §3 B2;
  `research/tasks/scoped-recovery-yosys-x/sketches/Stage0Probe.lean` (typechecked, exit 0);
  issue #116 body and Stage 1 survey comment (2026-12-18, ledger commit `a0e7b75`), read in full.
- **Public claim (one sentence)**: on the **already-checked-in** Yosys 0.71
  adapted OpenTitan `prim_arbiter_ppc` image (`N = 4`, `DW = 32`,
  `EnDataPort = 0`, 18 cells,
  `research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json`,
  SHA-256 `ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c`),
  add an additive Lean module that lifts the sole 4-bit mask `$adff`
  `$procdff$71` (`WIDTH=4`, active-low `ARST_POLARITY=0`, `ARST_VALUE=0000`)
  to `FourState` and kernel-checks: (i) asserted reset (`.zero`) clears every
  mask lane to the pinned known zero `ARST_VALUE`; (ii) deasserted reset
  (`.one`) is the full four-state mask update (zero-mask fallback `arbReq`,
  prefix OR, shift/backpressure/idle branches with frozen
  `and4`/`or4`/`not4`/`mux4`); (iii) unknown reset port values `.x`/`.z` take
  an explicit conservative all-`.x` branch; (iv) exact branch formulas and a
  counterexample to arbitrary backpressure X preservation are frozen (not
  over-claimed); (v) the additive grant fan-out shadow matches frozen
  `Gen.PrimArbiterPpcN4.out` on known states with ready-zero all-`.zero` and
  all-X fan-out witness; and (vi) on every known shadow state/request/ready
  with known reset `.zero`/`.one`, decoding after `ppcXStep` equals the frozen
  generated two-state step `Gen.PrimArbiterPpcN4.step` (and `maskNext`) —
  **not** a full Verilog four-state semantics and **not** a new mathematical
  theorem.

The authoritative machine-readable value is also recorded in `contract.json`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE** in the queried surfaces. Stage 1 live API / GitHub code-search results and Stage 2 local/`gh` spot-check found four-state Verilog semantics, two-state Yosys→Lean links, generated-model theorem frameworks and own 4-state X boundary artifacts, but no machine-checked four-state shadow of the pinned OpenTitan `prim_arbiter_ppc` image, and no statement tying the 18-cell `$procdff$71` mask `$adff` reset/update/backpressure branches to `Gen.PrimArbiterPpcN4.step`/`maskNext`/`out`. Bounded negative evidence only. |
| **Classification** | **REFORMALIZATION / artifact-library extension** of #50/#52/#66 (`prim-arbiter-curiosity` / `Gen/PrimArbiterPpcN4` / `YosysPrimArbiterPpc`) and #70 (`YosysNetlistXShadow`). **No mathematical novelty, no general arbitration novelty, no agent-procedure novelty claimed.** |
| **確実な新規性 (certainty of novelty)** | The contribution is an **additive artifact/library extension**, not a new theorem template: the certainty comes from (a) the pinned 18-cell JSON SHA and its measured sole `$adff` `$procdff$71` parameters, (b) a full four-state step/branch structure that abstracts exactly to the already-frozen generated `Gen.PrimArbiterPpcN4.step`/`maskNext`/`out` on known states (so it is not an isolated toy model), and (c) kernel-checked reset clear, explicit conservative unknown-reset semantics, exact backpressure branches with a counterexample witness, and a grant fan-out companion. If the pinned-cell/JSON content disappears or compatibility fails, the claim is killed (§6). |
| **Value statement** | Value is the *certainty* that this cell-level pinned-image four-state mask boundary closes additively without editing any frozen definition or theorem, and with known-state abstraction links to the existing generated model — not the size of the result (Morihata-lab memo). |
| **Exact remaining gap** | "Pinned 18-cell adapted OpenTitan `prim_arbiter_ppc` image (`N=4`, `DW=32`, `EnDataPort=0`; sole `$adff` `$procdff$71` WIDTH=4, ARST_VALUE=`0000`, ARST_POLARITY=0, CLK_POLARITY=1, ARST=3/rst_ni, CLK=2/clk_i, D=[64,65,66,67], Q=[68,69,70,71]): full four-state mask shadow with asserted-reset ARST clear, full deasserted four-state mask update and exact backpressure/accept/idle branch formulas, explicit unknown reset `.x`/`.z` conservative all-`.x` branch, backpressure counterexample (not a blanket X-preservation claim), additive grant fan-out companion, and known-state step/maskNext/out compatibility with `Gen.PrimArbiterPpcN4`." |
| **Proceed to stage 3?** | **Yes**, subject to the kill criteria in §6 and the contract lint + G2 skeleton typecheck (`contract.json`, `blueprint.md`, `sketches/Skeleton.lean`; skeleton exit 0 with `sorry` warnings only). |
| **Gate 1 RFC** | **Not needed**: additive new module `SilicaMine/Spec/PrimArbiterPpcXShadow.lean`; no existing frozen definition, theorem statement or generated file is modified. |
| **Publication** | **Prohibited** without explicit user approval: no new arXiv version, no Zenodo deposit, no external posting, no change to artifact-v1.6/Zenodo/alphaXiv metadata. |

## 2. Query log (dates, surfaces, results)

### Stage 1 live survey (2026-12-18, issue #116 comment; recorded here as Stage 1 evidence, not re-fabricated)

- **Local registry** `python3 scripts/mine_map.py check "<topic>" --external` on multiple
  queries: topic **SIMILAR_EXISTS (exit 12)** listing own targets only
  (`spec_prim_arbiter_ppc`, `spec_yosys_prim_arbiter_ppc_*`, `spec_x_bus_arbiter`,
  `spec_x_reset_sticky`, etc.); `PpcXShadowState ppcMaskNextX` and
  `primArbPpcXShadow_known_step_compatible` **CLEAR_TO_MINE (exit 0)**;
  `primArbPpcXShadow_reset_clears_mask_x` substrate-name **SIMILAR_EXISTS (exit 12)**;
  no `ALREADY_MINED` / `IN_PROGRESS`.
- **arXiv API HTTP 200** topical 10 queries: `all:"four-state" AND all:"reset" AND all:"netlist"`
  = 1 (`2612.05161v2` InFormal, Rust/Btor2 FPV, not a Lean netlist shadow); all other
  topical queries = 0 (`prim_arbiter_ppc`, OpenTitan∧Lean, Yosys∧four-state,
  X propagation∧Lean, four-valued∧hardware∧Lean, arbiter∧four-valued,
  arbiter∧X propagation, mask∧$adff, Yosys∧JSON∧Lean). Individual IDs resolved
  HTTP 200: Axilicon `2612.18767v1`, Rtl2lean `2607.16855v1`,
  CircuitProver `2607.27259v1`, LeanHardware `2612.05355v3`, Lööw
  `2502.19348v2` / `10.1145/3720484`, Chen `10.1145/3622805`,
  Choi–Kim–Kang `10.1145/3763084`, InFormal `2612.05161v2`,
  systemc-lp `2611.36723v2`.
- **OpenAlex HTTP 200**: `prim_arbiter_ppc Lean verification` = 0;
  `Yosys netlist four-state X Lean` = 23 (top unrelated / Axilicon
  `W7251732894`); `OpenTitan Lean hardware verification` = 13 (no direct
  match); `arbiter backpressure four-state X Lean` = 11 (noise);
  `mask adff X reset formal netlist` = 2 (noise: FPGA logic cluster /
  TransFuzz).
- **Crossref HTTP 200**: `10.1145/3622805` Chen et al. *The Essence of Verilog*
  (OOPSLA 2023-10-16); `10.1145/3720484` Lööw *The Simulation Semantics of
  Synthesisable Verilog* (PACMPL 2025-04-09); `10.1145/3763084`
  Choi–Kim–Kang *Revamping Verilog Semantics for Foundational Verification*
  (PACMPL 2025-10-09); `10.1109/isqed.2014.6783381` *Automated methods for
  eliminating X bugs* (ISQED 2014).
- **GitHub authenticated code search** (Stage 1): `prim_arbiter_ppc language:Lean`
  = 0; `"prim_arbiter_ppc" four-state language:Lean` = 0;
  `FourState mask adff language:Lean` = 0; `OpenTitan FourState language:Lean`
  = 0; `"mask" "four-state" language:Lean` = 7 (unrelated noise);
  `four-state reset netlist language:Lean` = 0;
  `"X propagation" "Yosys" language:Lean` = 0;
  `arbiter "X propagation" language:Lean` = 0.
- **Bounded negative evidence caveat**: zero-hit searches are bounded to the queried
  API surfaces and are not a proof of absence. Yosys 0.71 JSON serialization is
  part of the trusted-base description and is not used as novelty evidence.

### Stage 2 live spot-check and local verification (2026-12-18, this agent)

- Authenticated `gh api search/code` (read-only; live):
  `prim_arbiter_ppc language:Lean` = **0**;
  `FourState adff language:Lean` = **0**.
- Local `python3 scripts/mine_map.py check`:
  - `primArbPpcXShadow_known_step_compatible` = **CLEAR_TO_MINE (exit 0)**;
  - `primArbPpcXShadow_reset_clears_mask_x` = **SIMILAR_EXISTS (exit 12)** — matches
    only the substrate `spec_prim_arbiter_ppc` (#50/#52/#66 link) and
    `spec_x_reset_sticky`, not a four-state arbiter mask shadow;
  - `prim_arbiter_ppc four-state X shadow mask adff` = **SIMILAR_EXISTS (exit 12)** —
    only own 2-state arbiter / Yosys / X-detector targets; no xshadow target.
  Exit-code convention in `scripts/mine_map.py`: 0 = CLEAR_TO_MINE,
  10 = ALREADY_MINED, 11 = IN_PROGRESS, 12 = SIMILAR_EXISTS. Name/string matches
  are not an absence proof; the direct prior-art check is §4 and the Stage 1
  live log above.
- Pinned JSON re-measured locally (Python stdlib, no Yosys re-run):
  SHA-256 `ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c`;
  18 cells; census `$mux 7, $or 3, $reduce_or 2, $logic_and 2, $xor 1,
  $adff 1, $and 1, $logic_not 1`; sole register `$procdff$71` (`$adff`,
  WIDTH=4, ARST_VALUE=`0000`, ARST_POLARITY=0, CLK_POLARITY=1,
  ARST=[3] `rst_ni`, CLK=[2] `clk_i`, D=[64,65,66,67], Q=[68,69,70,71]);
  `req_i` bits `[5,6,7,8]`, `gnt_o` bits `[41,42,43,44]`, `idx_o` `[45,46]`,
  `valid_o` `[47]`, `ready_i` `[48]`, `data_o` constant ones.
- Existing frozen files read-only:
  `SilicaMine/Spec/Gen/PrimArbiterPpcN4.lean` (`arbReq`, `ppcOut`, `winner`,
  `index`, `maskNext`, `step`, `out`, `init`), `SilicaMine/Spec/YosysPrimArbiterPpc.lean`
  (`primArbiterPpc_first` / `primArbiterPpc_reset` / `primArbiterPpc_backpressure_lock`),
  `SilicaMine/Spec/YosysNetlistXShadow.lean` (#70 Yosys 0.33 skid_buffer only),
  `SilicaMine/Spec/XBusArbiter.lean` (#95 abstract generic-N bus-arbiter FSM,
  no pinned netlist shadow). SHA-256 values recorded in `contract.json`
  `definitions_frozen`.
- Independent Python check (read-only, not a Lean proof yet; frozen into
  Stage 3 leaves/headline): four-state definitions `ppcArbReqX`, `ppcPrefixOr`,
  `ppcMaskNextX`, `ppcWinnerX`, `ppcIndexX`, `ppcGntX` implemented from frozen
  tables; known-state exhaustive check over `16 mask × 16 req × 2 ready`
  against `Gen.PrimArbiterPpcN4.maskNext` = 0 mismatches; grant = 0 mismatches;
  index = 0 mismatches; counterexample `mask=[0,X,0,0], req=[1,0,0,0],
  ready=.zero` yields next mask all `.one`; Stage 0 witness all-X mask/all-one
  req holds; all-X mask/all-one req/`ready=.one` yields all gnt `.x`;
  `ready=.zero` yields all gnt `.zero`.

## 3. Pinned data binding and Stage 1 mandatory conditions

The contract binds to the measured image, not to an arbitrary 4-bit mask:

| Item | Value |
| --- | --- |
| JSON path | `research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json` |
| JSON SHA-256 | `ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c` |
| Yosys | `0.71+164` (git sha1 `9e75a4385`) |
| Cells | 18 (`$mux 7`, `$or 3`, `$reduce_or 2`, `$logic_and 2`, `$xor 1`, `$adff 1`, `$and 1`, `$logic_not 1`) |
| Sole register `$procdff$71` | `$adff`, WIDTH=4, **ARST_VALUE=`0000`**, ARST_POLARITY=0 (active-low), CLK_POLARITY=1 |
| Connections | ARST=[3] `rst_ni`, CLK=[2] `clk_i`, D=[64,65,66,67], Q=[68,69,70,71] |
| Existing 2-state reset branch | `mask := 0` (`primArbiterPpc_reset = gInit`) |

Stage 1 mandatory conditions and how Stage 2 freezes them:

1. **Headline = full four-state step known-state compatibility, not reset-only.**
   `primArbPpcXShadow_known_step_compatible` quantifies over every known mask
   state, known request/ready and reset port `.zero ∨ .one`, and equates
   `ppcXShadowToGState (ppcXStep s rst_n req ready)` with
   `Gen.PrimArbiterPpcN4.step (ppcXShadowToGState s) (rst_n = .one)
   (ppcXReqToBitVec4 req) (ready = .one)`. The Stage 0 reset unfold
   `primArbPpcXShadow_reset_clears_mask_x` is retained as a leaf, not headline.
2. **Pinned JSON SHA / cells / `$adff` parameter binding.**
   `PpcN4Pin`, `ppcN4Pin`, and kernel-checked `ppcN4_pin_binding` record the
   SHA, 18-cell census, sole `$adff` cell name/type/WIDTH=4/ARST_VALUE=0000/
   ARST_POLARITY=0/CLK_POLARITY=1, `rst_ni`/`clk_i`, and D/Q nets. The reset
   branch uses `ppcN4MaskArst` (`ARST_VALUE = 0000`), and known decode
   compatibility leaves `primArbPpcXShadow_known_maskNext_compatible` /
   `..._known_out_compatible` tie to the frozen generated model.
3. **Reset port `.x`/`.z` explicit conservative branch.**
   `ppcXStep` does not use the Stage 0 non-conservative `mux4 rst_n ... .zero`
   merge (which over 768 known mask/req/ready cases gave 549 all-zero and 219
   all-`.x`). Instead `.zero` is asserted reset, `.one` is deasserted update,
   and any other port value (`¬ (rst_n = .zero ∨ rst_n = .one)`) takes the
   explicit all-`.x` branch characterized by
   `primArbPpcXShadow_unknown_reset_all_x`. The compatibility theorem carries
   `hrst : rst_n = .zero ∨ rst_n = .one`. No silent weakening.
4. **Backpressure: no blanket X-preservation claim.** The exact nested `mux4`
   formula is frozen in `ppcMaskNextX`, supplemented by exact branch lemmas
   `..._maskNext_backpressure_branch` (`v = .one`, `ready = .zero` => p),
   `..._maskNext_accept_branch` (`v = .one`, `ready = .one` => shift p), and
   `..._maskNext_idle_branch` (`v = .zero` => hold mask). The Stage 0 witness
   (all-X mask + all-one req + ready=.zero -> lane 0 `.x`) is retained as
   `primArbPpcXShadow_reset_witness`; the false general claim is explicitly
   refuted by `primArbPpcXShadow_backpressure_counterexample`
   (mask=[0,X,0,0], req=[1,0,0,0], ready=.zero -> all `.one`).
5. **Grant fan-out companion included.** Additive `PpcOutX` / `ppcOutX` /
   `ppcWinnerX` / `ppcIndexX` / `ppcGntX` / `ppcOutXToGOut` with
   `primArbPpcXShadow_known_out_compatible` against `Gen.PrimArbiterPpcN4.out`,
   `primArbPpcXShadow_backpressure_gnt_zero` (`ready=.zero` => all gnt `.zero`
   regardless of X), and `primArbPpcXShadow_fanout_x_witness` (all-X mask,
   all-one req, ready=.one => all gnt `.x`).
6. **Contract schema.** `contract.json` includes `nl_spec`,
   `formal.module/path/theorem/statement`, `definitions_frozen` with measured
   SHA-256s, `acceptance` (vacuity witness, 5 mutants + reviewer independent
   mutant plan, crosscheck with SHA/census/params/exhaustive cone/sabotage),
   and `budget`. Target statements contain no `sorry`/`admit`/`True`/`False`.

## 4. Prior-art table

| # | Work | Identifier / URL | Establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| 1 | Own #50/#52/#66 `prim-arbiter-curiosity` / `Gen/PrimArbiterPpcN4` / `YosysPrimArbiterPpc` | issues #50/#52/#66; `SilicaMine/Spec/Gen/PrimArbiterPpcN4.lean`, `SilicaMine/Spec/YosysPrimArbiterPpc.lean` | 2-state generated model + link from the pinned 18-cell JSON; `maskTopInv`, `onehot0`, backpressure lock, reset | 2-state only; no four-state mask carrier, no `$adff` reset clear with X, no four-state backpressure branch/counterexample, no four-state grant fan-out or unknown-reset branch. It is the **compatibility target / substrate**, not the claim. |
| 2 | Own #70 `yosys-netlist-xshadow`: `YosysNetlistXShadow` | issue #70; `SilicaMine/Spec/YosysNetlistXShadow.lean` | Cell-level four-state shadow of two 32-cell Yosys 0.33 `skid_buffer` images (four `$adff` each) | Different images/cells (skid_buffer DW1/W2, no OpenTitan `prim_arbiter_ppc`, no mask `$adff` `$procdff$71`, no `Gen.PrimArbiterPpcN4.step` compatibility). |
| 3 | OpenTitan `prim_arbiter_ppc` RTL at commit `d1ab82dc` | lowRISC/opentitan; adapted netlist JSON pinned here | `mask` `$adff` and combinational `arbReq`/prefix-OR/leading-one/grant structure in the adapted image | RTL source/netlist image only; no Lean four-state shadow theorem; the claim is about this adapted 18-cell JSON image (patch + shim trusted base). |
| 4 | Axilicon (`arXiv:2612.18767`, Kayarabettu, 2026-12-11; OpenAlex `W7251732894`) | live arXiv/OpenAlex Stage 1 | Yosys netlist→Lean execution model, cell differential test, fixed-instance 2-state FIFO/AXI properties | Undefined values are free-input two-state over-approximation; no persistent four-state X shadow of `prim_arbiter_ppc` and no `$adff` mask reset/backpressure theorem. |
| 5 | Rtl2lean `2607.16855`, CircuitProver `2607.27259`, LeanHardware `2612.05355v3`, InFormal `2612.05161v2` | live arXiv Stage 1 | Generated-model theorem infrastructure, reusable libraries, RTL/FPV tooling | Not a four-state persistent X shadow of a pinned Yosys `prim_arbiter_ppc` image; InFormal's four-state contract is Btor2/Rust FPV, not Lean netlist shadow. |
| 6 | Chen et al. OOPSLA 2023 `10.1145/3622805`; Lööw PACMPL 2025 `10.1145/3720484`; Choi–Kim–Kang `10.1145/3763084`; ISQED 2014 `10.1109/isqed.2014.6783381` | live Crossref Stage 1 | Four-state Verilog semantics; 2-state foundational verification; X-bug elimination methods | General semantic/verification foundations; no machine-checked abstraction/compatibility theorem for this pinned generated arbiter netlist and no mask `$adff` reset/backpressure artifact. |
| 7 | Sutherland DVCon 2013; Greene–Salz–Booth SNUG 2012; X-optimism methodology | Stage 1 / earlier repo G0 records | X-optimism taxonomy/removal recipes | Methodology/tutorial, not a kernel-checked pinned-netlist shadow theorem. |
| 8 | Own #95 `XBusArbiter` (`SilicaMine/Spec/XBusArbiter.lean`) | local registry | Abstract generic-N bus-arbitration FSM (`reqLatch`/`grant : XStateW N`/`inFlight`/`ptr`, withdrawal taint, `LatencyRefines` obstruction) | Different model: abstract `XStateW` FSM with buffered request/in-flight grants, no pinned 18-cell JSON/`$procdff$71` mask `$adff`, no `Gen.PrimArbiterPpcN4.step` compatibility, no mask prefix-OR/backpressure branch counterexample. |
| 9 | Own #23/#30/#34 Yosys JSON translation validation, `spec_yosys_arbiter`, `spec_yosys_prim_arbiter_ppc_*`, `spec_x_reset_sticky` etc. | local registry / `mine_map` | 2-state Yosys JSON links, schema checks, N=8/EDP=1 links, abstract X boundary artifacts | No four-state X on the pinned N=4/EDP=0 `prim_arbiter_ppc` netlist, no mask `$adff` reset/backpressure/fan-out shadow. |

## 5. Scope / out-of-scope

**In scope (additive only):** one new Lean module `SilicaMine/Spec/PrimArbiterPpcXShadow.lean`;
frozen pin metadata and four-state shadow of the pinned image's sole 4-bit mask
`$adff`; full asserted/deasserted/unknown-reset transition; exact
accept/backpressure/idle branch formulas, backpressure counterexample and Stage 0
witness; known-state `maskNext` compatibility leaf; additive grant/index/valid/data
fan-out companion with known `out` compatibility, backpressure grant-zero leaf and
X fan-out witness; known-state step compatibility headline; non-vacuity witness;
Stage 3 audit (vacuity, ≥3 implementer mutants + reviewer-authored independent
mutant target ≥1, stdlib crosscheck with exhaustive 4^9 cone matching).

**Out of scope / non-claims:** no full Verilog X semantics (no Z strength,
tri-state resolution, multiple drivers, gate/transport delay, event scheduling,
IEEE-1800 conformance); no new RTL parser, emitter, pin or Yosys re-run; the claim
is about the adapted checked-in 18-cell JSON image (patch + shim + Yosys JSON
serialization are trusted base), not a byte-identical upstream compile; no
symbolic `N`/`DW`, `EnDataPort=1`, `N=8`, first-cycle/reset-release timing,
synthesis or liveness claim; no arbitrary backpressure X preservation claim
(counterexample frozen); no `bv_decide`/`native_decide`; no change to any frozen
definition/theorem/JSON; no publication without explicit user approval.

## 6. Falsifier / kill criteria (frozen at Stage 2 G0)

1. **F1 (abstract-mask reduction / no pinned content).** If the headline or leaf
   theorems can be reduced to an arbitrary `Fin 4 → FourState` mask `xHold`
   re-application without using the pinned cell/JSON/ARST content or
   `Gen.PrimArbiterPpcN4.step`/`maskNext`/`out`, kill and demote to an
   engineering note.
2. **F2 (compatibility failure).** If
   `primArbPpcXShadow_known_step_compatible` or
   `primArbPpcXShadow_known_maskNext_compatible` cannot be proved, stop and
   report — do not freeze an isolated model.
3. **F3 (frozen edit / new pin / full semantics).** If Stage 3 requires editing
   any frozen file or the 18-cell JSON, adding a new pin/Yosys re-run, or full
   Verilog X/Z/multiple-driver/delay/scheduling semantics, stop and escalate.
4. **F4 (reset clear triviality).** If the reset clear leaf becomes only a
   generic constant mask unfold with no reference to the pinned `$adff`
   `ARST_VALUE=0000` / polarity content, kill.
5. **F5 (unknown reset silently weakened).** If `.x`/`.z` reset-port behavior is
   silently equated with `.zero` or `.one` (or left as the non-conservative
   `mux4` merge) instead of the explicit conservative all-`.x` branch and
   known-reset scope, kill/rework.
6. **F6 (backpressure over-claim / missing witnesses/audit).** If arbitrary
   backpressure X preservation is claimed despite the frozen counterexample, or
   no concrete non-vacuity witness exists, or mutants are not killed, or the
   standard-library crosscheck cannot verify the pinned SHA/cell
   census/parameters, shadow behavior, exhaustive 4^9 cone match and sabotage,
   kill/fix.
7. **F7 (prior-art duplicate).** If a live re-check finds a mechanized four-state
   X shadow of a pinned `prim_arbiter_ppc` netlist with mask reset clear and
   generated-step compatibility, abort as DUPLICATE and retract the novelty
   claim.
8. **Escalation/fallback**: 3 consecutive compile retries without progress on
   one lemma → `STUCK: <file> <lemma> <error>` to Geologist/Foreman; keep the
   closed prefix, never weaken a frozen signature.

## 7. Decision

**G0 PASS — NOT DUPLICATE; classification REFORMALIZATION / artifact-library
extension of #50/#52/#66 and #70.** No direct external duplicate in the queried
surfaces (bounded negative evidence); exact remaining gap and kill criteria
frozen above. Stage 2 artifacts `contract.json`, `blueprint.md` and
`sketches/Skeleton.lean` are committed on `main`; contract lint and G2 skeleton
typecheck must pass before Stage 3 begins (label moves to `stage:3-mining`).

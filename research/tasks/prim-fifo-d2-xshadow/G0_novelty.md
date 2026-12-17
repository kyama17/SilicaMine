# G0 novelty — issue #115 `prim-fifo-d2-xshadow` (pinned Yosys `prim_fifo_sync` × four-state X: storage `$dff` reset-preservation boundary)

- **Task id**: `prim-fifo-d2-xshadow` (candidate B1 of #109 `scoped-recovery-yosys-x`)
- **Issue**: [#115](https://github.com/kyama17/SilicaMine/issues/115)
- **Date**: 2026-12-18 (Stage 2)
- **Stage 0 / Stage 1 record**: `research/tasks/scoped-recovery-yosys-x/STAGE0.md` §3 B1;
  `research/tasks/scoped-recovery-yosys-x/sketches/Stage0Probe.lean` (typechecked, exit 0);
  issue #115 body and Stage 1 survey comment (2026-12-18, ledger commit `4cdca65`), read in full.
- **Public claim (one sentence)**: on the **already-checked-in** Yosys 0.71
  `prim_fifo_sync` image (`Depth = 2`, `Width = 8`, `Pass = 0`, `Secure = 0`,
  `NeverClears = 0`, 49 cells, `research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json`,
  SHA-256 `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`), add an
  additive Lean module that lifts the four **register carriers** to `FourState` and
  kernel-checks: (i) the asserted active-low reset step sets the three `$adff`
  pointer/`under_rst` cells to their pinned ARST values (`wptr = 00`, `rptr = 00`,
  `underRst = 1`) while an X in the reset-less 16-bit `$dff` storage cell is preserved,
  (ii) the full deasserted four-state transition (four-state push/pop/pointer/storage
  update built from frozen `and4`/`or4`/`not4`/`mux4`, including known→`.x` taint from
  an unknown `under_rst` control and storage-word overwrite on push) is defined, not just
  the reset branch, and (iii) on every known four-state shadow state (all lanes
  `.zero`/`.one`) with known reset port `.zero`/`.one`, the shadow transition decodes
  exactly to the frozen generated two-state step `Gen.PrimFifoD2.step` — **not** a full
  Verilog four-state semantics and **not** a new mathematical theorem.

The authoritative machine-readable value is also recorded in `contract.json`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE** in the queried surfaces. Stage 1 live API / GitHub code-search results and Stage 2 local/`gh` spot-check found four-state Verilog semantics, two-state Yosys→Lean links, generated-model theorem frameworks and own 4-state X boundary artifacts, but no machine-checked four-state shadow of the pinned OpenTitan `prim_fifo_sync` image, and no statement tying reset-preserved `$dff` storage X to that image's 3 `$adff` + 1 `$dff` reset asymmetry. Bounded negative evidence only. |
| **Classification** | **REFORMALIZATION / artifact-library extension** of #46 (`opentitan-fifo` / `YosysPrimFifo` / `Gen/PrimFifoD2`) and #70 (`YosysNetlistXShadow`). **No mathematical novelty, no general arbitration novelty, no agent-procedure novelty claimed.** |
| **確実な新規性 (certainty of novelty)** | The contribution is an **additive artifact/library extension**, not a new theorem template: the certainty comes from (a) the pinned 49-cell JSON SHA and its measured `$adff`/`$dff` parameters, (b) a full deasserted four-state transition that abstracts exactly to the already-frozen generated `Gen.PrimFifoD2.step` on known states (so it is not an isolated toy model), and (c) kernel-checked reset-X preservation plus explicit `.x`/`.z` unknown-reset semantics. If the pinned-cell/JSON content disappears or compatibility fails, the claim is killed (§6). |
| **Value statement** | Value is the *certainty* that this cell-level pinned-image four-state reset asymmetry closes additively without editing any frozen definition or theorem, and with a known-state abstraction link to the existing generated model — not the size of the result (Morihata-lab memo). |
| **Exact remaining gap** | "Pinned 49-cell adapted OpenTitan `prim_fifo_sync` image (`$adff` `$procdff$160`/`$procdff$155` WIDTH=2 ARST=00 POLARITY=0, `$procdff$150` WIDTH=1 ARST=1 POLARITY=0, and reset-less 16-bit `$dff` `$procdff$143` WIDTH=16): full four-state register-carrier shadow with asserted-reset `$dff` storage X preservation, full deasserted four-state transition, explicit unknown reset `.x`/`.z` conservative branch, and known-state step compatibility with `Gen.PrimFifoD2.step`." |
| **Proceed to stage 3?** | **Yes**, subject to the kill criteria in §6 and the contract lint + G2 skeleton typecheck (`contract.json`, `blueprint.md`, `sketches/Skeleton.lean`; skeleton exit 0 with `sorry` warnings only). |
| **Gate 1 RFC** | **Not needed**: additive new module `SilicaMine/Spec/PrimFifoXShadow.lean`; no existing frozen definition, theorem statement or generated file is modified. |
| **Publication** | **Prohibited** without explicit user approval: no new arXiv version, no Zenodo deposit, no external posting, no change to artifact-v1.6/Zenodo/alphaXiv metadata. |

## 2. Query log (dates, surfaces, results)

### Stage 1 live survey (2026-12-18, issue #115 comment; recorded here as Stage 1 evidence, not re-fabricated)

- **Local registry** `python3 scripts/mine_map.py check "<topic>" --external` on multiple
  queries: all **SIMILAR_EXISTS (exit 12)**, no `ALREADY_MINED` / `IN_PROGRESS`; reusable
  list = own targets only (`spec_yosys_prim_fifo`, `proto_sync_fifo`,
  `spec_yosys_fifo_param`, `spec_prim_fifo_observables`, `spec_x_reset_sticky`,
  `spec_x_reset_sync`, `spec_yosys_skid`, `spec_stateful_x_detector`, etc.).
- **arXiv API HTTP 200** topical queries:
  `all:"prim_fifo_sync"` = 0; `all:"OpenTitan" AND all:"Lean"` = 0;
  `all:"Yosys" AND all:"four-state"` = 0; `all:"X propagation" AND all:"Lean"` = 0;
  `all:"four-valued" AND all:"hardware" AND all:"Lean"` = 0;
  `all:"X-optimism" AND all:"theorem"` = 0; `all:"Yosys" AND all:"JSON" AND all:"Lean"` = 0;
  `all:"4-state" AND all:"Lean" AND all:"hardware"` = 0;
  `all:"four-state" AND all:"reset" AND all:"netlist"` = 1 (arXiv `2612.05161v2` InFormal:
  Rust/Btor2 FPV, two-state + reset rules + four-state contract, not a Lean netlist
  four-state shadow). Individual arXiv IDs resolved HTTP 200: `2612.18767` (Axilicon),
  `2607.16855` (Rtl2lean), `2607.27259` (CircuitProver), `2612.05355v3` (LeanHardware),
  `2502.19348v2` (Lööw, OOPSLA 2025).
- **OpenAlex HTTP 200**: IDs `W7251732894` (Axilicon), `W7169853664` (Rtl2lean),
  `W7172031334` (CircuitProver), `W7242543115` (LeanHardware), `W4409311309` (Lööw);
  topical `prim_fifo_sync Lean verification` count 0; `Yosys netlist four-state X Lean`
  count 23 (top unrelated); `OpenTitan Lean hardware verification` count 13 (no direct
  match); `Yosys JSON serialization formal semantics` count 15 (no direct match).
- **Crossref HTTP 200**: `10.1145/3622805` Chen et al. *The Essence of Verilog* (OOPSLA
  2023-10-16); `10.1145/3720484` Lööw *The Simulation Semantics of Synthesisable Verilog*
  (PACMPL 2025-04-09); `10.1145/3763084` Choi–Kim–Kang *Revamping Verilog Semantics for
  Foundational Verification* (PACMPL 2025-10-09; two-state/deductive verification, no
  four-state persistent X shadow).
- **GitHub authenticated code search**: `prim_fifo_sync language:Lean` = 0;
  `prim_fifo language:Lean` = 0; `OpenTitan language:Lean` = 1 (unrelated AES);
  `Yosys four-state language:Lean` = 0; `"four-state" "reset" "Yosys" language:Lean` = 0;
  `"X propagation" "Yosys" language:Lean` = 0; `FourState "reset" language:Lean` = 5
  (no netlist shadow). GitHub repo search: `prim_fifo_sync` = 0, `OpenTitan Lean` = 0,
  `Yosys Lean 4` = 8 (other unrelated/self-hosted projects).
- **Bounded negative evidence caveat**: zero-hit searches are bounded to the queried API
  surfaces and are not a proof of absence. Yosys 0.71 JSON serialization is part of the
  trusted-base description and is not used as novelty evidence.

### Stage 2 live spot-check and local verification (2026-12-18, this agent)

- Authenticated `gh api search/code` (read-only; live):
  `prim_fifo_sync language:Lean` = **0**;
  `FourState "prim_fifo" language:Lean` = **0**.
- Local `python3 scripts/mine_map.py check`:
  - `primFifoXShadow_known_step_compatible` = **CLEAR_TO_MINE (exit 0)**;
  - `primFifoXShadow_reset_keeps_storage_x` = **SIMILAR_EXISTS (exit 12)** — matches
    only the substrate `spec_yosys_prim_fifo` (#46 link), not a four-state shadow;
  - `prim_fifo_sync four-state X shadow storage dff reset` = **SIMILAR_EXISTS (exit 12)** —
    only own 2-state FIFO / Yosys / X-detector targets; no xshadow target.
  Exit-code convention verified in `scripts/mine_map.py`: 0 = CLEAR_TO_MINE,
  10 = ALREADY_MINED, 11 = IN_PROGRESS, 12 = SIMILAR_EXISTS. Name/string matches are not
  an absence proof; the direct prior-art check is §4 and the Stage 1 live log above.
- Pinned JSON re-measured locally (Python stdlib, no Yosys re-run):
  SHA-256 `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`;
  49 cells; census `$adff 3, $dff 1, $mux 11, $not 9, $and 7, $add 5, $eq 3, $sub 2,
  $mul 2, $neg 2, $shift 2, $shiftx 1, $or 1`; register cells:
  - `$flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$155` — `$adff`, WIDTH=2,
    ARST_VALUE=`00`, ARST_POLARITY=0 (Q nets `[32, 28]` = `rptr_wrap_cnt_q`);
  - `$flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$160` — `$adff`, WIDTH=2,
    ARST_VALUE=`00`, ARST_POLARITY=0 (Q nets `[35, 36]` = `wptr_wrap_cnt_q`);
  - `$procdff$150` — `$adff`, WIDTH=1, ARST_VALUE=`1`, ARST_POLARITY=0 (Q net `[65]` =
    `under_rst`);
  - `$procdff$143` — `$dff`, WIDTH=16, no ARST/reset parameter (D/Q 16-bit storage).
- Existing frozen files read-only:
  `SilicaMine/Spec/Gen/PrimFifoD2.lean` reset branch
  `{wptr := 0, rptr := 0, underRst := true, mem := s.mem}` and deasserted
  push/pop/mem update; `SilicaMine/Spec/YosysPrimFifo.lean` `primFifo_reset` holds
  memory; `SilicaMine/Spec/YosysNetlistXShadow.lean` (#70) is the two Yosys 0.33
  `skid_buffer` images (32 cells, four `$adff` each, no storage `$dff`). SHA-256 values
  recorded in `contract.json` `definitions_frozen`.

## 3. Pinned data binding and Stage 1 mandatory conditions

The contract binds to the measured image, not to an arbitrary array:

| Item | Value |
| --- | --- |
| JSON path | `research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json` |
| JSON SHA-256 | `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6` |
| Yosys | `0.71+164` (git sha1 `9e75a4385`, oss-cad-suite 2026-12-01) |
| Cells | 49 (`$adff 3`, `$dff 1`, `$mux 11`, `$not 9`, `$and 7`, `$add 5`, `$eq 3`, `$sub 2`, `$mul 2`, `$neg 2`, `$shift 2`, `$shiftx 1`, `$or 1`) |
| `$adff` wptr | `$flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$160`, WIDTH=2, ARST_VALUE=`00`, ARST_POLARITY=0 |
| `$adff` rptr | `$flatten\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$155`, WIDTH=2, ARST_VALUE=`00`, ARST_POLARITY=0 |
| `$adff` under_rst | `$procdff$150`, WIDTH=1, ARST_VALUE=`1`, ARST_POLARITY=0 |
| `$dff` storage | `$procdff$143`, WIDTH=16, **no ARST / reset parameter** |

Stage 1 mandatory conditions and how Stage 2 freezes them:

1. **Full deasserted 4-state transition + known-state compatibility (not reset-only
   headline).** `primFifoXShadowStep` defines the full deasserted branch (four-state
   push/pop via `and4`/`or4`/`not4`, pointer increment via `mux4`, storage-lane `mux4`
   update and push merge). The headline `primFifoXShadow_known_step_compatible` states
   that for every known shadow state and known reset port (`.zero`/`.one`), decoding after
   the four-state shadow step equals `Gen.PrimFifoD2.step` on the decoded state. The
   reset-only first lemma `primFifoXShadow_reset_keeps_storage_x` is retained as a leaf,
   not the headline.
2. **Pinned JSON SHA / cells / reset asymmetry binding.** `PrimFifoPin`,
   `primFifoD2Pin`, and the kernel-checked `primFifoD2_pin_binding` record the SHA, 49
   cells, all four cell names, widths, ARST values/polarities and
   `storageHasReset = false`. The reset constants `primFifoD2WptrArst` /
   `primFifoD2RptrArst` / `primFifoD2UnderRstArst` are used in the reset branch; the
   headline mentions `Gen.PrimFifoD2.step`.
3. **Reset port `.x`/`.z` semantics.** The reset port is `FourState`. Asserted `.zero`
   applies the `$adff` ARST values with `$dff` storage held; deasserted `.one` applies the
   full deasserted transition; `.x`/`.z` (any value outside `.zero`/`.one`) takes an
   explicit conservative all-`.x` branch, characterized by
   `primFifoXShadow_unknown_reset_all_x`, and the compatibility theorem explicitly
   restricts the reset port to `rst_n = .zero ∨ rst_n = .one`. No silent weakening.
4. **First lemma retained as leaf; vacuity witnesses.** `primFifoXShadow_reset_keeps_storage_x`
   keeps the Stage 0 probe statement. `primFifoXShadow_nonvacuous` gives a concrete
   `.x`-storage state preserved through reset with known pointer/`under_rst` ARST outputs,
   and an all-known state whose reset and deasserted steps remain all-known; additional
   witness obligations are in `contract.json` `acceptance.vacuity_witness`.
5. **Contract schema.** `contract.json` includes `nl_spec`, `formal.module/path/theorem/statement`,
   `definitions_frozen` with measured SHA-256s, `acceptance` (vacuity witness, ≥3 mutants
   plus reviewer independent mutant plan, crosscheck), and `budget`. Target statements
   contain no `sorry`/`admit`/`True`/`False`.

## 4. Prior-art table

| # | Work | Identifier / URL | Establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| 1 | Own #46 `opentitan-fifo`: `Gen/PrimFifoD2` / `YosysPrimFifo` | issue #46; `SilicaMine/Spec/Gen/PrimFifoD2.lean`, `SilicaMine/Spec/YosysPrimFifo.lean` | 2-state generated model + link from the pinned 49-cell JSON; `primFifo_reset` holds `mem` in reset branch | 2-state only; no four-state X carrier, no `$adff`/`$dff` X shadow, no deasserted 4-state push/pop/mux and no `$dff` X preservation theorem. It is the **compatibility target / substrate**, not the claim. |
| 2 | Own #70 `yosys-netlist-xshadow`: `YosysNetlistXShadow` | issue #70; `SilicaMine/Spec/YosysNetlistXShadow.lean` | Cell-level four-state shadow of two 32-cell Yosys 0.33 `skid_buffer` images (four `$adff` each), `xTaintCountW` control-vs-data fan-out | Different images/cells (no `$dff` storage), no OpenTitan `prim_fifo_sync`, no generated `Gen.PrimFifoD2.step` compatibility, no reset-less storage X boundary. |
| 3 | OpenTitan `prim_fifo_sync` RTL at commit `d1ab82dc` | lowRISC/opentitan; adapted netlist JSON pinned here | `$adff` pointers/`under_rst` and reset-less `$dff` storage structure in the adapted image | RTL source/netlist image only; no Lean four-state shadow theorem; the claim is about this adapted 49-cell JSON image (patch + shim trusted base). |
| 4 | Axilicon (`arXiv:2612.18767`, Kayarabettu, 2026-12-11; OpenAlex `W7251732894`) | live arXiv/OpenAlex Stage 1 | Yosys netlist→Lean execution model, cell differential test, fixed-instance 2-state FIFO/AXI properties | Undefined values are free-input two-state over-approximation; no persistent four-state X shadow and no reset-less `$dff` storage vs reset `$adff` theorem. |
| 5 | Rtl2lean `2607.16855`, CircuitProver `2607.27259`, LeanHardware `2612.05355v3`, InFormal `2612.05161v2` | live arXiv Stage 1 | Generated-model theorem infrastructure, reusable libraries, RTL/FPV tooling | Not a four-state persistent X shadow of a pinned Yosys `prim_fifo_sync` image; InFormal's four-state contract is Btor2/Rust FPV, not Lean netlist shadow. |
| 6 | Chen et al. OOPSLA 2023 `10.1145/3622805`; Lööw PACMPL 2025 `10.1145/3720484`; Choi–Kim–Kang `10.1145/3763084` | live Crossref Stage 1 | Four-state Verilog operational/simulation semantics; 2-state foundational verification | General semantic foundations; no machine-checked abstraction/compatibility theorem for this pinned generated netlist and no `$dff` reset-preservation artifact. |
| 7 | Sutherland DVCon 2013; Greene–Salz–Booth SNUG 2012; X-optimism methodology | Stage 1 / earlier repo G0 records | X-optimism taxonomy/removal recipes | Methodology/tutorial, not a kernel-checked pinned-netlist shadow theorem. |
| 8 | Own #23/#30/#34 Yosys JSON translation validation, `spec_yosys_fifo_param`, `spec_fifo_depth_harness`, `proto_sync_fifo` | local registry | 2-state Yosys JSON links, schema checks, width/depth validation, abstract FIFO protocol | No four-state X, no pinned OpenTitan cell-level shadow and no `$adff` vs `$dff` reset-asymmetry theorem. |
| 9 | Own #14/#53/#67/#73/#85/#87/#89/#90/#95/#96/#99/#100 X-detector/boundary artifacts | local registry / `mine_map` | `FourState`/`xStep`/`xDet`, sticky X persistence, boundary-specific `LatencyRefines` obstructions | These use abstract `XState`/`XStateW` register models, not a pinned OpenTitan 49-cell netlist image; none defines `Gen.PrimFifoD2.step` compatibility or the `$adff` reset vs reset-less `$dff` storage split. |

## 5. Scope / out-of-scope

**In scope (additive only):** one new Lean module `SilicaMine/Spec/PrimFifoXShadow.lean`;
frozen pin metadata and four-state shadow of the pinned image's register carriers
(`wptr`, `rptr`, `underRst`, 2×8-word storage); full asserted/deasserted/unknown-reset
transition; first reset-preservation leaf, deasserted taint/hold/push leaves, pinned
binding theorem, known-state compatibility headline, non-vacuity witness; Stage 3
audit (vacuity, ≥3 mutants + reviewer-authored independent mutant, stdlib crosscheck).

**Out of scope / non-claims:** no full Verilog X semantics (no Z strength, tri-state
resolution, multiple drivers, gate/transport delay, event scheduling, IEEE-1800
conformance); no new RTL parser, emitter, pin or Yosys re-run; the claim is about the
adapted checked-in 49-cell JSON image (patch + shim + Yosys JSON serialization are
trusted base), not a byte-identical upstream compile; no symbolic `Depth`/`Width`,
`Pass=1`, `Secure=1`, `NeverClears=1`, `clr_i=1`, first `under_rst` cycle, output
timing, synthesis or resource claim; no `bv_decide`/`native_decide`; no input-port
four-state injection claim (sampled `FifoInput` controls/data are the known two-state
ports of the generated model; X lives on the register carriers and reset port); no
change to any frozen definition/theorem or the 49-cell JSON; no publication without
explicit user approval.

## 6. Falsifier / kill criteria (frozen at Stage 2 G0)

1. **F1 (abstract-array reduction / no pinned content).** If the headline or leaf
   theorems can be reduced to an arbitrary `Fin 2 → Fin 8 → FourState` array `xHold`
   re-application without using the pinned cell/reset asymmetry or `Gen.PrimFifoD2.step`,
   kill and demote to an engineering note.
2. **F2 (compatibility failure).** If `primFifoXShadow_known_step_compatible` cannot be
   proved (the deasserted four-state shadow does not decode to `Gen.PrimFifoD2.step` on
   known states, or the reset/unknown branches break it), stop and report — do not freeze
   an isolated model.
3. **F3 (frozen edit / new pin / full semantics).** If Stage 3 requires editing any
   frozen file or the 49-cell JSON, adding a new pin/Yosys re-run, or full Verilog
   X/Z/multiple-driver/delay/scheduling semantics, stop and escalate.
4. **F4 (reset asymmetry triviality).** If the `$dff` storage reset-preservation theorem
   becomes only a generic `x := x` field-update unfold with no reference to the pinned
   cell parameters or ARST-vs-no-reset distinction (e.g., reset branch also clears or
   rewrites storage in a way that is not checked against the pinned parameters), kill.
5. **F5 (unknown reset silently weakened).** If `.x`/`.z` reset-port behavior is silently
   equated with `.zero` or `.one` instead of the explicit conservative branch and the
   known-reset scope in the compatibility statement, kill/rework.
6. **F6 (missing witnesses/audit).** If no concrete non-vacuity witness exists (`.x`
   storage preserved; all-known reset/deasserted known), or mutants are not killed, or
   the standard-library crosscheck cannot verify the pinned SHA/cell census/parameters
   and shadow behavior, kill.
7. **F7 (prior-art duplicate).** If a live re-check finds a mechanized four-state X
   shadow of a pinned `prim_fifo_sync` netlist with reset-less `$dff` preservation and
   generated-step compatibility, abort as DUPLICATE and retract the novelty claim.
8. **Escalation/fallback**: 3 consecutive compile retries without progress on one lemma
   → `STUCK: <file> <lemma> <error>` to Geologist/Foreman; keep the closed prefix, never
   weaken a frozen signature.

## 7. Decision

**G0 PASS — NOT DUPLICATE; classification REFORMALIZATION / artifact-library extension
of #46 + #70.** No direct external duplicate in the queried surfaces (bounded negative
evidence); exact remaining gap and kill criteria frozen above. Stage 2 artifacts
`contract.json`, `blueprint.md` and `sketches/Skeleton.lean` are committed on `main`;
contract lint and G2 skeleton typecheck must pass before Stage 3 begins (label moves to
`stage:3-mining`).

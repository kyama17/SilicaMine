# G0 novelty check: `yosys-netlist-xshadow` — cell-level X-shadow of pinned Yosys netlist images + W=2 control-fan-out taint count

- **Task id**: `yosys-netlist-xshadow` (issue [#70](https://github.com/kyama17/SilicaMine/issues/70))
- **Date**: 2026-12-10
- **Source**: issue #70, Stage 0 (4 candidates, C1+C2 recommended) and Stage 1 survey (**CONDITIONAL PASS**, live API results + 4 caveats). Both comments read with `gh issue view 70 --comments`.
- **Public claim (one sentence)**: using the already-checked-in Yosys 0.33 netlist images (32-cell `skid_buffer` at `DATA_W = 1` SHA `71ebba82…` and at `DATA_W = 2` SHA `7d871c15…`) **only as pinned substrates**, add an additive Lean module that shadows their `$adff` registers and control muxes with the existing frozen 4-state algebra (`FourState` / `and4` / `or4` / `not4` / `mux4` / `xStep` / `xDet` / `xTaintCountW`), proves an X held in the pinned main-valid `$adff` persists for one deasserted-reset shadow step, and proves that an X on a control mux select taints **both** `W = 2` data lanes (`xTaintCountW = 2`) whereas an X on one data bit taints only that lane (`= 1`) — **not** a full Verilog 4-state semantics and **not** a new mathematical theorem.
- **Scope decision**: this task is an **extension of the already-merged `spec_yosys_skid` substrate**, not a re-mining of it. The target names are renamed so they cannot collide with that registry target (§3).

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE.** The live queries below found 4-state semantics, 2-state formalisations, X-optimism methodology and Yosys→Lean links, but **no machine-checked statement tying an injected X to a named cell of a checked-in netlist, nor a width-indexed control-vs-data taint count**. |
| **Classification** | **REFORMALIZATION / artifact-library extension** of Paper 8's `xfree-semantics` and of the `spec_yosys_skid` / `spec_yosys_skid_param` links. **No mathematical novelty, no general arbitration novelty, no agent-procedure novelty claimed.** |
| **Value statement** | Value is the *certainty* that the cell-level X claim closes additively without weakening the 42 Paper 8 theorems or the existing Yosys link theorems — not the size of the result (Morihata-lab memo). |
| **Exact remaining gap** | "Pinned 32-cell netlist cell (not an abstract register) carries an X across one deasserted-reset shadow step; a pinned control mux select X fans out to all `W = 2` data lanes while a single data-bit X stays in one lane, with kernel-checked `xTaintCountW` witnesses." |
| **Proceed to stage 3?** | **Yes**, subject to the 7 kill criteria in §6. The Stage-1 conditional caveats are carried forward as *bounded negative evidence*, not as positive novelty evidence. |
| **Publication** | **Prohibited**: no new arXiv version, no Zenodo deposit, no external posting without explicit user approval. Paper wording correction in §7 is recorded as a **candidate only** and is not executed by this Stage 2 task. |

### One-sentence falsifier

**If either first lemma reduces to the frozen 1-bit `xHold_step` / `xMux_sound` with no reference to the pinned cell identity or the checked-in JSON, or if the same fan-out count can be proved in the abstract `Fin 2` skid model with the netlist removed, the claim is killed and demoted to an engineering note in Paper 8.**

## 2. Query log (exact queries, dates, URLs, statuses)

All calls below were executed **2026-12-10** from `/tmp/opencode` with Python `urllib` (no cached browser results). Stage-1 results are labelled `STAGE-1` and were not fabricated here.

| # | Source | Exact query / endpoint | Result (live) |
| --- | --- | --- | --- |
| Q1 | arXiv API `export.arxiv.org/api/query` | `search_query=all:"X-propagation" AND all:"netlist"&max_results=5` → <http://export.arxiv.org/api/query?search_query=all%3A%22X-propagation%22+AND+all%3A%22netlist%22&max_results=5> | `totalResults=0`, ids `[]` — **zero hit (bounded negative)** |
| Q2 | arXiv API | `all:"X-propagation" AND all:"netlist" AND all:"Lean"` | `totalResults=0`, ids `[]` — zero hit |
| Q3 | arXiv API | `all:"four-valued" AND all:"Verilog" AND all:"refinement"` | `totalResults=0`, ids `[]` — zero hit |
| Q4 | arXiv API | `all:"stateful" AND all:"X" AND all:"detector" AND all:"width"` | **`totalResults=194`**; top 5 `2201.10796v2`, `2607.07446v1`, `2503.11015v1`, `2410.05736v1`, `1505.02559v1` — all particle/X-ray spectroscopy (X(3872), Zc(3900), …), **not zero and all noise**. Stage 1 recorded 7 noise hits for this string; the discrepancy is recorded as a caveat, not resolved. |
| Q5 | arXiv API `id_list=2612.05355,2612.05161,2607.16855,2607.27259` | <http://export.arxiv.org/api/query?id_list=2612.05355,2612.05161,2607.16855,2607.27259> | 4 titles confirmed: LeanHardware (v2), InFormal (v2), Rtl2lean (v1), CircuitProver (v1) |
| Q6 | arXiv HTML full text | <https://arxiv.org/html/2612.05355v2> | VERIFIED page (235,287 bytes); term counts after tag stripping: `two-state` **0**, `four-state` **0**, `X/Z` **0**, `unknown` **0**, `word-level` 2, `LeanRTL` 21, `bit-vector` 1 → the repo's "two-state / no X/Z carrier" attribution is **not in the published text** (caveat C1) |
| Q7 | Crossref REST | `https://api.crossref.org/works/10.1145/3720484` | VERIFIED: Lööw, *The Simulation Semantics of Synthesisable Verilog*, published 2025-04-09 |
| Q8 | Crossref REST | `https://api.crossref.org/works/10.1145/3763084` | VERIFIED: *Revamping Verilog Semantics for Foundational Verification*, published 2025-10-09; abstract 1,122 chars contains **no** `2-state` and no `X` token (caveat C2) |
| Q9 | Crossref REST | `https://api.crossref.org/works/10.1145/3622805` | VERIFIED: Chen et al., *The Essence of Verilog*, published 2023-10-16 |
| Q10 | OpenAlex REST | `filter=title_and_abstract.search:netlist X shadow four-valued detector&per-page=3` → <https://api.openalex.org/works?filter=title_and_abstract.search:netlist%20X%20shadow%20four-valued%20detector&per-page=3> | `meta.count=0`, no results |
| Q11 | OpenAlex REST (STAGE-1) | `fulltext.search:stateful X detector netlist formal verification` | `count=23`, all noise (particle detectors, HW-fuzzing surveys) — **not zero** (caveat C4) |
| Q12 | DVCon Proceedings (STAGE-1) | <https://dvcon-proceedings.org/document/im-still-in-love-with-my-x-but-do-i-want-my-x-to-be-an-optimist-a-pessimist-or-eliminated> | metadata only (author/title/year/venue); PDF body not re-fetched in this pass (caveat C3) |
| Q13 | `mine_map.py` (local + external scan) | `python3 scripts/mine_map.py check "yosysSkid_xshadow_adff_hold" --external` | **ALREADY_MINED (exit 10)** — matches **only** `spec_yosys_skid` (the substrate), see §3 |
| Q14 | `mine_map.py` | `python3 scripts/mine_map.py check "yosysSkid_x_control_fanout_w2" --external` | **ALREADY_MINED (exit 10)** — same substrate match |
| Q15 | `mine_map.py` | `python3 scripts/mine_map.py check "netlistXShadow_adff_hold" --external` | **CLEAR_TO_MINE (exit 0)** |
| Q16 | `mine_map.py` | `python3 scripts/mine_map.py check "xControlFanoutW_w2" --external` | **CLEAR_TO_MINE (exit 0)** |
| Q17 | `mine_map.py` | `python3 scripts/mine_map.py check "netlist x-shadow pinned Yosys cell X shadow control fanout count" --external` | **SIMILAR_EXISTS (exit 12)**; related targets only (`spec_yosys_skid_param`, …) |
| Q18 | `mine_map.py` | `python3 scripts/mine_map.py check "netlist X-shadow pinned Yosys cells xHold xDet adff hold" --external` | **SIMILAR_EXISTS (exit 12)**; 14 related/reusable targets, no xshadow target |
| Q19 | `lemma_index.json` (local) | search `xHold_step`, `xStep`, `xRun`, `xReset`, `xDet`, `xDet_sound`, `xMux_sound`, `xMux_false_positive`, `mux4_same`, `xTaintCountW`, `xTaintCountW_pos_of_x`, `xStepW`, `xRunW`, `xSticky_until_clear_width` | all reuse APIs exist in `StatefulXDetector.lean` / `XOptimismCheck.lean` / `StatefulXDetectorWidth.lean`; **no** candidate theorem name present |

`python3 scripts/mine_map.py check` exit-code convention verified in `scripts/mine_map.py:754-770`: 0 = CLEAR_TO_MINE, 10 = ALREADY_MINED, 11 = IN_PROGRESS, 12 = SIMILAR_EXISTS.

## 3. Resolving `ALREADY_MINED (exit 10)` (mandatory Stage-1 item)

The two Stage-1 `first_lemma` names returned ALREADY_MINED because of a **lexical name collision**, not because the new result exists:

```
$ python3 scripts/mine_map.py check "yosysSkid_xshadow_adff_hold" --external
Query  : yosysSkid_xshadow_adff_hold
Verdict: ALREADY_MINED (exit 10)
Matching targets:
  - [VERIFIED] spec_yosys_skid (...) (14 theorems, 0 sorry)
    theorems: yosysSkid_step, yosysSkid_reset, yosysSkid_init, yosysSkid_out,
              yosysSkid_one_step, yosysSkid_run, yosysSkid_trace, yosysSkid_inv
EXIT=10
```

Cause (`scripts/mine_map.py:710-722`): `hay_exact` includes the `Path(lean_path).stem`; the stem `YosysSkid` of `SilicaMine/Spec/YosysSkid.lean` is a ≥4-character substring of the query `yosysSkid_…`, so the existing *substrate* is classified as an exact target. The existing target's theorems (`yosysSkid_*`) contain no X-shadow or fan-out statement — exactly the Stage-1 finding.

**Resolution**: rename both names (no `yosysSkid_` prefix) and explicitly scope the work as an **additive extension of `spec_yosys_skid`**:

```
$ python3 scripts/mine_map.py check "netlistXShadow_adff_hold" --external
Verdict: CLEAR_TO_MINE (exit 0)
No existing proof or active worktree conflict found. Clear to mine!
$ python3 scripts/mine_map.py check "xControlFanoutW_w2" --external
Verdict: CLEAR_TO_MINE (exit 0)
```

Frozen names are therefore `netlistXShadow_adff_hold` (enabling bridge, C1) and `xControlFanoutW_w2` (novelty core, C2). The broader NL queries still return `SIMILAR_EXISTS` (exit 12) — expected and acceptable for an extension: the reuse targets are listed in the blueprint's L0/L1. **No ALREADY_MINED remains for the new claim itself**; G0 therefore does not abort as DUPLICATE.

## 4. Prior-art table (API-verified, 2026-12-10 or Stage-1-labelled)

| # | Work | Identifier / URL | Establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| 1 | Sutherland, *I'm Still In Love With My X!* | DVCon 2013, Q12 URL | X-optimism/pessimism taxonomy, removal recipes | Methodology/tutorial; no mechanised theorem, no named netlist cell, no width-indexed count. **Metadata only** in this pass (C3). |
| 2 | Lööw, *The Simulation Semantics of Synthesisable Verilog* | DOI 10.1145/3720484 (Q7), arXiv 2502.19348 | 4-value **simulation** semantics | Semantics only; no 4→2 abstraction, no X-shadow of a pinned netlist, no `xTaintCountW`. |
| 3 | Chen et al., *The Essence of Verilog* (λV) | DOI 10.1145/3622805 (Q9), OpenAlex W4387667081 | Tractable tested 4-value operational semantics | No abstraction theorem to a detector, no Yosys JSON, no cell-level claim. |
| 4 | Choi–Kim–Kang, *Revamping Verilog Semantics* | DOI 10.1145/3763084 (Q8) | Rocq least-fixpoint semantics, foundational verification | Value domain is 2-state (`SZ`); **no X/Z carrier** (detail is repo-internal, not Crossref abstract — C2). |
| 5 | Lööw, *Lutsig* | DOI 10.1145/3437992.3439916, OpenAlex W3121710465 | Verified Verilog→circuit compiler in Coq | Discards 4 values for 2-state + nondeterminism; fixed-width type declarations. |
| 6 | Rtl2lean / CircuitProver | arXiv 2607.16855 / 2607.27259 (Q5) | Generated-model theorems, reusable circuit lemma library | Theorems about generated models/agents, not about an injected X on a named cell of a checked-in netlist. |
| 7 | InFormal | arXiv 2612.05161 (Q5) | FPV verdicts `proven / cex / vacuous / not modeled` | Tool verdicts; rationale for G4 vacuity only, not the claimed theorem. |
| 8 | LeanHardware | arXiv 2612.05355v2 (Q5/Q6) | Deterministic Verilog→LeanRTL parser, unbounded refinement over 329 designs | Published text describes **word-level LeanRTL** and does not mention an X/Z carrier (Q6); "two-state" is **our inference** (C1). |
| 9 | claimcheck | arXiv 2610.17358 | `compile ≠ faithful`, reverse translation, independent judge | Prior art for the audit design, explicitly **not** counted as novelty (Stage-1 decision). |
| 10 | Own prior work: `spec_yosys_skid`, `spec_yosys_skid_param`, `spec_stateful_x_detector(_width)` | Q13–Q18, `research/tasks/{yosys-translator,yosys-param,x-stateful-width}/` | 2-state Yosys link, width law, 1-bit and `∀ W` X detector | These are the **substrate and reused API**; none names a netlist cell as an X carrier or states control-vs-data fan-out. |
| 11 | Bounded negative search | Q1–Q4, Q10, Q11 | No "X-propagation ∧ netlist" / "four-valued ∧ Verilog ∧ refinement" / "netlist X shadow …" hits at the queried scope | **Not a completeness proof**; Q4 and Q11 are noisy and non-zero. A later live re-check can still trigger kill #6. |

## 5. Scope / out-of-scope

**In scope (additive only):** one new Lean module `SilicaMine/Spec/YosysNetlistXShadow.lean`; frozen pin records naming the checked-in JSON SHAs and the `$adff` / control-mux cell identities; a 4-state shadow of the **pinned image's** register/data fields using the frozen `and4/or4/not4/mux4/xStep/xDet/xTaintCountW` API; the two first lemmas and their W=2 non-vacuity witnesses; G4 audit (vacuity, killed mutants, stdlib crosscheck); one additive results/limitations paragraph in `papers/xfree-semantics/main.tex`.

**Out of scope / non-claims:** no full Verilog X semantics (Z strength, tri-state resolution, multiple drivers, gate/transport delay, event scheduling, IEEE-1800 conformance); no new RTL parser or emitter; no new pin, no Yosys re-run; no synthesis/timing/X-optimism-removal claim; no general arbitration novelty; no `bv_decide` / `native_decide` / MetaM trusted tactics; no weakening or editing of the 42 Paper 8 theorems (9 + 23 + 10), the Yosys link theorems, or any frozen `def`; no change to author/licence/theorem counts; **no new arXiv/Zenodo version or any external publication without user approval**.

## 6. Falsifier / kill criteria (all 7, frozen at G0, from the Stage-1 comment)

1. The shadow theorem reduces to general `xRun` / `xStep` **with no reference to the pinned cell identity or checked-in JSON** → kill, demote to engineering note.
2. The accepted cells contain **no X path** (the `$adff` D-cones and control mux selects cannot carry X) → kill.
3. The claim needs **Z strength, multiple drivers or delay** beyond the frozen `FourState` algebra → kill / cut scope.
4. The W=2 fan-out count also holds in the **abstract skid model with the netlist removed** (netlist contributes nothing) → kill novelty core.
5. For all pins the control selects are **one-hot and X-unreachable** → kill (no reachable X select).
6. There is **no `W = 0` refusal witness** / no non-vacuity witness → kill (the manifest's `skid_w0_refused.json` SHA `2f6fc131…` is the evidence).
7. Any of the **42 Paper 8 theorems or frozen definitions must change** → hard reject.
8. (Prior-art kill) A live re-check finds a mechanised "cell-level netlist X-shadow / control-fan-out count" theorem → abort as DUPLICATE.

**Escalation/fallback**: 3 consecutive compile retries without progress on one lemma → `STUCK: <file> <lemma> <error>`; keep the closed prefix, drop the unproved layer from the headline; never weaken a frozen signature.

## 7. Unresolved evidence caveats (carried from Stage 1, explicitly not positive evidence)

1. **LeanHardware "two-state" is a repo-internal inference, not paper text.** Q6: the full v2 HTML has 0 occurrences of `two-state`, `four-state`, `X/Z`, `unknown`; it does contain `word-level` (2) and `LeanRTL` (21). Treat the attribution as our interpretation only.
2. **Choi "2-state / no X" is not in the Crossref abstract.** Q8: DOI 10.1145/3763084 metadata/abstract verified, but the `SZ := (Z,width,signed)` two-state detail comes from the repo's earlier paper-text reading, not from the Crossref abstract.
3. **Sutherland DVCon'13 is metadata-only.** Q12: author/title/year/venue verified via the proceedings archive; the PDF body was not re-fetched in this G0 pass (an earlier G0 recorded HTTP 200). No new claim is based on its detailed recipes.
4. **The searches are noisy, not zero.** Q11 OpenAlex `fulltext.search` count 23 (all particle-detector / HW-fuzzing noise); Q4 arXiv re-check count 194 (top hits X(3872) etc.). Q1–Q3 and Q10 are zero at the queried scope, but this is bounded negative evidence only.

**Paper-wording correction (candidate, not executed here):** wherever Paper 7 / Paper 4 / Paper 8 currently say "two-state parser and has no X/Z carrier", the wording should be softened to **"published text describes word-level LeanRTL and does not mention an X/Z carrier — our inference"**. This Stage 2 task only records the correction; any manuscript edit belongs to Stage 3/4 with independent review.

## 8. Decision

**G0 PASS — NOT DUPLICATE, REFORMALIZATION / artifact-library extension of `spec_yosys_skid`.** The Stage-1 ALREADY_MINED collision is resolved by renaming (§3). Contract, blueprint and ledger row are frozen here; §6 is the exit criterion. Stage 3 may begin only after the contract lints clean and `sketches/Skeleton.lean` typechecks with `set_option autoImplicit false`.

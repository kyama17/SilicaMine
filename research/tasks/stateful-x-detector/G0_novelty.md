# G0 novelty check: `stateful-x-detector` — stateful, kernel-checked X-taint detection beyond Paper 8's 1-bit skid buffer

- **Task id**: `stateful-x-detector` (issue [#53](https://github.com/kyama17/SilicaMine/issues/53))
- **Date**: 2026-12-04
- **Source**: issue #53 "[theme] 状態を持つ X 判定器（Paper 8 強化・案 A 並行レーン）",
  Stage-1 comment <https://github.com/kyama17/SilicaMine/issues/53#issuecomment-7410940263>
- **Model base (frozen, hashes measured 2026-12-04)**:
  `SilicaMine/Spec/XFreeRefinement.lean`
  (SHA-256 `a1667ac4e87ce921312975710b28eb5b270c2a412f1ee8be2a24e6f586f3390a`),
  `SilicaMine/Spec/XOptimismCheck.lean`
  (SHA-256 `d6456b5f12ea6ad477457dd95264d83d0dccc6c7cc73e31be57c255a6d1c375b`),
  `papers/xfree-semantics/main.tex`
  (SHA-256 `244818000bd5e440c2ba8b5a6484fa6e015d25ae0eba909ab923eccc2ad3ade0`).
- **Toolchain**: `leanprover/lean4:v4.36.0` (`lean-toolchain`), Mathlib `v4.36.0`
  (`lake-manifest.json` `inputRev`). New module: `SilicaMine/Spec/StatefulXDetector.lean`.

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION** — pure Lean 4 tooling/artifact; no mathematical novelty claimed |
| Headline claim | A **stateful, kernel-checked X-taint detector** with (i) multi-cycle X hold, (ii) a reset-uninitialized (`underRst`) boundary, and (iii) control-mux X-optimism soundness plus a concrete false-positive witness — a strict strengthening of Paper 8's **1-bit, data-only, expression-layer** 32 theorems |
| Explicit non-claim | **Not** a new Verilog X semantics: no `Z` strength, no multiple drivers, no gate/transport delay, no scheduling, no IEEE-1800 conformance |
| Duplicate? | **No.** API searches found X-optimism *methodologies*, *tools* and *static analysers*, but no machine-checked soundness theorem for a detector with sequential X hold |
| Novel content | The **sequential invariant** (X enters a register and persists until cleared), the **local reset-uninitialized flag** and the exact cycle at which `taint_sound` becomes usable, and the **mux false-positive witness** (X select, equal known branches) |
| `mine_map.py check "stateful X detector" --external` | **CLEAR_TO_MINE** (exit 0), measured 2026-12-04; no existing proof, no MINE lock, no worktree conflict |
| Proceed to Stage 3? | **Yes**, subject to the falsifier in §6 |

The baseline is 32 theorems (`XFreeRefinement` 9 + `XOptimismCheck` 23, matching Paper 8 §5).
All new theorems are **additive**; neither module's signatures are weakened. The new
module imports only the X modules (`XFreeRefinement → Spec.RtlSkid → Protocol.SkidBuffer`
and `XOptimismCheck`), never `PrimFifoD2` / `YosysPrimFifo`: `underRst` is a fresh local
`Bool`, borrowing OpenTitan's *vocabulary* only, so no `Rtl`/`Yosys` dependency is dragged in.

## 2. Query log (live APIs, 2026-12-04)

| # | Source / endpoint | Query | Result |
| --- | --- | --- | --- |
| 1 | `scripts/mine_map.py check --external` | `stateful X detector` | `CLEAR_TO_MINE`, exit 0 |
| 2 | Crossref `api.crossref.org/works/10.1145/3622805` | λV DOI | *The Essence of Verilog: A Tractable and Tested Operational Semantics for Verilog*, PACMPL (OOPSLA 2023), published 2023-10-16 |
| 3 | Crossref `api.crossref.org/works?query.title=X-Optimism Elimination during RTL Verification` | Greene–Salz–Booth SNUG'12 | No DOI for the SNUG'12 paper; nearest hit is `10.2991/icmra-15.2015.75`, *Eliminate the X-Optimization during RTL Verification*, ICMRA 2015 — again a methodology paper |
| 4 | OpenAlex `api.openalex.org/works?search=Qihe%20X-optimism%20RTL` | Qihe | exactly 1 hit: `10.48550/arxiv.2601.11408`, *Qihe: A General-Purpose Static Analysis Framework for Verilog* (2026) |
| 5 | `export.arxiv.org/api/query?id_list=2601.11408` | arXiv record | API returned `Rate exceeded`; identity/title confirmed via OpenAlex (#4) instead |
| 6 | `curl -L -o /dev/null -w '%{http_code}'` on Sutherland DVCon'13 PDF | <http://sutherland-hdl.com/papers/2013-DVCon_In-love-with-my-X_paper.pdf> | HTTP 200, `application/pdf`, 181232 bytes (redirects to `https://`) |
| 7 | same on DVCon formal-app PDF | <https://dvcon-proceedings.org/wp-content/uploads/practical-approach-using-a-formal-app-to-detect-x-optimism-related-rtl-bugs.pdf> | HTTP 200, `application/pdf`, 735480 bytes |
| 8 | GitHub code search API (`gh api search/code`) | `SkidInput4 language:Lean` | **0** results — no other Lean four-state skid detector |
| 9 | GitHub code search API | `FourState XState language:Lean`, `xDet language:Lean` | 6 / 505 hits, all false positives (group-theory / cryptosystem files, e.g. `YoshXDet.lean`); no Verilog X detector |
| 10 | GitHub code search API | `stateful X detector theorem language:Lean` | 4 unrelated hits; **no** mechanised stateful X-taint theorem |
| 11 | OpenAlex `search=stateful X optimism detector formal theorem` | broad gap probe | 11 hits, all off-topic (bandit optimism, AI safety, dashboards) |

The searches are deliberately scoped to the *claim*: "first four-state semantics" is false
(λV and later works already have one). The gap is "**machine-checked soundness of a detector
whose state carries X across cycles**", and nothing in #2–#11 closes it.

## 3. Prior art and the exact gap

| Work | Venue / year | DOI / URL | What it establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| Sutherland, *In Love with My X* | DVCon 2013 | <http://sutherland-hdl.com/papers/2013-DVCon_In-love-with-my-X_paper.pdf> (HTTP 200) | X-optimism taxonomy (X-caused branch/loop optimism) and removal recipes | Methodology/tutorial; no formal model, no Lean theorem, no sequential detector |
| Greene–Salz–Booth, *X-Optimism Elimination during RTL Verification* | SNUG 2012 | cited as ref[13] of the DVCon'13 paper; no DOI in Crossref (nearest: `10.2991/icmra-15.2015.75`) | Simulation-based X-optimism elimination flow | Tool flow, not a mechanised soundness statement; no state invariant |
| Chen et al., λV / *The Essence of Verilog* | OOPSLA 2023 | `10.1145/3622805` | Tractable 4-value operational semantics, tested against Icarus | Defines 4-state *execution*; no detector, no abstraction theorem, no stateful hold, no Lean artifact |
| Qihe | 2026 | `10.48550/arxiv.2601.11408` (OpenAlex-verified) | General-purpose static analysis framework for Verilog | Static analysis (tool, not a kernel-checked theorem); no sequential X-taint invariant |
| DVCon, *Practical approach using a formal app to detect X-optimism related RTL bugs* | DVCon | <https://dvcon-proceedings.org/wp-content/uploads/practical-approach-using-a-formal-app-to-detect-x-optimism-related-rtl-bugs.pdf> (HTTP 200) | Formal-app bug detection for X-optimism | Application/tool report; soundness is trusted, not mechanically proved; no reusable theorem |
| SilicaMine `XFreeRefinement` + `XOptimismCheck` | this repo, 2026 | — | 32 theorems: 4-state→2-state abstraction; `Dom = {cst false, cst true, taint, top}` checker soundness (`taint_sound`, `muxA_sound`) at the **expression layer**; 1-bit `SkidInput4` / `RtlSkidState4` | The baseline to strengthen: 1-bit, data-only, expression-only, no register history, no reset boundary, no mux false-positive witness at state level |
| `Spec/Gen/PrimFifoD2`, `Spec/YosysPrimFifo` | this repo | — | Have an `underRst` notion | Importing them would pull `Rtl`/`Yosys`; vocabulary only is borrowed, with a fresh local flag |

**Exact remaining claim (frozen here).** For a one-bit four-valued state
`XState` with a local reset-uninitialized flag:

1. **hold**: `xHold_step` and its two-or-more-cycle lift `xRun_hold` — once the register is
   `.x`, every later cycle of `xRun` is `.x` until an explicit clear; this is a *sequential*
   invariant, not an expression-table fact;
2. **reset boundary**: `xReset` makes `reg = .x` with `underRst = true`, `xStep` deasserts
   it, and `xRst_x_optimism` states exactly where optimism is justified and when
   `taint_sound` becomes applicable;
3. **control mux**: `xMux`/`xMuxA_sound` reuse the existing `muxA_sound` on a stateful
   detector, and `xMux_false_positive` exhibits an X select over **equal known branches**
   (`mux4 .x .one .one = .one`) where the detector returns `.top` although the concrete
   value is X-free;
4. **audit**: concrete-state vacuity, three mutants, and a stdlib-only independent
   `xRun` re-implementation (`scripts/crosscheck/stateful-x-detector.py`).

The contribution is the *certainty* that these stateful facts are kernel-checked in pure
Lean 4 with zero external tools, not the size of the facts.

## 4. First lemma (Stage-1 correction frozen)

Issue #53's sketch omits the input argument and uses an undefined `X`/`MaybeX`. Stage 1
corrected it; the frozen form is:

```lean
theorem xHold_step (s : XState) (i : SkidInput4) (h : s.reg = .x) :
    (xStep s i).reg = .x := by simp [xStep, h]
```

`.x` is the `FourState.x` constructor (uppercase `X` does not elaborate). Feasibility:
`xStep.reg` is defined by `if s.reg = .x then .x else i.inData`, so `simp [xStep, h]` closes
the goal; the multi-cycle lift `xRun_hold` is one `simp [xRun, xStep, h]` after unfolding
the `Nat.succ` equation of `xRun`. `XState`/`xStep`/`xRun`/`xDet` are currently **undefined**
in every `.lean` file in the repository (Stage 1 grep: 0 hits; confirmed by GitHub code
search #8), so there is no name collision.

## 5. Non-claims

- **No new Verilog X semantics.** No `Z` strength, no tri-state resolution, no multiple
  drivers, no gate/transport delay, no event scheduling, no IEEE-1800 conformance.
- **No external tools.** No Yosys / BTOR2 / pono / MetaM tactics; proofs use `simp`,
  `cases`, `omega`/`linarith` only if needed.
- **No `Rtl`/`Yosys` import.** `underRst` is a fresh local `Bool`; `PrimFifoD2` and
  `YosysPrimFifo` are never imported.
- **No synthesis, timing, or X-optimism *removal*** — detection only.
- **No shared-file edits beyond fixed anchors.** See §7; global count/registry/index
  reconciliation belongs to the controller after both PRs merge.
- **No weakening of the 32 existing Paper 8 theorems**; all new declarations are additive.
- **No claim of mathematical novelty** — classification is `REFORMALIZATION`.

## 6. Falsifier and fallback (decision node in the blueprint)

**F (primary).** If every new theorem turns out to be an expression-level restatement of
the existing 32 (i.e. `xStep` ignores `s.reg` history, `xRun_hold` needs no induction beyond
`xHold_step`, the reset flag does not gate any theorem, and the mux witness is just
`mux4_same` + `taint_conservative`), then **kill the standalone stateful-detector claim**
and shrink the work to an engineering note in Paper 8 §4/§6. The valuation is the
*certainty* of the stateful novelty, not its size.

**F2 (budget fallback).** If `xHold_step` closes but `xRun_hold` or `xRst_x_optimism`
does not within `max_rounds = 8` / `max_wall_min = 45`, report `STUCK`, keep the
single-step lemma + vacuity + non-vacuity argument, and drop "multi-cycle" from the
headline; do not silently weaken a theorem signature.

**F3 (conflict fallback).** If Stage 3 needs to touch any off-limits file to typecheck,
stop and escalate to the Foreman; do not edit shared files from the #53 worker.

## 7. Conflict boundary (from Stage 1, issue #52 Phase 2 running in a worktree)

- **Allowed**: the two existing X modules, the new `SilicaMine/Spec/StatefulXDetector.lean`,
  `papers/xfree-semantics/`, `research/tasks/stateful-x-detector/`, plus two fixed anchors:
  one import line at the EOF of `SilicaMine.lean` (after line 58) and one `#print axioms`
  block in `scripts/check_axioms.lean` after line 347 (before the `-- Generated sync_fifo`
  line at 349).
- **Off limits**: `SilicaMine/Core/`, `Spec/Gen/PrimArbiterPpc*`,
  `Spec/YosysPrimArbiterPpcLarge`, `scripts/yosys_to_lean.py`, `bench/`,
  `papers/rtl-link/`, `papers/check_papers.py`, `mine_registry.json`,
  `research/memory/lemma_index.json`, `research/memory/claims.jsonl`,
  `docs/index.html`, `docs/mine_dashboard.html`, `docs/mine_map.md`.
  `docs/novelty_ledger.md` receives exactly **one** appended row from Stage 2 here.

## 8. Decision

**Proceed to Stage 3 (`stage:3-mining`).** G0 passes: `CLEAR_TO_MINE`, no duplicate, a
precise API-verified gap, a corrected and typecheckable first lemma, and a frozen falsifier
that demotes the claim to an engineering note if stateful content is thin.

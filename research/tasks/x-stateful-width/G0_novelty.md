# G0 novelty check: `x-stateful-width` — width-generalised (`∀ W`) per-bit X bundle for Paper 8's stateful X detector

- **Task id**: `x-stateful-width` (issue [#67](https://github.com/kyama17/SilicaMine/issues/67))
- **Date**: 2026-12-09
- **Source**: issue #67 "[theme] 状態付き X 判定器の幅一般化（∀ W per-bit X 束）", full stage-1 survey already filled.
- **Public claim (one sentence)**: lift Paper 8's 1-bit stateful X detector to a `Fin W` per-bit X bundle so that hold, sticky, reset-boundary and mux-optimism theorems are machine-checkable for every width `W`, with indexed concrete false-positive witnesses — **not** a full Verilog X semantics.
- **Frozen base (hashes measured with `sha256sum` on 2026-12-09)**:
  - `SilicaMine/Spec/XFreeRefinement.lean` — `a1667ac4e87ce921312975710b28eb5b270c2a412f1ee8be2a24e6f586f3390a`
  - `SilicaMine/Spec/XOptimismCheck.lean` — `d6456b5f12ea6ad477457dd95264d83d0dccc6c7cc73e31be57c255a6d1c375b`
  - `SilicaMine/Spec/StatefulXDetector.lean` — `b596f06cc62618b965404802a4a0697a6775d81081dc05ad4ef933d59fa7e3e1`
  - `SilicaMine/Core/BitVecExt.lean` — `32a43ddb5e96101704fe67370f35ee143f9909de64a738a8851a24593cfa0476`
  - `papers/xfree-semantics/main.tex` — `8f9a44de2363cef9c732064c683307934186dee174ea0836e599ed312ffe19ab`
- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`, no external tools. New module (Stage 3): `SilicaMine/Spec/StatefulXDetectorWidth.lean`.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE.** Live API checks on 2026-12-09 found X-optimism methodologies, 4-value operational semantics and verification tooling, but **no machine-checked width-generic (`∀ W`) X-propagation / X-detector theorem**. |
| **Classification** | **REFORMALIZATION** — Paper 8 **artifact extension** (library/benchmark/engineering); **no mathematical novelty claimed**. |
| **Value statement** | The value is the *certainty* that the width axis closes without weakening the existing 42 Paper 8 theorems (`XFreeRefinement` 9 + `XOptimismCheck` 23 + `StatefulXDetector` 10), not the size of the result (Morihata-lab memo). |
| **Exact remaining gap** | "Public 1-bit stateful X detector → `∀ W` per-bit X bundle, kernel-checked additively, with component-indexed over-optimism witnesses." |
| **`mine_map.py check "stateful X detector width generalization per-bit X bundle xHold_step_width" --external`** | `SIMILAR_EXISTS`, exit 12 — no `ALREADY_MINED`, no `IN_PROGRESS`, no width target in `mine_registry.json`; only related verified targets (`spec_stateful_x_detector`, `spec_yosys_skid_param`, `spec_yosys_fifo_param`, `spec_yosys_skid`, …) are reusable. |
| **Proceed to stage 3?** | **Yes**, subject to the falsifier and kill criteria in §6. |

### One-sentence falsifier

**If every width theorem closes as a bare point-wise wrapper `fun j => <existing 1-bit theorem>` with no width-specific definition, aggregation law or `W ≥ 1` non-vacuity witness (e.g. `W = 2, j = 0`), the width-axis claim is killed and demoted to an engineering note in Paper 8.**

## 2. API-verified prior art (live, 2026-12-09, copied from issue #67)

| # | Work | Venue / year | Verified identifier / URL | What it establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- | --- |
| 1 | Stuart Sutherland, *I'm Still In Love With My X! (but, do I want my X to be an optimist, a pessimist, or eliminated?)* | DVCon 2013 | DVCon Proceedings Archive <https://dvcon-proceedings.org/document/im-still-in-love-with-my-x-but-do-i-want-my-x-to-be-an-optimist-a-pessimist-or-eliminated> ; PDF <https://sutherland-hdl.com/papers/2013-DVCon_In-love-with-my-X_paper.pdf> (author/year/title confirmed) | X-optimism / X-pessimism taxonomy and removal recipes | Methodology/tutorial; **no mechanised theorem**, no per-bit bundle, no width parameter |
| 2 | B. Greene, A. Salz, R. Booth, *X-Optimism Elimination during RTL Verification* | SNUG San Jose 2012 | PDF <https://trilobyte.com/pdf/x-optimism_elimination_SNUG_2012.pdf> (HTTP 200; title/authors cross-checked against SNUG/DATE minutes). **No DOI claimed** | Simulation-based X-optimism elimination flow | Tool flow; no kernel-checked invariant, no width-general theorem |
| 3 | Qinlin Chen et al., *The Essence of Verilog: A Tractable and Tested Operational Semantics for Verilog* (λV) | PACMPL 7 (OOPSLA2) 2023 | DOI **10.1145/3622805** <https://doi.org/10.1145/3622805> ; OpenAlex **W4387667081** <https://api.openalex.org/works/https://doi.org/10.1145/3622805> | 4-value **operational** semantics, tested | No 4→2 abstraction theorem, no stateful detector, no `∀ W` bundle |
| 4 | Andreas Lööw, *The Simulation Semantics of Synthesisable Verilog* | PACMPL 9 (OOPSLA1) 2025 | DOI **10.1145/3720484** <https://doi.org/10.1145/3720484> ; OpenAlex **W4409311309** ; arXiv **2502.19348** <https://arxiv.org/abs/2502.19348> | Formalisation of 4-value simulation semantics itself | Semantics only; no width-indexed X-hold/sticky/mux detector theorem |
| 5 | Joonwon Choi, Jaewoo Kim, Jeehoon Kang, *Revamping Verilog Semantics for Foundational Verification* | PACMPL 9 (OOPSLA2) 2025 | DOI **10.1145/3763084** (Crossref <https://api.crossref.org/works/10.1145/3763084>) | Rocq least-fixpoint semantics, equivalence to standard scheduling; values are **`SZ := (Z,width,signed)` — 2-state, no X/Z** | Different value domain; no per-bit X bundle at all |
| 6 | Andreas Lööw, *Lutsig: a verified Verilog compiler for verified circuit development* | CPP 2021 | DOI **10.1145/3437992.3439916** <https://doi.org/10.1145/3437992.3439916> ; OpenAlex **W3121710465** | Discards 4 values in favour of 2-state + nondeterminism | Opposite modelling choice; no X detector theorem |
| 7 | Martin Amster, One An, Holly Baker, Fernanda Graciolli, Simon Henniger, Nada Amin, *claimcheck: Measuring and Improving Specification Faithfulness* | arXiv 2026-10-12 | **arXiv:2610.17358** <https://arxiv.org/abs/2610.17358> | Faithfulness benchmark, reverse translation + independent judge, macro recall +8.2–9.8 | "compile ≠ faithful" is **prior art, not novelty** for this theme; cited as audit rationale only |
| 8 | **Width-generic X search — zero hits (bounded negative evidence)** | 2026-12-09 | arXiv `all:"X-optimism"` → 2 irrelevant hits <https://arxiv.org/search/?query=all%3A%22X-optimism%22&searchtype=all&size=25> ; `all:"four-valued" AND all:"Verilog" AND all:"theorem"` → **0 hits** ; OpenAlex `title_and_abstract.search:stateful X detector width bit-vector` → **0 件** <https://api.openalex.org/works?filter=title_and_abstract.search:stateful%20X%20detector%20width%20bit-vector&per-page=5> ; OpenAlex `four-valued X propagation verification` top hit arXiv:2604.07690 (Belnap bilattice × catastrophe, cond-mat, no ITP, no word-level detector) | No width-generic mechanised X-propagation theorem found in the queried scope | **Not** a completeness proof; a live re-check at Stage 2/4 can still kill the theme (kill #4) |

Additional context (from issue #67, not counted as novelty): own #53 (`stateful-x-detector`, REFORMALIZATION, already in Paper 8); #30/#34 (symbolic-width Yosys kernel links, width-family precedent but netlist equivalence, not X semantics); CircuitProver `arXiv:2607.27259` / Rtl2lean `arXiv:2607.16855` (parameterised SV→Lean, generated-model theorems); LAIF `2612.01141` / SpecBridge `2612.01482` / ProofLoom `2609.34960` / Paper2Lean `2611.26272` (independent review, adversary, vacuity, frozen contract, compile≠faithful); InFormal `arXiv:2612.05161` (FPV `proven/cex/vacuous/not modeled` — rationale for G4 vacuity).

## 3. Exact scope of the artifact

- Lift only: `XStateW W := Fin W → XState`, `SkidInput4W W := Fin W → SkidInput4`, defined point-wise from the **frozen** 1-bit definitions (`xStep`, `xRun`, `xReset`, `xDet`, `xMux`, `mux4`, `Dom.gamma`, `XFree`).
- Hold semantics unchanged: `xStep` holds **`.x` only** (`.z` is overwritten by the input). Generalising stickiness to `.z` is out of scope and a kill trigger.
- `xSticky_until_clear_width` keeps the existing unconditional form (no explicit `clearBit` exists in the repo); if a clear is introduced it must be frozen at G1 and the 1-bit theorem kept as the `W = 1` special case.
- B5 word-level transfer to `BitVec W` skid is **marked as a later stage**; the first B5 lemma is the point-wise `rtlSkid_xfree_trace_width`, and a word-level `BitVec W` skid model is a separate G0 if attempted.

## 4. Frozen first lemma

`xHold_step_width` (B1) — see `contract.json` for the exact statement. It uses `[NeZero W]` (`W ≥ 1`) explicitly so `W = 0` cannot be the only instance. Stage 3 closes it by the existing `xHold_step (s j) (i j) h`, plus the two mandatory checks: a `W = 2, j = 0` non-degenerate witness and `W = 1` reducing to `xHold_step`.

## 5. Non-claims

- **No full Verilog X semantics**: no `Z` strength, no tri-state resolution, no multiple drivers, no gate/transport delay, no event scheduling, no IEEE-1800 conformance, no RTL parser.
- **No synthesis / timing / X-optimism removal claims** — detection only.
- **No Yosys / pono / any external tool dependency**; no `bv_decide`/`native_decide`; kernel proofs only.
- **No weakening of the 42 existing Paper 8 theorems** (`XFreeRefinement` 9 + `XOptimismCheck` 23 + `StatefulXDetector` 10): all new declarations are additive; no frozen `def` or signature is edited.
- **No mathematical novelty** — REFORMALIZATION, artifact/library extension only; no new arXiv version without user approval.

## 6. Falsifier / kill criteria (frozen at G0)

1. **Point-wise-reduction kill.** If a new theorem is only `fun j => <existing 1-bit theorem>` and contains no width-specific definition, aggregation or non-degenerate witness (especially B4/B5), demote to an engineering note in Paper 8.
2. **Weakening kill.** If any of the 42 Paper 8 theorem signatures/proofs must change, or `.z` is made sticky so that `xStep`'s meaning changes → reject.
3. **Vacuity kill.** If `W = 0` makes the theorems trivial and a concrete `W ≥ 1` witness (`W = 2, j = 0`) cannot be exhibited in G4 vacuity → reject. `W ≥ 1` / `[NeZero W]` is therefore frozen in the contract.
4. **Prior-art kill.** If the live API re-check finds a mechanised "width-generic X detector" theorem → abort (`DUPLICATE`).
5. **Scope kill.** If full Verilog X semantics (Z strength, multiple drivers, gate delay, scheduling) or an RTL parser becomes necessary → cut from this theme.

**Fallback (budget).** If `xHold_step_width` closes but a later layer does not within `max_rounds = 8` / `max_wall_min = 45`, report `STUCK: <file> <lemma> <error>`, keep the closed prefix and drop the unproved layer from the headline; never weaken a frozen signature.

## 7. Decision

**G0 PASS — NOT DUPLICATE, REFORMALIZATION.** Proceed to stage 3: contract, blueprint and ledger row are frozen here; the falsifier above is the exit criterion for the point-wise-reduction check.

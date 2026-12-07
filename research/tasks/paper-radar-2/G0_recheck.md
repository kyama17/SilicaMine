# G0 recheck — paper radar 2026-12-07 A2 (issue #64)

- Date: **2026-12-07**
- Scope: triage of `2612.01141` (LAIF) and `2612.01482` (SpecBridge) from the
  2026-12-07 A2 radar items into the related-work / novelty boundary.
- Worktree: `/home/yamamoto/SilicaMine-wt-radar3`, branch `task/paper-radar-2`.
- File boundary: only `docs/survey_research_agents.md`, `papers/agent-audit/main.tex`,
  `papers/agent-audit/references.bib`, `AGENTS.md` (no eligible table — see §4), and this
  report. `docs/novelty_ledger.md`, `docs/paper_radar.md`, `docs/survey_llm_fv_and_approx.md`,
  every paper other than Paper 4, all Lean/theorem/count files, the registry, claims, and
  artifacts were left untouched. No arXiv/Zenodo publishing; no artifact version change.

## 1. API verification (bibliographic identity; no memory-based citations)

| Field | LAIF | SpecBridge |
| --- | --- | --- |
| arXiv ID | `2612.01141` (v1, cs.AI) | `2612.01482` (v1, cs.SE) |
| Exact title | **LAIF: Autoresearch for the Rest of Us. A Framework for Open Computational Problems, with its Results of October and November 2026** | **SpecBridge: Learning Natural-Language Formalization Plans for the Formal Specification Synthesis Task** |
| Authors (exact, in order) | Sebastian Senge (**1**) | Wenjie Zhang, Yun Lin, Zining He, Meiqi Wu, Jin Song Dong (**5**) |
| Date | submitted **2026-12-01**; OpenAlex `publication_date` **2026-12-01** | submitted **2026-12-01**; OpenAlex `publication_date` **2026-12-01** |
| Venue | none confirmed → recorded as "arXiv 2026"; Zenodo copy exists (DOI `10.5281/zenodo.24700912`) | **NeurIPS 2026**, from arXiv `citation_comment` ("Accepted at NeurIPS 2026"); OpenAlex records the arXiv preprint location only |
| arXiv URL | https://arxiv.org/abs/2612.01141 | https://arxiv.org/abs/2612.01482 |
| DOI | https://doi.org/10.48550/arXiv.2612.01141 | https://doi.org/10.48550/arXiv.2612.01482 |
| OpenAlex | `W7241646313` | `W7242315596` |

Both papers **verified**: arXiv abs `citation_title` / `citation_author` / `citation_date` /
`citation_comment` / submission history and the OpenAlex DOI-resolved `title` /
`publication_date` / `authorships` / `ids` agree. Note that the radar's "LAIF: Autoresearch
for the Rest of Us" is an abbreviated title; the full arXiv title above is the one used in
the BibTeX entry. Mechanism claims for LAIF were additionally checked against the arXiv HTML
full text (2026-12-07): it contains "an adversary whose only goal is to break the newest
theorem", a referee that grades "without being told the intended conclusion", "non-vacuity
lemmas" showing the hypotheses can hold and the conclusion can fail, and a statement that all
verifiers are fixed before the attempt and cannot be run or changed by the working agent.
SpecBridge's NLFP soundness/coverage/multiplicity slots and its Lean-checked
accept-correct/reject-corrupted feedback are stated in the verified abstract itself.

## 2. Query log (live, 2026-12-07)

```text
https://arxiv.org/abs/2612.01141                                         # LAIF abs metadata
https://arxiv.org/html/2612.01141v1                                      # LAIF full text (mechanism check)
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.01141 # OpenAlex W7241646313
https://arxiv.org/abs/2612.01482                                         # SpecBridge abs metadata
https://api.openalex.org/works/https://doi.org/10.48550/arXiv.2612.01482 # OpenAlex W7242315596
```

## 3. Narrowed novelty boundary

Added as `[F13]` LAIF and `[F14]` SpecBridge in `docs/survey_research_agents.md` (§2.1 rows,
new §2.5 G0 note, new §5.7 bibliographic record, cumulative count 33 → 35 = papers 22 +
repos 13). Paper 4 gained one Related Work sentence and two BibTeX entries.

Stated plainly: **independent AI review, an adversary that breaks the newest theorem,
vacuity auditing, and spec-synthesis obligation slots are prior art.** They join the
2026-12-06 set (role separation, frozen contracts, independent judging, lemma memory,
paper→DAG decomposition, "compile success ≠ faithfulness"). Paper 4's retained novelty is
therefore limited to (a) the **hardware × quantitative-error setting** (`∀ W` / `∀ t`,
MXFP8 scale, rounding/saturation) and (b) the **executable G4 audit** — contract lint, a
compiling vacuity witness, mutants that must all fail, and exact-arithmetic cross-checks —
with its measured scale. The internal-consistency vs. external-faithfulness limitation in
Paper 4's Threats to Validity is kept, not softened.

## 4. AGENTS.md decision

`AGENTS.md` has **no prior-art comparison table**: its only tables are the §0 stage-label
state machine and the §1 Roles & Separation of Concerns table. Adding a row to either would
change the protocol/gates, which is explicitly out of this task's scope ("comparison table
row only; no protocol/gate change"). Therefore **zero rows were added to AGENTS.md**, and
the two comparison rows were placed in the actual system-comparison table,
`docs/survey_research_agents.md` §2.1. AGENTS.md was not edited.

## 5. No numeric claim withdrawn

No numeric claim was withdrawn or changed. Paper 4 still reports **39 tasks / 163 mutants
(all killed) / 42 reviewer-authored mutants / 20 exact-arithmetic cross-checks adding
652,082 assertions**; the survey's per-date counts (30 @2026-11-28, 33 @2026-12-06,
35 @2026-12-07) are cumulative bibliography counts and are kept as historical values.

## 6. Required checks

```text
python3 papers/check_papers.py                 → PASS (exit 0; all papers + registry coverage)
python3 scripts/check_counts.py --strict       → PASS (exit 0; corpus 836/1422/81)
python3 scripts/claim_guard.py scan --strict   → PASS (exit 0; 0 findings, 366 files scanned)
```

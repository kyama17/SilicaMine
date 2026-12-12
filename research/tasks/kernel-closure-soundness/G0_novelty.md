# G0 novelty check: `kernel-closure-soundness` — deadline-witness reveal and survivor classification inside the contract

- **Task id**: `kernel-closure-soundness` (issue [#74](https://github.com/kyama17/SilicaMine/issues/74))
- **Date**: 2026-12-13
- **Source**: issue #74 Stage 1 survey comment (read in full with `gh issue view 74 --comments`) plus the issue body. Stage 1 verdict: **必須成果達成・ブロッカーなし**; it deferred the novelty decision and the first-lemma type repair to Stage 2.
- **Public claim (one sentence)**: in an additive Lean module, a reachable gap witness between the golden and mutated goals, together with uniqueness of the observable reached inside a certified `CostRefines` deadline window, kernel-checks that the mutant cannot also meet the golden contract, and classifies survivors by *refinement witnesses* (`revealed` / `tolerated` / `equivalent`) rather than by a `decide` over a frozen mutant list.

## 1. Verdict

| Field | Value |
| --- | --- |
| **Duplicate?** | **No — NOT DUPLICATE**, conditional on the genuinely checked object in §4 surviving G3/G4. |
| **Classification** | **REFORMALIZATION / kernel-checked artifact extension** of the frozen `CostRefines` / `LatencyRefines` API. **No mathematical novelty claimed** (the value is the *certainty* that the classification is tied to refinement/gap witnesses, not the size of the lemma). |
| **Exact remaining gap** | Existing API has upper-bound composition (`latencyRefines_weaken`, ε+δ) and deadline monotonicity (`costRefines_mono`), but **no checked statement connecting a reachable spec gap to failure of the deadline-indexed refinement**, and no witness-indexed survivor classification. |
| **Proceed to stage 3?** | **Yes**, subject to the four kill criteria in §6 and the feasibility decision node in `blueprint.md`. |
| **Publication** | **Prohibited** without explicit user approval: no arXiv version, no Zenodo deposit, no external posting, no paper edit by this Stage 2 task. |

**Honest accounting of what is NOT new**: the latency-side reveal lemma (§5, F4) is just the triangle-inequality contrapositive of `latencyRefines_weaken` and is explicitly recorded as a *boundary witness*, **not** the novelty core. `closureClass` alone is a classical `by_cases` on a Prop and has little content by itself. The claim rests on `costRefines_reveals_mutant` (F1) and `survivor_iff_no_witness` (F2), which need a **new deadline-window witness-uniqueness hypothesis** absent from the frozen API; if that hypothesis turns out to be unnecessary (i.e. the reveal closes in two lines without it) or unprovable in the intended model, kill (§6/K4).

## 2. Query log (Stage 1 results reproduced verbatim; Stage 2 re-runs marked S2)

Stage 1 reported an **abs + OpenAlex DOI batch 5/5, HTTP 429 none**. The URLs below are the canonical endpoints for the reported IDs; the Stage-1 comment did not preserve the full query strings for the four 20-hit searches or the DOI batch, so those are marked as such. **This Stage 2 pass did not re-fetch any live API** and adds no new prior-art claim.

| # | Source | Exact query / endpoint | Status (Stage 1 unless marked S2) |
| --- | --- | --- | --- |
| Q1 | arXiv abs + OpenAlex | <https://arxiv.org/abs/2612.14358>, <https://openalex.org/W7250142314> | **VERIFIED** — closure soundness `2612.14358`: revealing-bin rate, 2QBF robust-kill KRP 92.3–100%; simulation/post-training metric, not kernel verification. |
| Q2 | arXiv abs + OpenAlex | <https://arxiv.org/abs/2612.17179>, <https://openalex.org/W7250368044> | **VERIFIED** — CheckmateRTL: netlist mutants as RLVR reward; radar `exists:false` is stale, OA INDEXED. |
| Q3 | arXiv abs | <https://arxiv.org/abs/2608.12635> | **VERIFIED** — GateTruth 95% kill floor; benchmark/feedback, not a contract-internal theorem. |
| Q4 | arXiv abs | <https://arxiv.org/abs/2612.12814> | **VERIFIED** — AssertLLM-Agent 92% kill rate used as feedback; not a contract-internal theorem. |
| Q5 | arXiv abs | <https://arxiv.org/abs/2612.15219> | **VERIFIED** — Diffo: external faithfulness, 5 reasons; owned by #72, disjoint from internal adequacy. |
| Q6 | arXiv abs | <https://arxiv.org/abs/2609.13311> | **VERIFIED** — UVM coverage closure 98.1%; simulation metric. |
| Q7 | arXiv abs | <https://arxiv.org/abs/2309.02395> | **VERIFIED** — oracle gap; no Lean. |
| Q8 | arXiv abs | <https://arxiv.org/abs/1002.2197> | **VERIFIED** — legacy fault classification; no Lean. |
| Q9 | arXiv API (full query string not preserved in Stage-1 comment) | mutation adequacy / closure soundness / fault class verification / coverage soundness, 4 queries × 20 hits | Stage 1 reported; **no kernel-checked mutant-survival classification duplicate detected**. |
| Q10 | OpenAlex DOI batch (5/5, 429 none) | exact DOI list not preserved in Stage-1 comment | Stage 1 reported **VERIFIED**; Crossref **not checked** (arXiv indexed via DataCite); Semantic Scholar **key unavailable**. |
| Q11 | MutDafny / Specmut / MCY | — | **UNVERIFIED** (not API-checked in Stage 1). |
| Q12 (S2) | `mine_map.py`, external scan | `timeout 150 python3 scripts/mine_map.py check "costRefines_reveals_mutant" --external --json` | **EXIT 124 (timeout), no output** → **UNVERIFIED**; identical to Stage 1's exit 124. |
| Q13 (S2) | `mine_map.py`, local | `python3 scripts/mine_map.py check "costRefines_reveals_mutant" --json` | **EXIT 0, CLEAR_TO_MINE** (`exact=0, theorem=0, similar=0`). |
| Q14 (S2) | `mine_map.py`, local | `closureClass` / `BugClass` / `DeadlineWitnessUnique` / `costRefinesWithin` | all **EXIT 0, CLEAR_TO_MINE**. |
| Q15 (S2) | `mine_map.py`, local | `survivor_iff_no_witness` | **EXIT 12, SIMILAR_EXISTS**; only `approx_deadline_policy` (crowded namespace, narrow scope required). |
| Q16 (S2) | `mine_map.py`, local | `SilicaMine.Spec.ClosureSoundness` | **EXIT 12, SIMILAR_EXISTS**, 49 noisy similar targets (module-path lexical overlap). |
| Q17 (S2) | bounded package scan | `grep -rl --include='*.lean' -E 'costRefines_reveals_mutant\|DeadlineWitnessUnique\|survivor_iff_no_witness\|closureClass' .lake/packages` | **EXIT 1 (no matches)** — bounded fallback only, **not** a substitute for Q12. |

**Correction to the Stage 1 wording**: the `--external` timeout is a *local filesystem scan* timeout, not a network timeout. `scripts/mine_map.py:660-694` (`scan_external_packages`) only walks `.lake/packages`; the script contains no HTTP call (the sole URL is a display constant). The scan covers 7.5 GB / 12,218 `.lean` files, which is why 150 s was insufficient. External prior art remains Stage-1 VERIFIED from live APIs; the `mine_map --external` verdict is **UNVERIFIED** and the local check is the operative one.

## 3. Prior-art table

| Work | ID / URL | Establishes | Why it does not close the gap |
| --- | --- | --- | --- |
| Closure soundness | `2612.14358` / `W7250142314` (Q1) | Revealing-bin rate; 2QBF robust-kill KRP 92.3–100% | Simulation/post-training metric; no Lean theorem, no witness-indexed survivor class. Its numbers are **not** claimed here. |
| CheckmateRTL | `2612.17179` / `W7250368044` (Q2) | RLVR reward from netlist mutants | Benchmark/reward feedback; no contract-internal theorem. OA INDEXED (radar stale). |
| GateTruth | `2608.12635` (Q3) | 95% kill floor | Metric/feedback; no refinement witness object. |
| AssertLLM-Agent | `2612.12814` (Q4) | 92% kill rate | Metric/feedback; no contract-internal classification. |
| Diffo | `2612.15219` (Q5) | External faithfulness, 5 reasons | #72's territory; internal contract adequacy is disjoint. |
| Breadth: UVM / oracle gap / fault classification | `2609.13311`, `2309.02395`, `1002.2197` (Q6–Q8) | Coverage closure 98.1%, oracle gap, legacy fault classes | Simulation/legacy classification, no Lean. |
| Own API | `CostRefinement.lean`, `LatencyRefinement.lean`, `StatefulXDetectorWidth.lean` | `CostRefines`, `costRefines_mono` (deadline only), `costRefines_of_latencyRefines`, `latencyRefines_weaken` (ε+δ upper bound), `xTaintCountW`, `xTaintCountW_pos_of_x` | Substrate/reuse; **none** states reveal or survivor classification. `costRefines_mono` is deadline monotonicity, **not** the contrapositive of a spec gap. |
| Bounded negative evidence | Q9, Q11, Q12, Q17 | No checked mutant-survival classification found at queried scope | Zero/absent hits are bounded, not a completeness proof; Q11/Q12 remain UNVERIFIED. |

## 4. Why the checked object is genuinely new (and why it is only a REFORMALIZATION)

1. **Ill-formed draft repaired** (§5). The issue's draft left `goal'` and `δ` unbound and had no link from `h : CostRefines … C …` to `C'`. The corrected F1 relates **one circuit** `C` (the mutant) to both its own mutated goal `goal'` and the golden goal `goal`, at the same reachable event.
2. **Deadline witnesses can disagree.** `CostRefines` only asserts `∃ k ≤ D`; two refinements of the same circuit to two different goals may use `k ≠ k'`, so no contradiction follows without a property of the window. The frozen API has no such property. The new `DeadlineWitnessUnique` relation is exactly the missing checked primitive; it is falsifiable (F6 shows its negation is inhabited).
3. **Not `latencyRefines_weaken`.** F1 has no ε, no fixed shift, an event predicate and an existential per-event witness; it is a *lower-bound/refutation* statement, while `weaken` is an *upper-bound* composition. F4 is admitted to be the weaken contrapositive and is demoted to a boundary witness.
4. **Not `decide` over frozen mutants.** `HasGapWitness` and `BugClass` quantify over arbitrary input streams and events; `closureClass` uses excluded middle on a Prop, not an enumeration. The soundness contents are F1 and F2. **Kill K3 fires** if Stage 3 replaces this by a decidable classifier over the frozen mutant list.

Classification: **NOT DUPLICATE / REFORMALIZATION (artifact extension)**. No claim of mathematical novelty; no external tool in the TCB.

## 5. Corrected first lemma (frozen target; typechecked 2026-12-13)

```lean
def DeadlineWitnessUnique {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop) : Prop :=
  ∀ (inp : Nat → I) (t : Nat), evt inp t →
    ∀ k k' : Nat, k ≤ D → k' ≤ D →
      obs (C.eval inp (t + k)) = obs (C.eval inp (t + k'))

def HasGapWitness {I : Type} (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ) (δ : ℝ) : Prop :=
  ∃ inp t, evt inp t ∧ |goal' inp t - goal inp t| > δ

theorem costRefines_reveals_mutant {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (huniq : DeadlineWitnessUnique obs D C evt)
    (hgoalMut : CostRefines obs D C evt goal')
    (hgap : HasGapWitness evt goal goal' δ) :
    ¬ CostRefines obs D C evt goal
```

Repair log: `goal'` and `δ` are now binders; `hgoalMut` supplies the missing link from the mutant to its mutated goal; the conclusion targets the **same circuit** `C`, so the two `∃ k` witnesses can be compared; `huniq` is the necessary window property; `hδ` makes `|gap| > δ` contradictory once the goals coincide. Feasibility proof (in a temporary file, **not** in the repo) closes in 9 lines: extract both witnesses, rewrite both observations via `huniq`, `linarith` to `goal inp t = goal' inp t`, then `rw [heqgoal, sub_self, abs_zero]` and `linarith`. `lake env lean` exit **0** for F1, F2, F3, F4, F5, F6 and all supporting lemmas.

## 6. Kill criteria (frozen at Stage 1, made operational here)

| # | Criterion | Operational test |
| --- | --- | --- |
| K1 | All frozen mutants are killed by an existing 2-line `norm_num` to a bound; classification adds nothing | G4 must include at least one mutant killed **only** by `huniq`/F6; if all three die by `norm_num` on the gap alone, demote to engineering note. |
| K2 | Class separation needs external 2QBF/SMT (outside TCB) | Any external solver in a proof or in the crosscheck → kill/cut scope. |
| K3 | `closureClass` reduces to a `decide` over a frozen mutant list with no refinement connection | Reject mutant `mutant_closureclass_decide_frozen`; F1/F2 must be used in the G4 kill chain. |
| K4 | First lemma stays ill-typed or is merely a paraphrase of `latencyRefines_weaken` | F1 above is well-typed and closes; F4 is explicitly labelled non-novel. If F1 collapses to F4 or `huniq` is unnecessary, kill. |

Additional Stage 1 falsifiers: if the reveal lemma reduces to the frozen `costRefines_mono` (deadline monotonicity), kill; if a live API re-check finds a mechanised mutant-survival classification, abort as DUPLICATE. STUCK escalation: 3 consecutive compile retries on one lemma → `STUCK: <file> <lemma> <error>`, keep the closed prefix, never weaken a signature.

## 7. Boundary vs neighbouring issues

- **#72 (Diffo)**: external faithfulness / differential audit. Consumed only as motivation; this task makes **no external faithfulness claim**.
- **#66 / #67**: frozen X-detector and width-generalised detector (42 Paper 8 theorems). `xTaintCountW` / `xTaintCountW_pos_of_x` are available as a concrete *revealing observable*; no theorem, definition or corpus count (915/1535/84) is changed.
- **#70 (`yosys-netlist-xshadow`)**: pinned Yosys netlist X-shadow and W=2 taint fan-out. Separate artifact; no overlap with refinement witnesses.
- **#73 (candidate 4, X × timing)**: in Stage 3 mining; this issue is independent and must not touch its worktree, branch or proofs.

## 8. Out-of-scope / non-claims

No 2QBF, SMT, Yosys, pono, BTOR2, `bv_decide`, `native_decide` or MetaM trusted tactic in the TCB; no external faithfulness claim; no new `BugClass` enumeration tied to a frozen mutant list as the *definition* of classification; no claim of the 92.3–100% KRP number; no full Verilog X semantics, no synthesis/timing claim; no new mathematical theorem advertised; no edit of any frozen definition, theorem or paper text; **no commit, push, label/issue write, publication, arXiv/Zenodo version** from this Stage 2 task; `docs/novelty_ledger.md` is controller-owned and was not touched.

## 9. Unverified items

`mine_map --external` (Q12, exit 124 twice — Stage 1 and S2) and Q17's bounded grep are not a complete external duplicate check; MutDafny / Specmut / MCY remain UNVERIFIED; Crossref, Semantic Scholar and HTML full texts were not checked in this pass. These are bounded negative evidence and any later positive hit must be handled by re-running G0.

# papers/agent-audit

Paper 4 of 9 (meta-paper): the SilicaMine v2 agentic proof protocol, its
adversarial audit, and its lemma memory.

**alphaXiv preprints:**

- [From Verilog to Protocols](https://www.alphaxiv.org/abs/2612.machine-checked-rtl-cycle-costs) — RTL links (Paper 7).
- [Four-State RTL Scoped Refinement and X-Optimism](https://www.alphaxiv.org/abs/2612.four-state-rtl-scoped-refinement-x-optimism) — four-state/X semantics (Paper 8).
- [Lean Hardware Verification Adversarial Audit](https://www.alphaxiv.org/abs/2612.lean-hardware-verification-adversarial-audit) — methodology and audit (this paper, Paper 4).

## Summary

The paper argues that Lean kernel acceptance is necessary but not sufficient:
a proof can be vacuous, and it can formalize a weaker claim than the
natural-language requirement.  It describes the five-role / six-gate protocol,
the durable-memory files (contract, blueprint, skeleton, lemma index, proof
log, failure memory), and the G4 adversarial audit implemented by
`scripts/audit_runner.py` (contract lint, vacuity witness, semantic mutants,
plus the separate axiom purity gate).

Reported results, all from `research/logs/proof_log.jsonl` and
`research/memory/lemma_index.json`:

- corpus: 2220 declarations = 1365 theorems (1160 `theorem` + 205 `lemma`)
  + 712 defs + 86 structures + 40 abbrevs + 17 inductive types, in 105 Lean modules;
- 94 registry targets, all with an artifact; clean `verify.sh` (exit 0),
  0 sorry/admit, 0 custom axioms;
- G4: 63/63 vacuity witnesses compiled, 327/327 logged mutants killed across 63
  tasks (the latest records' `independent_mutants_total` fields sum to 87
  reviewer-authored mutants), vacuity wall 1.19-423.13 s (2548.4 s total), with
  44 exact-arithmetic cross-checks adding 863,303 assertions.  The task audit
  directories contain 90 `indep_` files, three more than the logged count: two
  in `stochastic-deadline` whose latest record lists and kills both among its
  five mutants but predates the independent-count field, and one
  (`indep_reveal_drops_delta_nonneg.lean`) in `kernel-closure-soundness` added
  after its latest logged four-mutant G4 record.

## Section-to-evidence map

| Section | Claim | Grounding file(s) |
| --- | --- | --- |
| Abstract, I | corpus counts, module count, coverage, purity | `research/memory/lemma_index.json`, `mine_registry.json`, `scripts/verify.sh` |
| I | kernel acceptance does not imply non-vacuity or faithfulness | `paper/main.tex` Sec. V, `docs/survey_research_agents.md` (F9, claimcheck) |
| II | five roles and forbidden actions | `AGENTS.md` Sec. 1, `docs/HANDOFF.md` Sec. 1 |
| III | gates G0-G5, artifacts, machine checks | `AGENTS.md` Sec. 2, `scripts/audit_runner.py`, `scripts/verify.sh`, `scripts/mine_map.py`, `scripts/check_axioms.lean` |
| IV | durable memory schemas and sizes | `research/tasks/*/contract.json`, `research/tasks/*/blueprint.md`, `scripts/lemma_index.py`, `research/memory/lemma_index.json`, `research/logs/proof_log.jsonl` |
| V | exact lint patterns, vacuity/mutant algorithm, axiom check | `scripts/audit_runner.py` (lines 27-28, 53-68, 88-128), `scripts/verify.sh` (steps 2-4) |
| VI | corpus table, audit table, mutant taxonomy, diagnostics | `research/memory/lemma_index.json`, `research/logs/proof_log.jsonl` |
| VII | `mxfp8-block-dot` contract, witness, mutant | `research/tasks/mxfp8-block-dot/contract.json`, `.../audit/vacuity.lean`, `.../audit/mutants/mutant_dropped_scale.lean`, `SilicaMine/Approx/MXFP8.lean` |
| VIII | related work | `docs/survey_research_agents.md`, `papers/agent-audit/references.bib` |
| IX | threats to validity | absence of faithfulness automation in `audit_runner.py`; path-only `definitions_frozen`; absent skeletons / failure log; single Miner model |
| X | conclusion and next steps | synthesis of the above |

## Check command

From the repository root:

```
python3 papers/check_papers.py agent-audit
```

This verifies citations against `references.bib`, `\ref`/`\label` consistency,
environment balance, ASCII-only source, absence of placeholders, and that every
`\lean{...}` identifier exists in `research/memory/lemma_index.json`.  The
paper has no per-module count expectation in the checker, so the counts in the
text were transcribed from the two files listed above rather than checked
automatically.

## Build

Requires a TeX distribution with IEEEtran (TeX Live full, MacTeX, or Overleaf's
default image):

```
cd papers/agent-audit
make          # latexmk: pdflatex + bibtex + reruns
make quick    # one pdflatex pass
```

TeX Live is not installed in the development container used for this paper, so
the PDF was not built there; the source passes the consistency checker above.

## Scope and non-claims

- The audit was run on sixty-three tasks with 327 logged mutants.  This is a smoke
  test, not a statistically meaningful mutation score.
- A killed mutant shows that the specification distinguishes that particular
  bug.  It does not show that the specification matches the natural-language
  requirement.
- A vacuity witness shows one concrete non-trivial instance.  It does not show
  universal non-triviality or tightness, except where the witness attains the
  bound with equality (`sat-accum-sr`).
- The faithfulness audit (reverse translation + judge, in the spirit of
  claimcheck), generalization smoke tests, and the failure memory are specified
  by the protocol but not automated/populated in this snapshot.
- Interpretation-based reading tests, protection proofs, Padoa separations,
  proof-preserving definition mutation, host-fixed proof obligations with
  isolated search and fresh three-axiom kernel replay, and AI-written
  kernel-checked Lean proofs are prior art, not claims of this paper: Refuto
  (arXiv:2612.29792) covers the first cluster for formalized mathematics and
  Muller-Drechsler (arXiv:2612.30879) reports AI-written Lean adder proofs.
  Autonomous formalization, Lean as the arbiter of proof status, campaign
  progress and prover-policy self-edits, blind two-way Lean/English
  faithfulness round trips, and long-lived memory/provenance/dependency graphs
  are prior art from AFTD (arXiv:2612.25922; 10,754 theorems accepted from
  4-15 December 2026 and 24,113 proved declarations on 16 December). LLM-written
  Lean RTL specification/refinement proofs, generated per-clock SVA suites, a
  reusable bridge theorem composing model-checking obligations into a
  block-level guarantee, and mutation/formal-core sign-off metrics are prior
  art from AssertALL (arXiv:2612.32439, DVCon U.S. 2027; 182 generated vs 482
  hand-written assertions, 91.8% vs 89.3% fault detection, 65% vs 53% formal
  core on a 14-module production tensor-engine block). The paper retains only
  the hardware x quantitative-error setting and the executable G4 audit
  measurements; see the Related Work and Non-claims in main.tex for the narrow
  boundary.
- The axiom check lives in `verify.sh`, not in the audit log; the two results
  are reported separately.
- Only one Miner model was used (`opencode-go/deepseek-v4.1-flash`); this is
  not a controlled study of LLM contribution.
- `SilicaMineBench` is planned future work and is not evaluated here.
- The RTL correspondence remains manual; the paper makes no mechanized
  refinement claim.

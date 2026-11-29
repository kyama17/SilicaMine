# SilicaMine Research Agent Protocol (v2)

This document defines the upgraded operational workflow for **SilicaMine (真理鉱山)**, incorporating mechanisms from autonomous research agents (AI Scientist-v2, Co-Scientist, Agent Laboratory, AlphaEvolve/FunSearch, PaperBench) and formal theorem-proving agents (DeepSeek-Prover-V2, Goedel-Prover-V2, CircuitProver, Rtl2lean, claimcheck). See [docs/survey_research_agents.md](docs/survey_research_agents.md) for the full citation-verified survey.

---

## 0. Workflow v3: issue-label state machine

Work is tracked as GitHub issues and pull requests, and **labels are the single
source of truth for state**.  The full design, templates and review checklist
are in [`docs/workflow.md`](docs/workflow.md); the research-method principles
follow the Morihata lab memo (novelty = publicly known and valuable; value comes
from the *certainty* of novelty, not its size).

| Stage label | Meaning | Exit criterion |
| --- | --- | --- |
| `stage:0-direction` | direction / background | 3–5 candidates, each with a first lemma |
| `stage:1-survey` | theme survey, issue registered | template filled, prior art API-verified |
| `stage:2-novelty` | novelty check (G0) | `G0_novelty.md`, classification, falsifier, contract, blueprint; update `docs/novelty_ledger.md` |
| `stage:3-mining` | G0–G5 execution | `verify.sh` 0, G4 3/3, PR opened |
| `stage:4-review` | independent review | approval + merge |
| `stage:done` | merged / closed | issue closed |

Auxiliary labels: `status:blocked`, `status:needs-human`, `status:in-progress`
(claim/release), `kind:theme`, `kind:task`, `area:*`, `priority:*`.

Agent dispatch per stage: 0 `general`, 1 `explore`, 2 `general`, 3 `general`
(Geologist/Foreman/Miner roles below), 4 `general` in a **fresh context** (never
the agent that wrote the proofs).

Controller:

```bash
python3 scripts/workflow.py board        # what is where
python3 scripts/workflow.py next --json  # next item + agent prompt
python3 scripts/workflow.py tick         # persist next item for the monitor
python3 scripts/workflow.py claim 12     # status:in-progress (no double dispatch)
python3 scripts/workflow.py set 12 3     # move #12 to stage 3 (clears in-progress)
python3 scripts/workflow.py check <task_id>
```

An OpenCode automation runs `tick` every 30 minutes and sends the selected item
to the session; `status:blocked` stops dispatch.  Reads work without a token;
label/issue/PR writes need `GITHUB_TOKEN` (repo scope).

The six-phase pipeline below is the **execution protocol inside
`stage:3-mining`**; it is unchanged.


---

## 1. Roles & Separation of Concerns

| Role | Executor | Owns | Strictly Forbidden |
| --- | --- | --- | --- |
| **Geologist** | Antigravity (Frontier) | Problem selection, novelty gate, `SPEC.md`, error decomposition, hard-lemma breakthrough | Claiming novelty without API-verified prior-art check |
| **Foreman** | Antigravity (Planner) | `contract.json`, `blueprint.md` (lemma DAG), `sketches/Skeleton.lean`, budget & worktree isolation, integration | Letting Miners edit frozen definitions or theorem statements |
| **Miner** | OpenCode Go (`deepseek-v4.1-flash`) | Leaf-first lemma proving, `lake build` retry loop, tactic exploration (`simp`/`omega`/`linarith`/`ring`) | Weakening theorem signatures, modifying frozen `def`s, leaving `sorry`/`admit`/custom `axiom`, spawning child agents |
| **Auditor** | Independent review / `scripts/audit_runner.py` | Vacuity witnesses (`audit/vacuity.lean`), mutation testing (`audit/mutants/*.lean`, incl. reviewer-authored `indep_*`), independent cross-checks (`scripts/crosscheck/`), axiom audit, faithfulness check | Writing the proofs being audited |
| **Scribe** | `scripts/mine_map.py` + `scripts/lemma_index.py` + `scripts/claims.py` | `mine_registry.json`, `research/memory/lemma_index.json`, `research/memory/claims.jsonl`, `docs/index.html`, `research/logs/proof_log.jsonl` | Altering proof content |

---

## 2. Six-Phase Pipeline & Mandatory Gates (G0–G5)

### Phase 0 — Intake & Novelty Gate (`G0`)
1. Run `python3 scripts/mine_map.py check "<topic>" --external` to verify the target is not `ALREADY_MINED` or `IN_PROGRESS`.
2. Check prior art via live APIs (arXiv / OpenAlex / GitHub) and classify the task as `NEW`, `REFORMALIZATION`, or `DUPLICATE`.
3. **Gate `G0`**: Abort on `DUPLICATE`. On `REFORMALIZATION`, explicitly scope the claim as library/benchmark/engineering rather than mathematical novelty.

### Phase 1 — Contract & Blueprint (`G1`)
1. Create `research/tasks/<task_id>/contract.json` freezing:
   - `nl_spec` (natural language specification),
   - `formal.module`, `formal.theorem`, exact `formal.statement`,
   - `definitions_frozen` (file + SHA-256 hash),
   - `acceptance` (`vacuity_witness`, `mutants`, `axiom_whitelist`),
   - `budget` (`max_rounds`, `max_wall_min`).
2. Create `research/tasks/<task_id>/blueprint.md` decomposing the main theorem into a leaf-first lemma DAG.
3. **Gate `G1`**: Contract lint passes (no `True`/`False`/`sorry`/`admit` in target statement; non-empty `nl_spec`).

### Phase 2 — Skeleton & Typecheck (`G2`)
1. Place the frozen theorem signatures in `research/tasks/<task_id>/sketches/Skeleton.lean` (isolated outside `SilicaMine/` so `sorry` never pollutes production builds).
2. Typecheck with `lake env lean research/tasks/<task_id>/sketches/Skeleton.lean`.
3. **Gate `G2`**: All target theorem types elaborate cleanly with `set_option autoImplicit false`.

### Phase 3 — Proof Mining with Reusable Lemma Memory (`G3`)
1. Query reusable verified lemmas before launching Miners:
   ```bash
   python3 scripts/lemma_index.py search "<keywords>"
   ```
2. Launch isolated OpenCode Go (`opencode-go/deepseek-v4.1-flash`) Miners in separate git worktrees (`--label where="SilicaMine / <worker>"`), injecting the top-k reusable lemmas and frozen contract.
3. **Escalation rule**: If a Miner makes no progress for 3 consecutive compile retries on a single lemma, it reports `STUCK: <file> <lemma> <error>` so the Geologist/Foreman splits the lemma or resolves the bottleneck.
4. **Gate `G3`**: `lake build <TargetModule>` exits `0`, zero `sorry`/`admit`/custom `axiom`.

### Phase 4 — Adversarial Audit (`G4`)
Run:
```bash
python3 scripts/audit_runner.py research/tasks/<task_id>
```
Checks:
1. **Vacuity Audit**: `audit/vacuity.lean` compiles (`exit 0`), exhibiting concrete witnesses that hypotheses are satisfiable and theorems instantiate to non-trivial facts.
2. **Mutation Adequacy**: Every buggy mutant in `audit/mutants/*.lean` **MUST FAIL** `lake env lean` (mutant killed), proving the specification actually rejects broken implementations. Mutants named `indep_*.lean` are authored at Stage 4 by a reviewer who sees only the contract (`--require-independent-mutants N`), so the Miner's misreading is not the only one tested.
3. **Independent Verifier**: `scripts/crosscheck/<task_id>.py` (or `audit/crosscheck.py`) re-implements the contract's numeric content in exact arithmetic (`fractions`/`decimal`, no Lean import) and must pass. This catches "the proof is right but the model is not the claim". See [`scripts/crosscheck/README.md`](scripts/crosscheck/README.md).
4. **Faithfulness Audit**: Independent reverse-translation review confirming the Lean theorem matches `nl_spec` without silent weakening.
5. **Gate `G4`**: Vacuity passes, 100% of mutants killed, the cross-check passes when one exists, and axioms are within `[propext, Classical.choice, Quot.sound]`.

### Phase 5 — Integration & Purity Gate (`G5`)
1. Merge worktree branch into `main`, wire imports in `SilicaMine.lean` and `#print axioms` in `scripts/check_axioms.lean`.
2. Run `bash scripts/verify.sh` (must exit `0`).
3. Refresh indexes & English GitHub Pages dashboard:
   ```bash
   python3 scripts/lemma_index.py build
   python3 scripts/mine_map.py render
   ```
4. **Gate `G5`**: Clean `verify.sh`, clean worktree removal, committed & pushed to `origin/main`.

### Phase 6 — Retro & Memory
- Append attempt/audit metrics to `research/logs/proof_log.jsonl`.
- Record recurring Lean error fixes in `research/memory/failures.jsonl` so future Miners avoid repeating the same mistakes.

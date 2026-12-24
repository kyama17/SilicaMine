# Artifact evaluation checklist

The questions below are the usual artifact-evaluation ones; each row says where
the evidence is and which command checks it.

## Available

| Question | Evidence |
| --- | --- |
| Is the artifact public and versioned? | <https://github.com/kyama17/SilicaMine>, tag `artifact-v1.6` (current Zenodo-archived snapshot); `.zenodo.json` for the DOI |
| Are dependencies pinned? | `lean-toolchain` (Lean v4.36.0), `lake-manifest.json` (Mathlib `fc4f59e5…`, FloatLib `9770340…`), `artifact/manifest.json` |
| Is the licence clear? | root `LICENSE` (MIT, code), `papers/LICENSE` (CC BY 4.0, manuscripts) |
| Is the size reasonable? | `.lake` is ~7 GB after the cache; `artifact/.dockerignore` keeps the image context small |

## Functional

| Question | Command | Expected |
| --- | --- | --- |
| Does it build? | `bash artifact/quick.sh` | `PASS: quick tier (3 modules, 3 vacuities, 40 cross-checks)` |
| Does the whole thing verify? | `bash artifact/full.sh` | `PASS: full tier` |
| Are there proof holes? | `bash scripts/verify.sh` | `0 sorry/admit`, `0 custom axioms` |
| Do the theorems depend only on the standard axioms? | `lake env lean scripts/check_axioms.lean` | every line within `[propext, Classical.choice, Quot.sound]` |
| Do the papers' counts match the index? | `python3 papers/check_papers.py`, `python3 scripts/check_counts.py --strict` | `PASS` |
| Do the numeric claims survive a second implementation? | `python3 scripts/crosscheck/*.py` | each prints `PASS` |
| Are the statements non-vacuous and mutation-adequate? | `python3 scripts/audit_runner.py research/tasks/<task>` | `vacuity=OK`, all mutants killed |

## Reusable

| Question | Evidence |
| --- | --- |
| Can a new task be added? | `docs/workflow.md` (six gates G0–G5), `research/tasks/<task>/contract.json` as a template |
| Is the trusted base written down? | `docs/positioning.md`: manual transcription + co-simulation for two links, Yosys for the generated one, FloatLib as an external dependency |
| Is the provenance machine-readable? | `research/memory/claims.jsonl` (one record per task: issue, PR, commit, checks, TCB), `research/logs/proof_log.jsonl` (every audit) |
| Are the limits stated? | `docs/positioning.md`, and each paper's Limitations section |

## What this artifact does **not** claim

- That the SystemVerilog text is verified: for the skid buffer and the FIFO the
  Lean model is a manual transcription; co-simulation is evidence, not proof.
- That the Yosys path covers arbitrary widths and depths: one module at a
  symbolic width, one at `DATA_W = 2` fixed depth, and sampled depths
  `{2,3,4}` for the FIFO (labelled as checked tables).
- Any synthesis, timing-closure or metastability result.

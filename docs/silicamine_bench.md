# SilicaMineBench: quantitative-error specifications and mutant adequacy

SilicaMine's Gate G4 asks two adversarial questions of every verified theorem:

1. **Is the statement vacuous?**  Do the hypotheses have real witnesses, and
   does the theorem instantiate to a concrete, non-trivial fact?
2. **Is the statement strong enough?**  If the datapath were subtly wrong,
   would Lean still accept the specification?

For the original tasks these checks live in hand-written
`research/tasks/<task_id>/audit/vacuity.lean` and `audit/mutants/*.lean` files
and are executed by `scripts/audit_runner.py`.  That works for a single task
directory, but it repeats the same boilerplate for every new theorem and makes
it hard to compare or regress-test a corpus.

`SilicaMineBench` (`bench/`) replaces the hand-written directory with a compact
JSON description of the same evidence.  One spec declares the module, the
theorem, a natural-language statement, a list of vacuity witnesses, and a list
of semantic mutants.  The harness renders each witness/mutant into a temporary
Lean file, elaborates it with `lake env lean`, and reports pass/kill counts.

## What the harness checks

For every spec:

| Check | Rule | Failure meaning |
| --- | --- | --- |
| Theorem binding | `theorem` exists in `research/memory/lemma_index.json` with `kind: "theorem"` and the recorded module equals the spec's `module` | the spec targets a renamed, moved, or non-theorem declaration |
| Vacuity | each witness file exits `0` | the hypotheses are unsatisfiable, the statement is false, or the witness no longer elaborates |
| Mutation adequacy | each mutant file exits non-zero | the specification still accepts a broken implementation |

Generated files are written under `bench/results/<spec>/` and removed after the
run unless `--keep` is passed, so the Lean package and the audited task
directories are never touched.  Every case runs as a fresh `lake env lean`
process from the repository root, and the exact command, exit code, and wall
time are recorded in `bench/results/summary.json`.

The harness uses only the Python standard library.

## Initial corpus and results

The initial corpus reuses the three audited artifacts by reference:

| spec | module | theorem | vacuity | mutants | Gate |
| --- | --- | --- | :---: | :---: | :---: |
| `mxfp8-block-dot` | `SilicaMine.Approx.MXFP8` | `mxBlockDot_eq_factored` | 2/2 | 1/1 | PASS |
| `bv-decide-bridge` | `SilicaMine.Spec.BVDecideBridge` | `rca_bv_decide_16` | 1/1 | 2/2 | PASS |
| `arith-multiplier` | `SilicaMine.Arithmetic.Multiplier` | `mul_toNat` | 1/1 | 3/3 | PASS |

Observed run on the reference machine (Lean `v4.36.0`, 4 logical CPUs):

```
spec              vacuity  mutants  index  wall    result
----------------  -------  -------  -----  ------  ------
arith-multiplier  OK       3/3      ok     11.69s  PASS
bv-decide-bridge  OK       2/2      ok     8.78s   PASS
mxfp8-block-dot   OK       1/1      ok     11.71s  PASS

specs: 3/3 PASS  vacuity: 3/3  mutants: 6/6 killed
summary: bench/results/summary.json
```

Wall times are dominated by process startup and olean loading (about 3 s per
case); they are recorded for telemetry but not asserted.

Each mutant targets a specific quantitative-error bug:

* `mxfp8-block-dot` - dropping one of the two E8M0 shared scales from the
  factored dot product;
* `bv-decide-bridge` - a 4-bit adder that ignores the carry-in, and a
  truncation claim that masks with `0x07` instead of `0x0F`;
* `arith-multiplier` - halving the multiplicand, adding it on every step
  regardless of the multiplier bit, and failing to double it between bit
  positions.

All six are refuted, so the statements discriminate the real datapath from
each plausible bug.  The two vacuity witnesses from `mxfp8-block-dot` include
one copied artifact file and one inline witness, exercising both spec forms.

## Spec format

A spec is a JSON object with six required keys:

```json
{
  "id": "mxfp8-block-dot",
  "module": "SilicaMine.Approx.MXFP8",
  "theorem": "mxBlockDot_eq_factored",
  "nl_spec": "For any block length k ...",
  "vacuity": [{"name": "artifact_witness", "source": "research/tasks/mxfp8-block-dot/audit/vacuity.lean"}],
  "mutants": [{"id": "mutant_dropped_scale", "claim": "One shared scale is dropped.", "source": "research/tasks/mxfp8-block-dot/audit/mutants/mutant_dropped_scale.lean"}]
}
```

* `vacuity` entries carry either an inline `snippet` (Lean code placed after
  `import <module>`) or a `source` path to a fragment file.  `source` resolves
  against the repository root, then `bench/specs/`, then
  `bench/specs/<spec-id>/`.
* `mutants` entries carry either a `source` path, an inline `fragment`, or a
  `claim` plus a `tactic` (with an optional `prelude`), from which the harness
  synthesizes `theorem mutant_<id> : <claim> := by <tactic>`.
* `nl_spec` must be at least 30 characters, matching the contract lint in
  `scripts/audit_runner.py`.

The full schema, including a minimal new spec with no hand-written directory,
is documented in [`bench/README.md`](../bench/README.md).

## Reproducing

```bash
cd /home/yamamoto/SilicaMine
export PATH="$HOME/.elan/bin:$PATH"
python3 bench/run_bench.py
```

The command exits `0` only if all three specs pass.  Useful flags:
`--spec <id>` (repeatable), `--json` (machine-readable summary only),
`--verbose` (per-case lines), `--keep` (retain generated Lean witnesses),
`--timeout <seconds>` (per-file Lean timeout, default 600 s).

A typical `bench/results/summary.json` record contains, per case, the generated
file path, exit code, wall time, `lake env lean` command, a bounded output
tail, and for mutants the first error line.  The indexed theorem signature is
recorded next to the spec so the checked statement is auditable after the fact.

## Relation to the G4 audit

`scripts/audit_runner.py` remains the single-task gate: it lints the contract,
runs the task's own `audit/vacuity.lean`, and requires every
`audit/mutants/*.lean` to fail.  `SilicaMineBench` is the corpus-level
counterpart:

* it reuses those audited fragments instead of duplicating them, so the
  artifact and the benchmark cannot drift apart silently;
* it adds the lemma-index binding, which the single-task runner does not check;
* it records structured, comparable results across specs;
* it accepts inline witnesses, so a new theorem can be benchmarked before any
  `research/tasks/<id>/audit/` directory exists.

A future integration can run `python3 bench/run_bench.py` after
`scripts/verify.sh` and treat its exit code as an additional corpus-level
gate.

## Limitations

* **Exit-code semantics.**  A mutant is "killed" whenever Lean exits non-zero.
  A mutant that fails to parse is rejected for the wrong reason.  Mutants
  should elaborate up to the intended refutation, and `first_error` in
  `summary.json` should mention the expected prover failure.
* **Timeouts are not kills.**  A mutant that exceeds the per-file timeout is
  reported with a note and fails the gate, because a hang is not evidence of
  discrimination.
* **No axiom audit here.**  Axiom whitelists remain the responsibility of
  `scripts/check_axioms.lean` and `scripts/verify.sh`.
* **Cost scales linearly.**  Each witness/mutant is a separate Lean process;
  the corpus is small enough that this is acceptable, and parallelism is
  deliberately avoided to keep wall-time measurements interpretable.
* The corpus currently references fragments under `research/tasks/`; copying
  them into `bench/specs/<id>/` is supported when a fully self-contained
  benchmark snapshot is preferred.

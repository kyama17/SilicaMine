# silicamine-bench — SilicaMine verification-adequacy benchmark aggregation (T-013 probe2)

Exploration probe that aggregates SilicaMine's existing audit/claims assets into
a reproducible, machine-readable adequacy/mutation/crosscheck benchmark. It is
an aggregation snapshot, **not** a new verification or publication claim.

## What it does

- Treats `python3 scripts/audit_stats.py --json` as the source of truth for
  audit counts (mutant kills, independent mutants, vacuity time, crosscheck
  presence/assertions, task status) and pins its raw output SHA-256.
- Runs existing read-only checks (`scripts/audit_stats.py --check` and
  `scripts/claims.py check`) and records their exit codes/logs.
- Reads contracts, `research/logs/proof_log.jsonl`,
  `research/memory/claims.jsonl`, on-disk mutant `.lean` files (with SHA-256)
  and crosscheck script metadata to build per-task adequacy rows.
- Keeps **logged** (from G4 `proof_log`) and **on-disk** (current
  `audit/mutants/*.lean`) mutant counts separate and lists differences in
  `results.json:discrepancies`; it never rewrites logs.
- Emits a per-case benchmark manifest (`benchmark.json` / `benchmark.jsonl`)
  suitable as input for later LLM agent evaluation, with contract/mutant/
  crosscheck provenance and expected logged kill labels where available.
- Records per-task provenance in `manifest.json:task_provenance`: contract,
  module `.lean`, claim JSONL line, latest G4 `proof_log` line, every on-disk
  mutant file, and crosscheck script (path + size + SHA-256; line hashes for
  claim/audit-log entries).
- Classifies missing audits, timeouts, skips, survivors, and unparsed output
  separately from audited successes; none of them are counted as success.

## Files

- `run.py` — single entry runner (build → report → manifest; non-zero on
  failure).
- `build_benchmark.py` — read-only aggregation; writes `results.json`,
  `benchmark.json`, `benchmark.jsonl`, `audit_stats.json`, check logs.
- `make_report.py` — renders `REPORT.md` from `results.json`.
- Generated outputs: `manifest.json`, `results.json`, `benchmark.json`,
  `benchmark.jsonl`, `REPORT.md`, `audit_stats.json`, `run.log`, `*.log`.
- `REPORT.md` — provenance, source-of-truth tables, logged-vs-on-disk
  discrepancies, per-task table, controls, limitations/non-claims.

## Reproduce

From the repository root:

```bash
python3 research/explorations/silicamine-bench/run.py
```

The runner locates the repository root by searching upward from `__file__` for
`scripts/audit_stats.py` (`--repo DIR` or `SILICAMINE_REPO` override it), uses
only the Python standard library, and is deterministic given the pinned input
snapshot (fixed placeholder seed `0`; no sampling/randomness). No timestamps or
absolute repo paths are stored in `results.json`, `benchmark.*`, or
`REPORT.md`; logs with wall times are excluded from determinism claims.

## Controls

- `audit_stats.py --check` and `claims.py check` must exit 0.
- Per-task sums are reconciled against `audit_stats.py --json` summary fields.
- Task sets across `audit_stats` rows, claims ledger, and contracts must match.
- An independent on-disk mutant scan must match the disk columns reported by
  `audit_stats.py --json`.
- Required provenance files must exist; merged claims must be audited.
- Logged mutant entry counts and killed outcome counts must reconcile with
  `audit_stats.py --json`; non-success classifications must never be counted
  as success.

Any failed control is written to `results.json:failures` and makes `run.py`
exit non-zero.

## Non-claims

This is a read-only aggregation of existing recorded audit assets. It does not
re-run Lean, mutants, vacuity, or crosscheck scripts; logged vs on-disk
differences are disclosed rather than silently repaired; no physical/security
guarantee, no LLM score, and no publication/artifact metadata change is claimed.

`benchmark.json` / `benchmark.jsonl` are aggregation snapshots for future
LLM/agent evaluation harnesses, not pass/fail certificates: `logged_killed:
true` is a recorded G4 audit label and must not be treated directly as a pass,
and timeout, skipped, missing-audit, survived, or unknown cases are explicitly
non-pass.

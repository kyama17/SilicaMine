# SilicaMineBench: verification-adequacy / mutation / crosscheck aggregation

T-013 probe2 exploration artifact. This is a reproducible aggregation of
existing recorded audit assets (`research/tasks/**`, `proof_log.jsonl`,
`claims.jsonl`, contracts, mutant files, crosscheck metadata), not a new
verification run and not a publication claim.

## Provenance and reproduction

- Probe id: `silicamine-bench`.
- Source of truth: `scripts/audit_stats.py --json` (raw output pinned in `audit_stats.json`, SHA-256 `ef379834dfc32fcbf1dc1a4546e911138c26316e6b55cfa2a1bd5c7a251574f1`).
- Builder script: `build_benchmark.py` (SHA-256 `701ce646c5371789977c5b2931da72fd8ccbc88032a632c4fcdc36bf45296d71`).
- Tool: Python 3.12.3 (CPython), stdlib only.
- Seed: 0 (`0x0`): none; deterministic census/aggregation, fixed placeholder seed 0.
- Reproduce from the repository root: `python3 research/explorations/silicamine-bench/run.py`.
- Determinism: same-Python/platform reruns and different checkout paths produce
  byte-identical `results.json`, `benchmark.json`, `benchmark.jsonl`, and
  `REPORT.md` (no timestamps or absolute repo paths; logs with wall times are excluded).
- Inputs are read-only snapshots; no existing task/contract/JSON/Lean/crosscheck
  file is modified by this probe.

### Core input provenance

| path | size | SHA-256 |
|---|---:|---|
| `scripts/audit_stats.py` | 5763 | `3c3f373e23085be797e960068d8babb1ac53e5fc82d8df774402f642fb2325dd` |
| `scripts/claims.py` | 11177 | `34b4da9c121b3c38f346ef846d33ba7c71754a9d6b18a7b9779c77ab96fdd357` |
| `research/logs/proof_log.jsonl` | 303576 | `c11528a213bbda3992a120e821cefe503a97ac6f9fb4d93150fa8d3a2dfe895e` |
| `research/memory/claims.jsonl` | 70949 | `cae4a347281ebb0190006002b32fe522aab87497df3e72a1ff4608f97985c202` |
| `mine_registry.json` | 81280 | `c395f6ab2dc84717ee949ecbaf830e2c5b6e5564e7bab4bcebde531818c48e21` |
| `scripts/crosscheck/_common.py` | 4143 | `e01abb16f1fbd14c4f50e01431e21d7eb85b1077e66a25e1fd34c997f1486a9d` |

## Scope and non-claims

- **Aggregation only**: all numbers are derived from existing audit/claims
  records and on-disk files; no Lean build, audit runner, vacuity witness,
  mutant kill, or crosscheck script is re-executed by this probe.
- **Snapshot**: values describe the current recorded state of the repository.
  They are not a claim that every module currently builds or that a new
  independent verification was performed.
- **Logged vs on-disk are kept separate**: logged totals come from
  `audit_stats.py --json` (latest G4 `proof_log.jsonl` entries), while
  on-disk totals are `*.lean` mutant files under `research/tasks/*/audit/mutants`.
  Known differences are retained and listed below.
- **Not a publication or artifact-metadata update**; no physical or security
  guarantee is made.

### Metric definitions

| metric | definition |
|---|---|
| `logged_mutants_total` | mutants_total from scripts/audit_stats.py --json (latest G4 proof_log entry per task) |
| `logged_mutants_killed` | mutants_killed from scripts/audit_stats.py --json |
| `logged_independent_mutants_total` | indep_total from scripts/audit_stats.py --json |
| `logged_independent_mutants_killed` | indep_killed from scripts/audit_stats.py --json |
| `on_disk_total_files` | count of *.lean under research/tasks/<task>/audit/mutants |
| `on_disk_independent_files` | on-disk *.lean whose filename starts with indep_ |
| `on_disk_implementer_files` | on-disk *.lean not starting with indep_ |
| `mutation_kill_rate` | logged mutants_killed / logged mutants_total (null if total=0) |
| `independent_kill_rate` | logged independent_mutants_killed / logged independent_mutants_total (null if total=0) |
| `all_logged_mutants_killed` | true iff logged mutants_total > 0 and mutants_killed == mutants_total |
| `all_logged_independent_killed` | true iff logged independent total > 0 and killed == total; null when no independent mutants |
| `has_crosscheck` | true iff audit_stats crosscheck column is task-local or shared |
| `crosscheck_assertions` | crosscheck_checks from audit_stats --json |
| `crosscheck_pass` | crosscheck_pass from audit_stats --json |
| `vacuity_seconds` | vacuity_s from audit_stats --json; vacuity ok from latest G4 proof_log entry |
| `logged_vs_on_disk_discrepancy` | task differs if logged_total != on_disk_total_files or logged_independent != on_disk_independent_files; both values are retained without log rewriting |
| `audit_state` | audited_pass if latest G4 proof_log entry exists and pass is True; audited_fail if exists and not True; missing_audit if no G4 entry exists |
| `mutant_outcome` | per logged mutant entry: timeout if timeout/timed_out flag, skipped if skipped/skip flag, killed if killed is True, survived if killed is False, else unknown; missing/timeout/skip/unknown never counted as success |
| `counted_as_success` | true iff audit_state=audited_pass, logged mutants_total>0, mutants_killed==mutants_total, zero survived/timeout/skipped/unknown entries, and crosscheck (if present) pass is True |
| `unparsed` | audit_stats --json non-zero exit or JSON parse failure is recorded in controls/failures and never treated as success |

## Source-of-truth summary (`audit_stats.py --json`)

| metric | value |
|---|---:|
| tasks | 65 |
| audited | 63 |
| merged | 63 |
| killed | 1 |
| mutants | 327 |
| mutants_killed | 327 |
| indep_mutants | 87 |
| indep_killed | 87 |
| with_crosscheck | 44 |
| crosscheck_assertions | 863303 |
| vacuity_seconds | 2548.4 |

### Logged vs on-disk mutant counts

| quantity | value |
|---|---:|
| logged_total_mutants | 327 |
| logged_independent_mutants | 87 |
| on_disk_total_files | 328 |
| on_disk_implementer_files | 238 |
| on_disk_independent_files | 90 |
| delta_total_logged_minus_disk | -1 |
| delta_independent_logged_minus_disk | -3 |

### Claims ledger snapshot

- Total records: 65

| status | count |
|---|---:|
| in-progress | 1 |
| killed | 1 |
| merged | 63 |

| novelty | count |
|---|---:|
| ENGINEERING | 1 |
| KILL | 1 |
| NEW | 3 |
| NEW_LEAN4_LIBRARY | 1 |
| REFORMALIZATION | 51 |
| REFORMALIZATION (artifact/engineering; no mathematical novelty, no theorem about symbolic DEPTH) | 1 |
| REFORMALIZATION (library / artifact extension) | 1 |
| REFORMALIZATION (library integration / consistency certificate; no mathematical novelty) | 1 |
| REFORMALIZATION + narrow NEW (artifact) | 1 |
| REFORMALIZATION + narrow NEW (engineering); F2 fired -- contribution downgraded to implementation cleanup (no performance claim) | 1 |
| REFORMALIZATION + narrow NEW (integration artifact) | 1 |
| REFORMALIZATION + narrow NEW integration | 1 |
| REFORMALIZATION_BENCHMARK | 1 |

### Crosscheck coverage

| kind | tasks |
|---|---:|
| none | 21 |
| shared | 41 |
| task-local | 3 |

| result | tasks |
|---|---:|
| none | 21 |
| pass | 44 |

### Outcome classification (missing audit / timeout / skip / unparsed)

- Rule: counted_as_success requires audit_state=audited_pass, logged mutants_total>0, mutants_killed==mutants_total, zero survived/timeout/skipped/unknown log entries, and (if crosscheck exists) crosscheck_pass is True. missing_audit, audited_fail, timeout, skipped, survivors and unparsed are classified separately and never counted as success.

| classification | count |
|---|---:|
| audit_state: audited_pass | 63 |
| audit_state: audited_fail | 0 |
| audit_state: missing_audit | 2 |
| mutant_outcome: killed | 327 |
| mutant_outcome: survived | 0 |
| mutant_outcome: timeout | 0 |
| mutant_outcome: skipped | 0 |
| mutant_outcome: unknown | 0 |
| logged mutant entries total | 327 |
| audit_stats mutants total | 327 |
| entry count matches audit_stats total | True |
| killed outcome matches audit_stats killed | True |
| counted_as_success tasks | 63 |
| non-success tasks | 2 |

- missing_audit_tasks: `['crosscheck-audit-remediation', 'ecc-retry']`
- audited_fail_tasks: `[]`
- unparsed: `{'audit_stats_json_unparseable': False, 'audit_stats_json_exit_code': 0, 'failed_task_rows': 2}`
- Non-success tasks (never counted as success):

| task | reasons |
|---|---|
| `crosscheck-audit-remediation` | missing_audit |
| `ecc-retry` | missing_audit |

### Derived adequacy coverage

| property | tasks |
|---|---:|
| audited pass | 63 |
| all logged mutants killed | 63 |
| counted as audited success | 63 |
| has independent mutants | 46 |
| all logged independent mutants killed | 45 |
| has crosscheck | 44 |
| crosscheck pass | 44 |
| vacuity ok | 63 |
| module file present (claim module) | 63 |

## Logged vs on-disk discrepancies

| task | logged total | logged indep | disk impl | disk indep | delta total | delta indep | unlogged disk files |
|---|---:|---:|---:|---:|---:|---:|---|
| kernel-closure-soundness | 4 | 1 | 3 | 2 | -1 | -1 | indep_reveal_drops_delta_nonneg.lean |
| stochastic-deadline | 5 | 0 | 3 | 2 | 0 | -2 | — |

## Per-task benchmark table

| task | status | novelty | logged mutants (k/t) | indep (k/t) | disk files (impl+indep) | crosscheck | checks | vacuity s | vacuity ok |
|---|---|---|---:|---:|---:|---|---:|---:|---|
| `anytime-refinement` | merged | REFORMALIZATION | 3/3 | 0/0 | 3+0 | — | — | 6.89 | True |
| `arbiter-liveness` | merged | REFORMALIZATION + narrow NEW (artifact) | 4/4 | 1/1 | 3+1 | shared | 37562 | 65.92 | True |
| `arith-mul-refinement` | merged | REFORMALIZATION | 3/3 | 0/0 | 3+0 | — | — | 4.01 | True |
| `arith-multiplier` | merged | REFORMALIZATION | 3/3 | 0/0 | 3+0 | — | — | 2.81 | True |
| `async-four-phase-handshake` | merged | REFORMALIZATION | 12/12 | 3/3 | 9+3 | shared | 73 | 2.5 | True |
| `axi4lite-crossbar-routing` | merged | REFORMALIZATION | 16/16 | 3/3 | 13+3 | shared | 96633 | 1.68 | True |
| `bv-decide-bridge` | merged | REFORMALIZATION_BENCHMARK | 2/2 | 0/0 | 2+0 | — | — | 2.83 | True |
| `cdc-fifo` | merged | ENGINEERING | 3/3 | 0/0 | 3+0 | — | — | 6.22 | True |
| `cdc-fifo-async` | merged | REFORMALIZATION + narrow NEW (integration artifact) | 4/4 | 1/1 | 3+1 | shared | 605 | 10.43 | True |
| `cdc-latency` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | task-local | 114 | 109.88 | True |
| `crosscheck-audit-remediation` | in-progress | REFORMALIZATION | 0/0 | 0/0 | 0+0 | — | — | — | — |
| `curiosity-blindspot` | merged | REFORMALIZATION | 4/4 | 1/1 | 3+1 | shared | 55 | 103.8 | True |
| `deadline-policy` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | shared | 1813 | 113.34 | True |
| `ecc-retry` | killed | KILL | 0/0 | 0/0 | 0+0 | — | — | — | — |
| `fifo-depth-harness` | merged | REFORMALIZATION (artifact/engineering; no mathematical novelty, no theorem about symbolic DEPTH) | 6/6 | 2/2 | 4+2 | shared | 52997 | 2.74 | True |
| `fp8-nan-bridge` | merged | REFORMALIZATION (library integration / consistency certificate; no mathematical novelty) | 9/9 | 2/2 | 7+2 | shared | 285 | 4.34 | True |
| `i2c-open-drain-arbitration` | merged | REFORMALIZATION | 9/9 | 4/4 | 5+4 | shared | 394 | 1.47 | True |
| `kernel-closure-soundness` | merged | REFORMALIZATION | 4/4 | 1/1 | 3+2 | shared | 79 | 3.91 | True |
| `latency-refinement` | merged | REFORMALIZATION | 3/3 | 0/0 | 3+0 | — | — | 4.04 | True |
| `model-reduce-bench` | merged | REFORMALIZATION + narrow NEW (engineering); F2 fired -- contribution downgraded to implementation cleanup (no performance claim) | 3/3 | 0/0 | 3+0 | shared | 62736 | 152.83 | True |
| `mx-scale-gap` | merged | REFORMALIZATION | 3/3 | 0/0 | 3+0 | — | — | 5.57 | True |
| `mx-scale-policy` | merged | REFORMALIZATION | 3/3 | 0/0 | 3+0 | — | — | 4.68 | True |
| `mxfp8-block-dot` | merged | NEW | 1/1 | 0/0 | 1+0 | — | — | 3.88 | True |
| `mxfp8-systolic-e2e` | merged | NEW | 2/2 | 0/0 | 2+0 | — | — | 4.06 | True |
| `nand-onfi` | merged | REFORMALIZATION | 3/3 | 0/0 | 3+0 | — | — | 3.99 | True |
| `opentitan-fifo` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | shared | 3884 | 96.7 | True |
| `prim-arbiter-curiosity` | merged | REFORMALIZATION + narrow NEW integration | 5/5 | 2/2 | 3+2 | shared | 740 | 129.08 | True |
| `prim-arbiter-ppc-generic-n` | merged | REFORMALIZATION (library / artifact extension) | 4/4 | 1/1 | 3+1 | shared | 70713 | 136.94 | True |
| `prim-arbiter-ppc-xshadow` | merged | REFORMALIZATION | 6/6 | 1/1 | 5+1 | shared | 55 | 163.18 | True |
| `prim-fifo-d2-xshadow` | merged | REFORMALIZATION | 6/6 | 2/2 | 4+2 | shared | 64 | 2.66 | True |
| `prim-fifo-secure` | merged | REFORMALIZATION | 8/8 | 2/2 | 6+2 | shared | 92 | 3.13 | True |
| `prim-fifo-xbridge` | merged | REFORMALIZATION | 8/8 | 2/2 | 6+2 | shared | 74 | 3.58 | True |
| `rtl-arbiter` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | shared | 3576 | 2.16 | True |
| `rtl-cost` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | task-local | 733 | 385.25 | True |
| `rtl-skid-link` | merged | REFORMALIZATION | 3/3 | 0/0 | 3+0 | — | — | 1.91 | True |
| `sat-accum-sr` | merged | NEW | 4/4 | 0/0 | 4+0 | — | — | 5.76 | True |
| `sat-tree` | merged | REFORMALIZATION | 3/3 | 0/0 | 3+0 | — | — | 3.08 | True |
| `scoped-power-retained` | merged | REFORMALIZATION | 10/10 | 2/2 | 8+2 | shared | 694 | 3.67 | True |
| `scoped-reset-sync` | merged | REFORMALIZATION | 11/11 | 3/3 | 8+3 | shared | 22126 | 87.06 | True |
| `scoped-sram-exclusive` | merged | REFORMALIZATION | 9/9 | 2/2 | 7+2 | shared | 560 | 4.19 | True |
| `softmax-l1` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | shared | 52 | 191.15 | True |
| `stateful-x-detector` | merged | REFORMALIZATION | 6/6 | 3/3 | 3+3 | shared | 25 | 6.29 | True |
| `stochastic-deadline` | merged | REFORMALIZATION | 5/5 | 0/0 | 3+2 | — | — | 4.74 | True |
| `sync-fifo-rtl` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | shared | 344333 | 2.43 | True |
| `tilelink-ul` | merged | NEW_LEAN4_LIBRARY | 3/3 | 0/0 | 3+0 | — | — | 1.97 | True |
| `top2-mask` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | shared | 199 | 423.13 | True |
| `width-div` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | task-local | 131040 | 3.95 | True |
| `x-bus-arbiter` | merged | REFORMALIZATION | 6/6 | 2/2 | 4+2 | shared | 5544 | 3.35 | True |
| `x-clock-gate` | merged | REFORMALIZATION | 7/7 | 3/3 | 4+3 | shared | 1038 | 4.34 | True |
| `x-dft-scan` | merged | REFORMALIZATION | 6/6 | 2/2 | 4+2 | shared | 1028 | 3.37 | True |
| `x-power-retention` | merged | REFORMALIZATION | 4/4 | 1/1 | 3+1 | shared | 192 | 3.48 | True |
| `x-reset-sticky` | merged | REFORMALIZATION | 4/4 | 1/1 | 3+1 | shared | 983 | 7.62 | True |
| `x-reset-sync` | merged | REFORMALIZATION | 6/6 | 2/2 | 4+2 | shared | 715 | 12.9 | True |
| `x-sram-collision` | merged | REFORMALIZATION | 4/4 | 1/1 | 3+1 | shared | 75 | 8.33 | True |
| `x-sram-uninit` | merged | REFORMALIZATION | 4/4 | 1/1 | 3+1 | shared | 103 | 3.9 | True |
| `x-stateful-width` | merged | REFORMALIZATION | 3/3 | 0/0 | 3+0 | shared | 37 | 2.8 | True |
| `x-timing-latency` | merged | REFORMALIZATION | 4/4 | 1/1 | 3+1 | shared | 74 | 15.59 | True |
| `xbar-liveness` | merged | REFORMALIZATION | 9/9 | 4/4 | 5+4 | shared | 9812 | 1.99 | True |
| `xfree-refinement` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | — | — | 1.19 | True |
| `xoptimism-check` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | — | — | 2.15 | True |
| `yosys-arbiter` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | — | — | 78.56 | True |
| `yosys-fifo-param` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | shared | 967 | 108.8 | True |
| `yosys-netlist-xshadow` | merged | REFORMALIZATION | 4/4 | 1/1 | 3+1 | shared | 63 | 2.87 | True |
| `yosys-param` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | shared | 9823 | 1.79 | True |
| `yosys-translator` | merged | REFORMALIZATION | 5/5 | 2/2 | 3+2 | shared | 543 | 1.53 | True |

## Benchmark manifest for later LLM/agent evaluation

- `benchmark.json`: schema `silicamine-bench-v1` with 65 cases (one per task).
- `benchmark.jsonl`: the same cases, one JSON object per line, ordered by task id.
- Each case carries: task id/status/novelty/module/theorem/issue/paper,
  contract path+SHA-256, logged kill counts/rates, on-disk mutant list with
  file path+SHA-256 and logged kill label where present, crosscheck
  path+SHA-256/checks/pass, vacuity seconds/ok, adequacy booleans, and
  per-task provenance (contract/module/claim line/audit log line).
- `manifest.json:task_provenance` records per task: contract path+size+SHA-256,
  module file path+size+SHA-256 (exists flag if absent for a killed task),
  claim line number+line SHA-256 plus ledger file path+size+SHA-256, latest
  G4 audit log line number+line SHA-256 plus proof_log path+size+SHA-256,
  all on-disk mutant files path+size+SHA-256, and crosscheck path+size+SHA-256.
- `manifest.json:inputs` additionally pins every one of those input files;
  task contract/mutant/module/crosscheck provenance also appears in `results.json:per_task`.
- Cases are a machine-readable adequacy benchmark snapshot, not agent
  pass/fail scores; using them for LLM evaluation would require a separate
  harness and is out of scope for this probe.

## Existing checks and controls

| control | pass | detail |
|---|---|---|
| core_inputs_present | True | `{"missing": []}` |
| audit_stats_check_pass | True | `{"command": "python3 scripts/audit_stats.py --check", "exit_code": 0}` |
| claims_check_pass | True | `{"command": "python3 scripts/claims.py check", "exit_code": 0}` |
| audit_stats_json_parse | True | `{"command": "python3 scripts/audit_stats.py --json", "exit_code": 0, "stdout_sha256": "ef379834dfc32fcbf1dc1a4546e911138c26316e6b55cfa2a1bd5c7a251574f1"}` |
| summary_reconciliation | True | `{"detail": {"tasks": true, "audited": true, "merged": true, "killed": true, "mutants": true, "mutants_killed": true, "indep_mutants": true, "indep_killed": true, "with_crosscheck": true, "crosscheck_assertions": true, "vacuity_seconds": true}}` |
| task_set_reconciliation | True | `{"audit_rows": 65, "claims": 65, "contracts": 65}` |
| disk_scan_matches_audit_stats_disk_columns | True | `{"mismatches": [], "scanned_total_files": 328, "scanned_independent_files": 90}` |
| provenance_files_present | True | `{"missing": []}` |
| merged_claims_all_audited | True | `{"merged_without_audit": []}` |
| logged_mutant_entries_reconcile | True | `{"logged_entries_total": 327, "audit_stats_mutants_total": 327, "killed_entries": 327, "audit_stats_mutants_killed": 327}` |
| outcomes_never_count_non_success_as_success | True | `{"success_tasks_count": 63, "missing_audit_tasks": ["crosscheck-audit-remediation", "ecc-retry"], "audited_fail_tasks": []}` |

Regression commands executed by the builder/runner:

| command | exit code | log | tail |
|---|---:|---|---|
| `python3 scripts/audit_stats.py --check` | 0 | `audit_stats_check.log` | `63 audited tasks of 65; 327/327 mutants killed (87/87 independent); 44 cross-checks, 863303 assertions; 63 merged, 1 killed; 2548.4 s of vacuity time.` |
| `python3 scripts/claims.py check` | 0 | `claims_check.log` | `PASS` |

- Failures recorded by the script: `[]`.

## Limitations

- Aggregates recorded audit evidence; does not re-run Lean, mutants, vacuity,
  crosscheck, or `audit_stats.py` logic beyond invoking `--check`/`--json`.
- Timeout/skipped/survived/unknown mutant entries, missing audits, and unparsed
  audit_stats JSON are classified separately and are never counted as success.
- Logged counts depend on the latest G4 entry in the frozen `proof_log.jsonl`;
  on-disk counts depend on the current checkout's mutant files.
- Snapshot determinism is with respect to pinned inputs (SHA-256 in manifest);
  any change to tasks/logs/claims requires re-running `run.py`.
- The benchmark manifest is an adequacy snapshot, not a scored LLM evaluation
  and not a security or physical-verification claim.

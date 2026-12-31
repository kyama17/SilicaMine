#!/usr/bin/env python3
"""Render REPORT.md for the SilicaMine adequacy benchmark from results.json."""
from __future__ import annotations

import argparse
import json
from pathlib import Path


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", type=Path, required=True)
    args = ap.parse_args()
    d = args.dir
    res = json.loads((d / "results.json").read_text(encoding="utf-8"))
    meta = res["meta"]
    summary = res["summary"]
    raw = summary["audit_stats_summary"]
    lvd = summary["logged_vs_on_disk"]
    per_task = res["per_task"]

    L: list[str] = []
    A = L.append
    A("# SilicaMineBench: verification-adequacy / mutation / crosscheck aggregation")
    A("")
    A("T-013 probe2 exploration artifact. This is a reproducible aggregation of")
    A("existing recorded audit assets (`research/tasks/**`, `proof_log.jsonl`,")
    A("`claims.jsonl`, contracts, mutant files, crosscheck metadata), not a new")
    A("verification run and not a publication claim.")
    A("")
    A("## Provenance and reproduction")
    A("")
    A(f"- Probe id: `{meta['probe_id']}`.")
    A(f"- Source of truth: `{meta['source_of_truth']}` (raw output pinned in `audit_stats.json`, SHA-256 `{meta['audit_stats_json_sha256']}`).")
    A(f"- Builder script: `{meta['script_path']}` (SHA-256 `{meta['script_sha256']}`).")
    A(f"- Tool: Python {meta['tool_versions']['python']} ({meta['tool_versions']['implementation']}), stdlib only.")
    A(f"- Seed: {meta['seed']} (`{meta['seed_hex']}`): {meta['seed_usage']}.")
    A("- Reproduce from the repository root: `python3 research/explorations/silicamine-bench/run.py`.")
    A("- Determinism: same-Python/platform reruns and different checkout paths produce")
    A("  byte-identical `results.json`, `benchmark.json`, `benchmark.jsonl`, and")
    A("  `REPORT.md` (no timestamps or absolute repo paths; logs with wall times are excluded).")
    A("- Inputs are read-only snapshots; no existing task/contract/JSON/Lean/crosscheck")
    A("  file is modified by this probe.")
    A("")
    A("### Core input provenance")
    A("")
    A("| path | size | SHA-256 |")
    A("|---|---:|---|")
    for e in meta["core_inputs"]:
        A(f"| `{e['path']}` | {e['size']} | `{e['sha256']}` |")
    A("")
    A("## Scope and non-claims")
    A("")
    A("- **Aggregation only**: all numbers are derived from existing audit/claims")
    A("  records and on-disk files; no Lean build, audit runner, vacuity witness,")
    A("  mutant kill, or crosscheck script is re-executed by this probe.")
    A("- **Snapshot**: values describe the current recorded state of the repository.")
    A("  They are not a claim that every module currently builds or that a new")
    A("  independent verification was performed.")
    A("- **Logged vs on-disk are kept separate**: logged totals come from")
    A("  `audit_stats.py --json` (latest G4 `proof_log.jsonl` entries), while")
    A("  on-disk totals are `*.lean` mutant files under `research/tasks/*/audit/mutants`.")
    A("  Known differences are retained and listed below.")
    A("- **Not a publication or artifact-metadata update**; no physical or security")
    A("  guarantee is made.")
    A("")
    A("### Metric definitions")
    A("")
    A("| metric | definition |")
    A("|---|---|")
    for k, v in res.get("metric_definitions", {}).items():
        A(f"| `{k}` | {v} |")
    A("")
    A("## Source-of-truth summary (`audit_stats.py --json`)")
    A("")
    A("| metric | value |")
    A("|---|---:|")
    for k, v in raw.items():
        A(f"| {k} | {v} |")
    A("")
    A("### Logged vs on-disk mutant counts")
    A("")
    A("| quantity | value |")
    A("|---|---:|")
    for k, v in lvd.items():
        A(f"| {k} | {v} |")
    A("")
    A("### Claims ledger snapshot")
    A("")
    A(f"- Total records: {summary['claims']['total']}")
    A("")
    A("| status | count |")
    A("|---|---:|")
    for k, v in summary["claims"]["by_status"].items():
        A(f"| {k} | {v} |")
    A("")
    A("| novelty | count |")
    A("|---|---:|")
    for k, v in summary["claims"]["by_novelty"].items():
        A(f"| {k} | {v} |")
    A("")
    A("### Crosscheck coverage")
    A("")
    A("| kind | tasks |")
    A("|---|---:|")
    for k, v in summary["crosscheck_kinds"].items():
        A(f"| {k} | {v} |")
    A("")
    A("| result | tasks |")
    A("|---|---:|")
    for k, v in summary["crosscheck_pass"].items():
        A(f"| {k} | {v} |")
    A("")
    # Derived adequacy counts from per-task rows.
    def count(pred):
        return sum(1 for r in per_task if pred(r))
    outcomes = summary.get("outcomes", {})
    A("### Outcome classification (missing audit / timeout / skip / unparsed)")
    A("")
    A(f"- Rule: {outcomes.get('success_counting_rule', '')}")
    A("")
    A("| classification | count |")
    A("|---|---:|")
    for k, v in outcomes.get("audit_states", {}).items():
        A(f"| audit_state: {k} | {v} |")
    for k, v in outcomes.get("mutant_outcomes", {}).items():
        A(f"| mutant_outcome: {k} | {v} |")
    A(f"| logged mutant entries total | {outcomes.get('logged_mutant_entries_total')} |")
    A(f"| audit_stats mutants total | {outcomes.get('logged_mutants_total_from_audit_stats')} |")
    A(f"| entry count matches audit_stats total | {outcomes.get('entry_count_matches_audit_stats_total')} |")
    A(f"| killed outcome matches audit_stats killed | {outcomes.get('killed_outcome_matches_audit_stats_killed')} |")
    A(f"| counted_as_success tasks | {outcomes.get('success_tasks_count')} |")
    A(f"| non-success tasks | {outcomes.get('non_success_tasks_count')} |")
    A("")
    A(f"- missing_audit_tasks: `{outcomes.get('missing_audit_tasks')}`")
    A(f"- audited_fail_tasks: `{outcomes.get('audited_fail_tasks')}`")
    A(f"- unparsed: `{outcomes.get('unparsed')}`")
    A("- Non-success tasks (never counted as success):")
    A("")
    A("| task | reasons |")
    A("|---|---|")
    for ns in outcomes.get("non_success_tasks", []):
        A(f"| `{ns['task_id']}` | {', '.join(ns['reasons'])} |")
    A("")
    A("### Derived adequacy coverage")
    A("")
    A("| property | tasks |")
    A("|---|---:|")
    A(f"| audited pass | {count(lambda r: r['mutation_adequacy']['audit_state'] == 'audited_pass')} |")
    A(f"| all logged mutants killed | {count(lambda r: r['mutation_adequacy']['all_logged_mutants_killed'])} |")
    A(f"| counted as audited success | {count(lambda r: r['mutation_adequacy']['counted_as_success'])} |")
    A(f"| has independent mutants | {count(lambda r: r['mutation_adequacy']['has_independent_mutants'])} |")
    A(f"| all logged independent mutants killed | {count(lambda r: r['mutation_adequacy']['all_logged_independent_killed'] is True)} |")
    A(f"| has crosscheck | {count(lambda r: r['mutation_adequacy']['has_crosscheck'])} |")
    A(f"| crosscheck pass | {count(lambda r: r['crosscheck']['present'] and r['crosscheck']['pass'] is True)} |")
    A(f"| vacuity ok | {count(lambda r: r['vacuity']['ok'] is True)} |")
    A(f"| module file present (claim module) | {count(lambda r: (r.get('provenance', {}).get('module') or {}).get('exists') is True)} |")
    A("")
    A("## Logged vs on-disk discrepancies")
    A("")
    if res["discrepancies"]:
        A("| task | logged total | logged indep | disk impl | disk indep | delta total | delta indep | unlogged disk files |")
        A("|---|---:|---:|---:|---:|---:|---:|---|")
        for drow in res["discrepancies"]:
            lg = drow["logged"]
            dk = drow["on_disk"]
            dl = drow["delta"]
            files = ", ".join(dk["unlogged_on_disk_files"]) or "—"
            A(f"| {drow['task_id']} | {lg['mutants_total']} | {lg['independent_mutants_total']} | "
              f"{dk['implementer_files']} | {dk['independent_files']} | "
              f"{dl['total_logged_minus_disk']} | {dl['independent_logged_minus_disk']} | {files} |")
    else:
        A("No logged-vs-on-disk differences.")
    A("")
    A("## Per-task benchmark table")
    A("")
    A("| task | status | novelty | logged mutants (k/t) | indep (k/t) | disk files (impl+indep) | crosscheck | checks | vacuity s | vacuity ok |")
    A("|---|---|---|---:|---:|---:|---|---:|---:|---|")
    for r in per_task:
        lg = r["logged"]
        dk = r["on_disk"]
        cc = r["crosscheck"]
        cc_label = cc["kind"] if cc["present"] else "—"
        checks = cc["checks"] if cc.get("checks") is not None else "—"
        vac = r["vacuity"]["seconds"] if r["vacuity"]["seconds"] is not None else "—"
        vok = r["vacuity"]["ok"] if r["vacuity"]["ok"] is not None else "—"
        A(f"| `{r['task_id']}` | {r['status']} | {r['novelty']} | "
          f"{lg['mutants_killed']}/{lg['mutants_total']} | "
          f"{lg['independent_mutants_killed']}/{lg['independent_mutants_total']} | "
          f"{dk['implementer_files']}+{dk['independent_files']} | {cc_label} | "
          f"{checks} | {vac} | {vok} |")
    A("")
    A("## Benchmark manifest for later LLM/agent evaluation")
    A("")
    bo = res.get("benchmark_outputs", {})
    A(f"- `benchmark.json`: schema `{bo.get('schema', 'silicamine-bench-v1')}` with "
      f"{bo.get('cases_count', len(per_task))} cases (one per task).")
    A("- `benchmark.jsonl`: the same cases, one JSON object per line, ordered by task id.")
    A("- Each case carries: task id/status/novelty/module/theorem/issue/paper,")
    A("  contract path+SHA-256, logged kill counts/rates, on-disk mutant list with")
    A("  file path+SHA-256 and logged kill label where present, crosscheck")
    A("  path+SHA-256/checks/pass, vacuity seconds/ok, adequacy booleans, and")
    A("  per-task provenance (contract/module/claim line/audit log line).")
    A("- `manifest.json:task_provenance` records per task: contract path+size+SHA-256,")
    A("  module file path+size+SHA-256 (exists flag if absent for a killed task),")
    A("  claim line number+line SHA-256 plus ledger file path+size+SHA-256, latest")
    A("  G4 audit log line number+line SHA-256 plus proof_log path+size+SHA-256,")
    A("  all on-disk mutant files path+size+SHA-256, and crosscheck path+size+SHA-256.")
    A("- `manifest.json:inputs` additionally pins every one of those input files;")
    A("  task contract/mutant/module/crosscheck provenance also appears in `results.json:per_task`.")
    A("- Cases are a machine-readable adequacy benchmark snapshot, not agent")
    A("  pass/fail scores; using them for LLM evaluation would require a separate")
    A("  harness and is out of scope for this probe.")
    A("")
    A("## Existing checks and controls")
    A("")
    A("| control | pass | detail |")
    A("|---|---|---|")
    for name, c in res["controls"].items():
        detail = {k: v for k, v in c.items() if k != "pass"}
        A(f"| {name} | {c['pass']} | `{json.dumps(detail, ensure_ascii=False)}` |")
    A("")
    A("Regression commands executed by the builder/runner:")
    A("")
    A("| command | exit code | log | tail |")
    A("|---|---:|---|---|")
    for name, rc in res["regression_checks"].items():
        A(f"| `{rc['command']}` | {rc['exit_code']} | `{rc['log']}` | `{rc['stdout_tail']}` |")
    A("")
    A(f"- Failures recorded by the script: `{res['failures']}`.")
    A("")
    A("## Limitations")
    A("")
    A("- Aggregates recorded audit evidence; does not re-run Lean, mutants, vacuity,")
    A("  crosscheck, or `audit_stats.py` logic beyond invoking `--check`/`--json`.")
    A("- Timeout/skipped/survived/unknown mutant entries, missing audits, and unparsed")
    A("  audit_stats JSON are classified separately and are never counted as success.")
    A("- Logged counts depend on the latest G4 entry in the frozen `proof_log.jsonl`;")
    A("  on-disk counts depend on the current checkout's mutant files.")
    A("- Snapshot determinism is with respect to pinned inputs (SHA-256 in manifest);")
    A("  any change to tasks/logs/claims requires re-running `run.py`.")
    A("- The benchmark manifest is an adequacy snapshot, not a scored LLM evaluation")
    A("  and not a security or physical-verification claim.")
    A("")

    (d / "REPORT.md").write_text("\n".join(L), encoding="utf-8")
    print(f"wrote {d / 'REPORT.md'} ({len(L)} lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

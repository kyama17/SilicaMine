#!/usr/bin/env python3
"""Render REPORT.md for the x-diff-fuzzing probe from results.json."""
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
    cfg = res["config"]
    summ = res["summary"]
    A = []
    A.append("# T-013 probe4: X/4-state differential fuzzing (sync_fifo / rr_arbiter)")
    A.append("")
    A.append("Fixed-seed differential fuzzing of `rtl/sync_fifo.sv` and")
    A.append("`rtl/rr_arbiter.sv` with Icarus Verilog 12.0 against the existing")
    A.append("crosscheck reference models plus a documented 4-state/X oracle.")
    A.append("")
    A.append("## Scope, non-claims and invariants")
    A.append("")
    A.append("- Read-only RTL inputs and existing crosscheck scripts are pinned by SHA-256;")
    A.append("  no existing RTL/task/JSON/Lean/crosscheck file or main dirty/untracked file")
    A.append("  is modified.")
    A.append("- Oracle for 2-state traces is imported directly from")
    A.append("  `scripts/crosscheck/sync-fifo-rtl.py` (`RtlFifo`) and")
    A.append("  `scripts/crosscheck/rtl-arbiter.py` (`step/scan`).")
    A.append("- The 4-state oracle is a documented probe extension; it is cross-checked")
    A.append("  against the imported crosscheck oracle on every known 2-state trace cycle.")
    A.append("- X is injected on data/handshake/request inputs only; reset is kept")
    A.append("  known 0/1 (X on reset is out of scope).")
    A.append("- Finite fixed-seed horizon and default parameters only: not formal proof,")
    A.append("  exhaustive X analysis, physical/security guarantee, publication claim, or")
    A.append("  artifact-metadata update.")
    A.append("")
    A.append("## Provenance, tool, volatile paths and inputs")
    A.append("")
    A.append(f"- Probe id: `{meta['probe_id']}`; fixed seed `{meta['seed_hex']}` ({meta['seed']}).")
    A.append(f"- Builder script: `{meta['script_path']}` (SHA-256 `{meta['script_sha256']}`).")
    A.append(f"- Icarus: `{meta['tool_versions']['iverilog']}`; runtime: `{meta['tool_versions']['vvp']}`.")
    A.append(f"- Tool provenance: {meta['tool_provenance']['acquisition']}")
    A.append(f"- Volatile paths used: `{meta['tool_provenance'].get('volatile_paths_used')}`; "
             f"{meta['tool_provenance'].get('volatile_paths_note')}")
    A.append(f"- Compile commands: `{meta['tool_provenance']['compile_commands']['fifo']}`; `{meta['tool_provenance']['compile_commands']['arbiter']}`.")
    A.append(f"- Runtime: {meta['tool_provenance']['runtime_command']}")
    A.append("- Reproduce: `python3 research/explorations/x-diff-fuzzing/run.py`.")
    A.append("")
    A.append("| role | path | size | SHA-256 |")
    A.append("|---|---|---:|---|")
    for e in res["inputs"]:
        A.append(f"| {e['role']} | `{e['path']}` | {e['size']} | `{e['sha256']}` |")
    A.append("")
    A.append("## Oracle validity, known differences and bug isolation")
    A.append("")
    op = res["oracle_provenance"]
    for k in ("crosscheck_sync_fifo", "crosscheck_rtl_arbiter", "four_state_oracle",
              "validation_status", "known_differences", "bug_isolation_protocol"):
        if k in op:
            A.append(f"- `{k}`: {op[k]}")
    A.append("")
    A.append(f"- Known2 oracle compatibility measured: {summ['oracle_known2_compat']['checks']} checks, "
             f"{summ['oracle_known2_compat']['mismatches']} mismatches "
             f"(examples: `{summ['oracle_known2_compat']['examples']}`).")
    A.append("")
    A.append("## Detection and success definitions")
    A.append("")
    for k, v in res["detection_definitions"].items():
        A.append(f"- `{k}`: {v}")
    A.append("")
    A.append("## Stimulus distribution and finite horizon")
    A.append("")
    sd = summ["stimulus_distribution"]
    A.append(f"- Traces/cycles: {summ['traces']} traces / {summ['cycles']} cycles; "
             f"cycle range {sd['min_cycles']}..{sd['max_cycles']}; "
             f"random trace length {cfg['cycles_per_random_trace']} cycles; fixed seed `{meta['seed_hex']}`.")
    A.append("")
    A.append("| design | traces | cycles | known2 traces/cycles | x4 traces/cycles |")
    A.append("|---|---:|---:|---|---|")
    for design, b in sd["by_design"].items():
        A.append(f"| {design} | {b['traces']} | {b['cycles']} | "
                 f"{b['known2_traces']} / {b['known2_cycles']} | "
                 f"{b['x4_traces']} / {b['x4_cycles']} |")
    A.append("")
    A.append("| tag | trace count |")
    A.append("|---|---:|")
    for tag, cnt in sd["tag_counts"].items():
        A.append(f"| {tag} | {cnt} |")
    A.append("")
    A.append("## Evaluation metrics and campaign summary")
    A.append("")
    em = summ["evaluation_metrics"]
    A.append(f"- Status counts: `{summ['status_counts']}`; mismatch cycles: {summ['mismatch_cycles']}.")
    A.append(f"- X-injected input cycles: {summ['x_input_cycles']}; X in ANY output port cycles: {summ['x_output_cycles_any_port']} "
             f"(includes ignored out_data while out_valid=0: {summ['x_output_data_ignored_x_cycles']} cycles); "
             f"X in COMPARED output fields cycles: {summ['x_output_cycles_compared_fields']}.")
    A.append(f"- Metrics: `{em}`")
    A.append(f"- X coverage limits: `{cfg.get('x_semantics', {}).get('coverage_limits')}`")
    A.append("")
    A.append("| design | traces | cycles | pass | known2 pass | x4 pass | status counts | X input cycles | X out any-port | X out compared-field | ignored out_data X |")
    A.append("|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|")
    for design, b in summ["by_design"].items():
        A.append(f"| {design} | {b['traces']} | {b['cycles']} | {b['pass']} | "
                 f"{b['known2_pass']}/{b['known2_traces']} | {b['x4_pass']}/{b['x4_traces']} | "
                 f"`{b['status_counts']}` | {b['x_input_cycles']} | "
                 f"{b['x_output_cycles_any_port']} | {b['x_output_cycles_compared_fields']} | "
                 f"{b['x_output_data_ignored_x_cycles']} |")
    A.append("")
    A.append("## Reproducible Icarus X-semantics fixed tests")
    A.append("")
    A.append("Pinned expected outputs (4-state) verify Icarus behavior independently of")
    A.append("random traces; FIFO data is compared only when out_valid=1 (`None`=ignored).")
    A.append("")
    A.append("| test | design | cycles | expected | actual | pass |")
    A.append("|---|---|---:|---|---|---|")
    for p in res.get("x_semantics_fixed_tests", []):
        A.append(f"| `{p['name']}` | {p['design']} | {p['cycles']} | "
                 f"`{p['expected']}` | `{p['actual']}` | {p['pass']} |")
    A.append("")
    A.append("## Per-trace results")
    A.append("")
    A.append("| trace | design | kind | tags | cycles | status | mism cycles | CEX |")
    A.append("|---|---|---|---|---:|---|---:|---|")
    for t in res["traces"]:
        A.append(f"| `{t['name']}` | {t['design']} | {t['kind']} | "
                 f"{','.join(t['tags'])} | {t['cycles']} | {t['status']} | "
                 f"{t.get('mismatch_cycles')} | {t.get('cex') or '—'} |")
    A.append("")
    if summ["status_counts"] == {"pass": summ["traces"]}:
        A.append("All golden traces pass (known2 and X-injected); no functional or")
        A.append("X-semantics mismatches were observed on the fixed-seed campaign.")
    else:
        A.append(f"Non-pass trace status counts: `{summ['status_counts']}`; see CEX files.")
    A.append("")
    A.append("## Sabotage controls, CEX minimization and replay")
    A.append("")
    cv = res.get("cex_validation", {})
    A.append(f"- CEX validation: accepted {cv.get('accepted')}, rejected {cv.get('rejected')}, "
             f"reasons `{cv.get('rejected_reasons')}`.")
    A.append("")
    A.append("| design | trace | sabotage description | status | detected | minimized cycles | full cycles | replay verified | golden control | CEX |")
    A.append("|---|---|---|---|---|---:|---:|---|---|---|")
    for s in res["sabotage_controls"]:
        fm = s.get("first_mismatch") or {}
        A.append(f"| {s['design']} | `{s['trace']}` | {s['description']} | "
                 f"{s['status']} | {s['detected']} | {s.get('minimized_cycles', '—')} | "
                 f"{s.get('full_trace_cycles', '—')} | {s.get('replay_verified')} | "
                 f"{s.get('golden_control_on_minimized_trace')} | `{s.get('cex')}` |")
    A.append("")
    A.append("CEX files saved: `" + "`, `".join(res["cex_files"]) + "`.")
    A.append("Each CEX JSON records: minimized prefix inputs/cycle seconds, golden vs")
    A.append("faulty outputs, first mismatch, minimization method, replay verification,")
    A.append("golden-RTL control on the same minimized trace, false-positive isolation")
    A.append("record, and reproduce command (`python3 research/explorations/x-diff-fuzzing/run.py`).")
    A.append("Non-reproducible failures are rejected (not reported as accepted CEX).")
    A.append("")
    A.append("## X-semantics observation")
    A.append("")
    A.append("Direct Icarus observation folded into the documented oracle: `if (push)`")
    A.append("fires only for known `1`, but `unique case ({push,pop})` matches only")
    A.append("exact `2'b10`/`2'b01`. With one handshake known `1` and the other `x`,")
    A.append("the known branch may still update memory/head/tail while count holds")
    A.append("(case default). This is pinned by the fixed tests above. Arbiter scan")
    A.append("treats X request bits as not-1 and never propagates X into grant.")
    A.append("")
    A.append("## Controls, regressions and failures")
    A.append("")
    A.append("| control | pass |")
    A.append("|---|---|")
    for k, v in res["controls"].items():
        A.append(f"| {k} | {v['pass']} |")
    A.append("")
    A.append("| regression | command | exit | pass | log |")
    A.append("|---|---|---:|---|---|")
    for k, v in res["regression_checks"].items():
        A.append(f"| {k} | `{v['command']}` | {v['exit_code']} | {v['pass']} | `{v['log']}` |")
    A.append("")
    A.append(f"- Failures: `{res['failures']}`.")
    A.append("")
    A.append("## Limitations")
    A.append("")
    A.append("- Fixed-seed finite traces (directed + random); not exhaustive for X")
    A.append("  placement, parameter values, or reset-X behavior.")
    A.append("- Only default `sync_fifo` (DEPTH=4, DATA_W=32) and `rr_arbiter` (N_REQ=4).")
    A.append("- X on reset is not tested (reset is kept known 0/1); Z/tristate drives,")
    A.append("  clock X, non-default depths/widths are out of scope.")
    A.append("- Icarus 12.0 ignores `unique case` qualities; the implemented case")
    A.append("  semantics are what the oracle matches (pinned by fixed tests).")
    A.append("- No timing/glitch/metastability, synthesis, physical, or security claim;")
    A.append("  no publication or artifact metadata change.")
    A.append("")
    (d / "REPORT.md").write_text("\n".join(A) + "\n", encoding="utf-8")
    print(f"wrote {d / 'REPORT.md'} ({len(A)} lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

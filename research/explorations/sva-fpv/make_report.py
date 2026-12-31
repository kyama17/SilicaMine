#!/usr/bin/env python3
"""Render REPORT.md for the sva-fpv probe from results.json."""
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
    A = []
    A.append("# T-013 probe5: SVA/FPV generation evaluation (rr_arbiter / sync_fifo)")
    A.append("")
    A.append("Evaluation of candidate assertion sets with a two-stage tool flow:")
    A.append("Verilator 5.055 concurrent-SVA lint plus Yosys 0.71/SBY immediate-assert")
    A.append("wrappers (BMC/cover/induction attempt), and simple RTL mutation kill rates.")
    A.append("")
    A.append("## Scope and non-claims")
    A.append("")
    A.append("- Targets: `rtl/rr_arbiter.sv` (N_REQ=4) and `rtl/sync_fifo.sv`")
    A.append("  (DEPTH=4, DATA_W=8); both RTL inputs and existing regression scripts are")
    A.append("  read-only and SHA-256 pinned.")
    A.append("- Property sets: `baseline` (hand-written simple safety/simulation-style")
    A.append("  assertions) and `generated` (template-generated monitor/reference")
    A.append("  properties). **No LLM generation was performed** (no API in this")
    A.append("  environment); no pseudo-LLM results are reported.")
    A.append("- Formal results are **bounded BMC depth 8** (plus an induction attempt")
    A.append("  recorded separately, not required for success). Cover-witness runs check")
    A.append("  non-vacuous reachability; broken-property controls must fail with a CEX.")
    A.append("- Mutation kill rates are measured on a small synthetic mutant set")
    A.append(f"  ({len(res['mutants'])} simple SV edits) for internal property-set comparison only; not a")
    A.append("  general assertion-quality benchmark.")
    A.append("- Not claimed: complete SystemVerilog/SVA support, unbounded proof of all")
    A.append("  properties, industrial FPV, LLM superiority, new RTL/OpenTitan")
    A.append("  vulnerabilities, new mathematical theorems, or publication/artifact")
    A.append("  metadata changes.")
    A.append("")
    A.append("## Provenance, tools and inputs")
    A.append("")
    A.append(f"- Probe id: `{meta['probe_id']}`; fixed placeholder seed `{meta['seed_hex']}` ({meta['seed']}); {meta['seed_usage']}.")
    A.append(f"- Builder script: `{meta['script_path']}` (SHA-256 `{meta['script_sha256']}`).")
    A.append(f"- Python: {meta['python']}; platform `{meta['platform']}`.")
    A.append("")
    A.append("| tool | version | expected match |")
    A.append("|---|---|---|")
    for t, v in meta["tool_versions"].items():
        A.append(f"| {t} | `{v.get('version')}` | {v.get('expected_match')} |")
    A.append("")
    A.append(f"- Tool resolution source: `{meta['tool_provenance']['resolution_source']}`.")
    A.append(f"- Acquisition/provisioning: {meta['tool_provenance']['acquisition']}")
    A.append(f"- SBY command: `{meta['tool_provenance']['sby_command']}`")
    A.append(f"- Verilator command: `{meta['tool_provenance']['verilator_command']}`")
    A.append(f"- Yosys concurrent-SVA negative command: `{meta['tool_provenance']['yosys_negative_command']}`")
    A.append("- Reproduce: `python3 research/explorations/sva-fpv/run.py`.")
    A.append("")
    A.append("| role | path | size | SHA-256 | expected match |")
    A.append("|---|---|---:|---|---|")
    for e in res["inputs"]:
        A.append(f"| {e['role']} | `{e['path']}` | {e['size']} | `{e['sha256']}` | {e['match']} |")
    A.append("")
    A.append("## SVA/SystemVerilog interop (two-stage flow)")
    A.append("")
    A.append("Conversion rules: concurrent SVA candidate strings are syntax-checked")
    A.append("with Verilator `--lint-only -Wall`. Yosys 0.71's formal frontend cannot")
    A.append("parse concurrent SVA (`assert property`, `property ... endproperty`),")
    A.append("so the same properties are expressed as immediate `assert(...)` inside")
    A.append("wrapper modules using `prev_*` registers, monitor counters/queues, an")
    A.append("initial-reset assumption (`if (!f_past_valid) assume(!rst_n);`), and")
    A.append("history monitors equivalent to `$past`/temporal references.")
    A.append("")
    A.append("### Verilator concurrent-SVA lint")
    A.append("")
    A.append("| target | path | status | exit | log |")
    A.append("|---|---|---|---:|---|")
    for x in res["sva_interop"]["verilator_lint"]:
        A.append(f"| {x['target']} | `{x['path']}` | {x['status']} | {x['exit_code']} | `{x['log']}` |")
    A.append("")
    A.append("### Yosys 0.71 concurrent-SVA negative result")
    A.append("")
    A.append("| target | path | exit | errors | rejected as expected | log |")
    A.append("|---|---|---:|---|---|---|")
    for x in res["sva_interop"]["yosys_concurrent_sva_negative"]:
        A.append(f"| {x['target']} | `{x['path']}` | {x['exit_code']} | "
                 f"`{x['errors']}` | {x['rejected_as_expected']} | `{x['log']}` |")
    A.append("")
    A.append(f"- Status policy: `{cfg['status_policy']}`")
    A.append(f"- Detection definitions: `{res['detection_definitions']}`")
    groups = cfg.get("candidate_groups", {})
    A.append(f"- Candidate groups: baseline provenance `{groups.get('baseline', {}).get('provenance')}`; "
             f"generated provenance `{groups.get('generated', {}).get('provenance')}`; "
             f"LLM used: `{groups.get('llm_used')}` — {groups.get('llm_note')}")
    ind = cfg.get("induction_conditions", {})
    A.append(f"- Induction conditions: `{ind.get('mode')}`; extra invariants: `{ind.get('extra_invariants')}`; "
             f"observed: {ind.get('observed')}; claim: {ind.get('claim')}")
    A.append(f"- Bounded scope: {cfg.get('bounded_scope')}")
    A.append("")
    A.append("### Assertion catalog (SVA source text and immediate conversion)")
    A.append("")
    A.append("| id | set | group | meaning | concurrent SVA text | immediate wrapper form | wrapper line |")
    A.append("|---|---|---|---|---|---|---:|")
    for a in res["assertion_catalog"]:
        A.append(f"| `{a['id']}` | {a['set']} | {a['group']} | {a['meaning']} | "
                 f"`{a['sva_text']}` | `{a['immediate_form']}` | {a['wrapper_line']} |")
    A.append("")
    A.append("All catalog entries have `llm_used=false`; baseline and generated groups are")
    A.append("distinguished above. Conversion from concurrent SVA to immediate asserts is")
    A.append("manual/template translation, not a semantic proof of equivalence of the forms.")
    A.append("")
    A.append("## Golden formal runs (BMC / cover-witness / induction attempt)")
    A.append("")
    A.append("| set | target | top | properties | BMC depth | BMC | cover | covers reached/expected | induction attempt (depth) |")
    A.append("|---|---|---|---:|---:|---|---|---|---|")
    ps_by_set = {p["set"]: p for p in cfg["property_sets"]}
    for r in res["golden_runs"]:
        pcount = len(ps_by_set.get(r["set"], {}).get("properties", []))
        A.append(f"| {r['set']} | {r['target']} | `{r['top']}` | "
                 f"{pcount} | {cfg['bmc_depth']} | "
                 f"{r['bmc']['status']} | {r['cover']['status']} | "
                 f"{r['cover']['covers_reached']}/{r['witness_covers_expected']} | "
                 f"{r['induction_attempt']['status']} ({cfg['prove_depth']}) |")
    A.append("")
    A.append("Property sets:")
    for ps in cfg["property_sets"]:
        A.append(f"- `{ps['set']}` (`{ps['top']}`, {ps['assertions_count']} assertions): " +
                 "; ".join(ps["properties"]))
    A.append("")
    A.append("Broken-property controls (intentionally appended false assertion must fail with CEX):")
    A.append("")
    A.append("| set | target | status | detected | CEX JSON | log |")
    A.append("|---|---|---|---|---|---|")
    for b in res["broken_property_controls"]:
        A.append(f"| {b['set']} | {b['target']} | {b['status']} | {b['detected']} | "
                 f"`{b.get('cex_json')}` | `{b['log']}` |")
    A.append("")
    A.append("Broken-constraint / vacuity controls:")
    A.append("")
    A.append("| set | target | constraint | status | covers reached | detected | witness JSON | log |")
    A.append("|---|---|---|---|---:|---|---|---|")
    for b in res.get("broken_constraint_controls", []):
        A.append(f"| {b['set']} | {b['target']} | {b['constraint']} | {b['status']} | "
                 f"{b.get('covers_reached')} | {b.get('detected_vacuity')} | "
                 f"`{b.get('witness_json')}` | `{b['log']}` |")
    A.append("")
    A.append("Note: induction attempts returned `inconclusive` for rr_generated and")
    A.append("both FIFO sets (monitor-state induction needs an invariant); they are")
    A.append("reported as inconclusive, not pass. The primary bounded BMC runs all")
    A.append("pass at depth 8. Broken constraint permanently assumes reset, making")
    A.append("cover witnesses unreachable; its cover run is detected as non-vacuous failure.")
    A.append("")
    A.append("## Mutants and kill rates")
    A.append("")
    A.append(f"- Mutants total: {len(res['mutants'])} ("
             f"{sum(1 for m in res['mutants'] if m['target']=='rr_arbiter')} rr_arbiter, "
             f"{sum(1 for m in res['mutants'] if m['target']=='sync_fifo')} sync_fifo)")
    A.append("")
    A.append("| mutant | target | description | rr_baseline | rr_generated | fifo_baseline | fifo_generated |")
    A.append("|---|---|---|---|---|---|---|")
    for m in res["kill_matrix"]:
        A.append(f"| `{m['mutant']}` | {m['target']} | {m['description']} | "
                 f"{m.get('rr_baseline', '—')} | {m.get('rr_generated', '—')} | "
                 f"{m.get('fifo_baseline', '—')} | {m.get('fifo_generated', '—')} |")
    A.append("")
    A.append("| target:set | mutants | killed | kill rate | status counts | survived mutants |")
    A.append("|---|---:|---:|---:|---|---|")
    for k, v in res["kill_stats"].items():
        A.append(f"| {k} | {v['mutants_total']} | {v['killed']} | {v['kill_rate']} | "
                 f"`{v['status_counts']}` | `{v.get('survived_mutants')}` |")
    A.append("")
    A.append("Per-mutant killed-by-assertion evidence:")
    A.append("")
    A.append("| mutant | set | status | killed by assertions | CEX JSON | log |")
    A.append("|---|---|---|---|---|---|")
    for r in res["mutant_runs"]:
        A.append(f"| `{r['mutant']}` | {r['set']} | {r['status']} | "
                 f"`{r.get('killed_by_assertions')}` | `{r.get('cex_json')}` | `{r['log']}` |")
    A.append("")
    A.append("Assertion kill counts (number of mutants killed with that assertion reported):")
    A.append("")
    A.append("| set | assertion | kills |")
    A.append("|---|---|---:|")
    for set_name, counts in res.get("assertion_kill_counts", {}).items():
        for aid, cnt in counts.items():
            A.append(f"| {set_name} | `{aid}` | {cnt} |")
    A.append("")
    A.append("Mutant definitions / SHA / diffs:")
    for m in res["mutants"]:
        A.append(f"- `{m['id']}` ({m['target']}): {m['description']} — "
                 f"`{m['replacement_old']}` -> `{m['replacement_new']}` "
                 f"(mutant SHA-256 `{m['mutant_sha256']}`, diff `{m.get('diff_path')}` "
                 f"SHA-256 `{m.get('diff_sha256')}`)")
    A.append("")
    A.append("Status policy for kill accounting: killed iff SBY returns a counterexample")
    A.append("(`status=cex`); timeout/inconclusive/unsupported/fail/unknown are never")
    A.append("counted as pass or killed. Surviving mutants are disclosed above.")
    A.append("## CEX and witness artifacts")
    A.append("")
    A.append(f"- CEX files (`cex/`): {len(res.get('cex_files', []))} files — "
             + ", ".join(f"`{f}`" for f in res.get("cex_files", [])))
    A.append(f"- Witness files (`witnesses/`): {len(res.get('witness_files', []))} files — "
             + ", ".join(f"`{f}`" for f in res.get("witness_files", [])))
    A.append("- Mutant diffs stored under `mutants/*.diff`; each CEX JSON contains")
    A.append("  wrapper/DUT SHA-256, failed assertion IDs/messages, failed step, VCD")
    A.append("  reference where produced, log path, and reproduce command.")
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
    A.append("- Bounded BMC depth 8 is the primary formal evidence; unbounded proof is")
    A.append("  not claimed (induction attempt passes only for rr_baseline and is")
    A.append("  inconclusive for the other sets).")
    A.append("- Generated monitor properties are reference-style assertions; their")
    A.append("  higher kill rate reflects stronger template/monitor content, not LLM")
    A.append("  generation or a general claim about assertion design.")
    A.append(f"- Mutant set is small ({len(res['mutants'])} synthetic SV edits) and tests only these")
    A.append("  property sets; timeout/inconclusive/unsupported are never counted as pass")
    A.append("  or killed.")
    A.append("- No timing/glitch/metastability, physical/security, or publication")
    A.append("  claim; logs under `logs/` contain wall times/temp paths and are excluded")
    A.append("  from determinism.")
    A.append("")
    (d / "REPORT.md").write_text("\n".join(A) + "\n", encoding="utf-8")
    print(f"wrote {d / 'REPORT.md'} ({len(A)} lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

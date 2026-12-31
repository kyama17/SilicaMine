#!/usr/bin/env python3
"""Render REPORT.md for the prim_fifo_sync equivalence probe (T-025) from results.json."""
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
    meta, cfg = res["meta"], res["config"]
    A = []
    A.append("# T-025: prim_fifo_sync shim/adaptation equivalence (upstream vs patched)")
    A.append("")
    A.append("Formal equivalence extension of the T-013 probe3 `prim_count` shim")
    A.append("probe to the full OpenTitan `prim_fifo_sync` closure at `Depth=2,")
    A.append("Width=8, Pass=0, OutputZeroIfEmpty=1, NeverClears=0`, for `Secure=0`")
    A.append("and `Secure=1`.")
    A.append("")
    A.append("## Scope and non-claims")
    A.append("")
    A.append("- Read-only pinned upstream snapshot vs scratch patched/shim adapted gate;")
    A.append("  no existing task, shim, patch, JSON, or Lean file is modified.")
    A.append("- Claim tested: upstream unpatched `prim_fifo_sync` (2-D storage) is")
    A.append("  sequentially equivalent to the adapted gate (storage-flatten patch +")
    A.append("  `prim_util_pkg::vbits` assignment shim; Secure=1 additionally uses the")
    A.append("  existing `prim_count` / `prim_count_pkg` / `prim_flop` representation-only")
    A.append("  shims) for the two listed configs only.")
    A.append("- Not claimed: all Depth/Width/Pass/parameter combinations, Depth=0/1/other")
    A.append("  widths, full SystemVerilog semantics, X/4-state/Z behavior, timing/")
    A.append("  metastability, synthesis/gate-level, physical/security guarantees, new")
    A.append("  RTL vulnerabilities, or publication/artifact metadata changes.")
    A.append("- Reset model: SBY cycle 0 assumes `rst_ni=0` (first post-reset path),")
    A.append("  thereafter `rst_ni` and all other inputs including `clr_i` are free binary")
    A.append("  values (mid-stream reset and clear are covered). Yosys equiv/EQY apply")
    A.append("  `async2sync` and have no initial reset assumption; `rst_ni` is a free input.")
    A.append("- 2-state formal only: X/Z/4-state behavior is explicitly out of scope.")
    A.append("- `storage` is reset-less in upstream (`always_ff @(posedge clk_i)` with no")
    A.append("  reset branch) and is observable only through `rdata_o` when non-empty")
    A.append("  (`OutputZeroIfEmpty=1` forces 0 while empty). BMC/cover compare outputs on")
    A.append("  reset trajectories; `sby_prove_dbg` uses verification-only copies with an")
    A.append("  identical `dbg_state_o` observation port and asserts non-storage internal")
    A.append("  state equality, legal occupancy `depth_o <= 2`, and storage equality only")
    A.append("  for occupied slots (unoccupied reset-less storage is left unconstrained).")
    A.append("")
    A.append("## Provenance, tools, inputs and commands")
    A.append("")
    A.append(f"- Probe id: `{meta['probe_id']}`; upstream commit `{meta['upstream_commit']}`.")
    A.append(f"- Seed: {meta['seed']} (`{meta['seed_hex']}`): {meta['seed_usage']}.")
    A.append(f"- Builder script: `{meta['script_path']}` (SHA-256 `{meta['script_sha256']}`).")
    A.append(f"- Reproduce: `python3 research/explorations/prim-fifo-sync-equiv/run.py`.")
    A.append("")
    A.append("| tool | primary version | expected match |")
    A.append("|---|---|---|")
    for t, v in meta["tool_versions"].items():
        A.append(f"| {t} | `{v.get('version')}` | {v.get('expected_match')} |")
    A.append("")
    prov = meta["tool_provenance"]
    A.append(f"- Resolution source: `{prov['resolution_source']}`; permanent path "
             f"`{prov['permanent_path']}` present: `{prov['permanent_path_present']}`; "
             f"fallback path `{prov['fallback_path']}` present: `{prov['fallback_path_present']}`.")
    A.append("- Fallback versions (when present; used only if the permanent path is unavailable):")
    for t, v in prov.get("fallback_tool_versions", {}).items():
        A.append(f"  - {t}: `{v.get('version')}` (available={v.get('available')}, expected_match={v.get('expected_match')})")
    A.append(f"- Provisioning/acquisition: {prov['acquisition']}")
    A.append("- Commands:")
    for k, v in prov["commands"].items():
        A.append(f"  - `{k}`: `{v}`")
    A.append("")
    A.append("| role | path | size | SHA-256 | expected match |")
    A.append("|---|---|---:|---|---|")
    for e in res["inputs"]:
        A.append(f"| {e['role']} | `{e['path']}` | {e['size']} | `{e['sha256']}` | {e['match']} |")
    A.append("")
    A.append("Source manifest and promoted-shim consistency:")
    smc = res["controls"].get("source_manifest_consistency", {"pass": None})
    A.append(f"- `source_manifest_consistency`: pass={smc.get('pass')}; upstream commit match="
             f"{smc.get('commit_match')}; upstream file checks="
             f"{len(smc.get('upstream_checks', []))}; shim checks="
             f"{len(smc.get('shim_checks', []))}.")
    for e in smc.get("shim_checks", []):
        A.append(f"  - `{e['file']}`: snapshot_matches_promoted={e['snapshot_matches_promoted']}, "
                 f"manifest_matches_snapshot={e['manifest_matches_snapshot']}")
    A.append("")
    A.append("## Transform checks and negative tool results")
    A.append("")
    for name, chk in res["transform_checks"].items():
        A.append(f"- `{name}`: pass={chk['pass']}")
        for k, v in chk.items():
            if k in ("pass", "changed_lines"):
                continue
            if k == "detail" and isinstance(v, dict):
                A.append(f"  - {k}: tokens={v.get('tokens')}; extra={ {kk: vv for kk, vv in v.items() if kk != 'tokens'} }")
            else:
                A.append(f"  - {k}: `{v}`")
        if "changed_lines" in chk:
            A.append(f"  - changed_lines ({len(chk['changed_lines'])}): `{chk['changed_lines']}`")
    A.append("")
    for name, dg in res["diagnostics"].items():
        A.append(f"- `{name}`: status={dg['status']}, exit={dg['exit_code']}, "
                 f"errors=`{dg['errors']}`, log=`{dg['log']}` — {dg['note']}")
    A.append("")
    A.append("## Semantics and detection scope")
    A.append("")
    for k, v in res["detection_definitions"].items():
        A.append(f"- `{k}`: {v}")
    A.append("")
    for k, v in cfg["claim_limits"].items():
        A.append(f"- claim limit `{k}`: {v}")
    A.append("")
    A.append("Representation-only proof grounds:")
    for t in cfg.get("transforms_claimed", []):
        A.append(f"- {t}")
    A.append(f"- Verification-only proof observation transform: `{cfg.get('sby_prove_dbg')}`")
    A.append("")
    A.append("## Equivalence results")
    A.append("")
    A.append(f"Parameters: `{cfg['parameters']}`; configs: `{cfg['configs']}`; "
             f"SBY BMC/cover/plain-prove depth {cfg['sby_bmc_depth']}; "
             f"EQY `{cfg['eqy_strategy']}`.")
    A.append("")
    A.append("| config | Secure | cells gold/gate | compile | proof compile | Yosys equiv (proven/unproven) | SBY BMC | cover (covers) | SBY prove plain | SBY prove dbg | EQY simple (partitions) |")
    A.append("|---|---:|---|---|---|---|---|---|---|---|---|")
    for e in res["equivalence"]:
        r = e["runs"]
        ye = r["yosys_equiv"]
        eq = r["eqy_simple"]
        gc = (e["compile"].get("gold_cells") or {}).get("cell_count")
        kc = (e["compile"].get("gate_cells") or {}).get("cell_count")
        A.append(f"| {e['config']} | {e['secure']} | {gc}/{kc} | {e['compile']['pass']} | "
                 f"{e['compile'].get('proof_pass')} | "
                 f"{ye['status']} ({ye.get('proven_cells')}/{ye.get('unproven_cells')}) | "
                 f"{r['sby_bmc']['status']} | {r['sby_cover']['status']} ({r['sby_cover']['covers_reached']}) | "
                 f"{r['sby_prove_plain']['status']} | {r['sby_prove_dbg']['status']} | "
                 f"{eq['status']} ({eq.get('proved_partitions')}) |")
    A.append("")
    A.append("Compiled JSON images are provenance-pinned by SHA-256 and cell counts in results;")
    A.append("Yosys equiv proves sequential equivalence after `async2sync`, EQY checks")
    A.append("bounded sat equivalence (depth 6), and SBY BMC/cover run depth 8.")
    A.append("SBY `prove_plain` induction attempts are recorded separately as inconclusive")
    A.append("(non-pass; no internal state observation) and are not counted as pass.")
    A.append("`sby_prove_dbg` uses verification-only gold/gate copies with identical")
    A.append("`dbg_state_o` observation ports (no shipped RTL change) and proves the")
    A.append("inductive invariant under the cycle-0 reset assumption.")
    A.append("")
    A.append("Outcome classification (only explicit `pass` is success):")
    A.append("")
    oc = res.get("outcome_summary", {})
    A.append(f"- Equivalence runs total: {oc.get('equivalence_runs_total')}; "
             f"pass: {oc.get('equivalence_pass_runs')}; status counts: "
             f"`{oc.get('equivalence_run_status_counts')}`")
    A.append(f"- Status policy check: `{res.get('status_policy_check', {})}`")
    A.append("")
    A.append("## Sabotage controls and CEX")
    A.append("")
    A.append(f"Sabotage cases: {oc.get('sabotage_case_count')}; detected with saved CEX: "
             f"{oc.get('sabotage_detected_count')}; run status counts: "
             f"`{oc.get('sabotage_run_status_counts')}`.")
    A.append("")
    A.append("| sabotage | target | scope | config | description | compile | Yosys equiv | SBY BMC | detected | CEX JSON | CEX VCD |")
    A.append("|---|---|---|---|---|---:|---|---|---|---|---|")
    for s in res["sabotage_controls"]:
        A.append(f"| {s['sabotage']} | {s['target']} | {s['scope']} | {s['config']} | "
                 f"{s['description']} | {s['compile_exit']} | "
                 f"{(s.get('yosys_equiv') or {}).get('status')} | "
                 f"{(s.get('sby_bmc') or {}).get('status')} | "
                 f"{s['detected']} | `{s.get('cex_json')}` | `{s.get('cex_vcd')}` |")
    A.append("")
    A.append("CEX files saved: " + ", ".join(f"`{x}`" for x in res["cex_files"]) + ".")
    A.append("Witness files saved: " + ", ".join(f"`{x}`" for x in res["witness_files"]) + ".")
    A.append("")
    A.append("## Controls, regressions and failures")
    A.append("")
    A.append("| control | pass |")
    A.append("|---|---|")
    for k, v in res["controls"].items():
        A.append(f"| {k} | {v['pass']} |")
    A.append("")
    A.append("| regression | command | exit | checks | pass | log |")
    A.append("|---|---|---:|---:|---|---|")
    for k, v in res["regression_checks"].items():
        A.append(f"| {k} | `{v['command']}` | {v['exit_code']} | {v.get('checks')} | {v['pass']} | `{v['log']}` |")
    A.append("")
    A.append(f"- Failures: `{res['failures']}`.")
    A.append("")
    A.append("## Reproducibility, determinism and invariants")
    A.append("")
    rep = res.get("reproducibility", {})
    A.append(f"- Method: {rep.get('method')}.")
    A.append(f"- Clean-checkout expectation: {rep.get('clean_checkout_expectation')}.")
    A.append(f"- Excluded from byte-identical outputs: `{rep.get('excluded')}`.")
    A.append("- Determinism: fixed placeholder seed 0; generated numeric counts come")
    A.append("  from `results.json`/`manifest.json`; no timestamps or absolute repo paths")
    A.append("  appear in deterministic outputs.")
    A.append("- Existing dirty files and frozen task artifacts are untouched; only this")
    A.append("  new exploration directory is added.")
    A.append("")
    A.append("## Limitations")
    A.append("")
    A.append("- Tested only the two listed configs (`Secure=0/1`, Depth=2, Width=8, Pass=0,")
    A.append("  OutputZeroIfEmpty=1, NeverClears=0); no parameter-wide proof.")
    A.append("- 2-state formal only; X/Z/4-state behavior is not modeled.")
    A.append("- SBY BMC/cover depth 8 and EQY sat depth 6 are bounded; SBY prove_plain")
    A.append("  induction attempts are inconclusive and not counted as pass; unbounded")
    A.append("  k-induction claim uses `sby_prove_dbg` verification-only observation copies")
    A.append("  and the stated occupancy/storage invariant.")
    A.append("- Upstream gold is parsed by `yosys-slang` `read_slang` because built-in")
    A.append("  Yosys 0.71 rejects upstream `prim_util_pkg` return and unpatched 2-D")
    A.append("  storage; these negative tool results are recorded.")
    A.append("- `prim_util_pkg` vbits check is a textual/numeric check for the used")
    A.append("  function, not a general package equivalence proof; unused upstream")
    A.append("  functions are dropped by the shim.")
    A.append("- Transform checks for `prim_count_pkg`, `prim_flop` rename-only, and")
    A.append("  `prim_count` representation are sabotage-checked text/local evidence;")
    A.append("  formal equivalence covers only the listed configs.")
    A.append("- prove_dbg observation ports and the occupancy invariant are verification-")
    A.append("  only proof transforms, not shipped RTL changes.")
    A.append("- No timing/glitch/metastability, synthesis/gate-level, physical/security,")
    A.append("  new vulnerability, or publication/artifact metadata claim.")
    A.append("")
    (d / "REPORT.md").write_text("\n".join(A) + "\n", encoding="utf-8")
    print(f"wrote {d / 'REPORT.md'} ({len(A)} lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

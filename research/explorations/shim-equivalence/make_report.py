#!/usr/bin/env python3
"""Render REPORT.md for the shim-equivalence probe from results.json."""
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
    L: list[str] = []
    A = L.append
    A("# T-013 probe3: prim_count representation-only shim equivalence")
    A("")
    A("Exploration probe for the (2c) shim / equivalence requirement. It compares")
    A("the existing `prim_fifo_secure` shim files (read-only pin) against the pinned")
    A("upstream OpenTitan files with Yosys 0.71+164 (`read_slang` plugin), SBY and")
    A("EQY for small `prim_count` parameter instances.")
    A("")
    A("## Scope and non-claims")
    A("")
    A("- **Claim under test**: the existing `prim_count` shim is representation-only")
    A("  relative to upstream `prim_count.sv` for the tested parameter instances")
    A("  (`Width=2/ResetValue=0`, `Width=2/ResetValue=1`, `Width=3/ResetValue=2`,")
    A("  `PossibleActions=4'hF` default), as checked by Yosys equiv/SBY/EQY.")
    A("- **Not claimed**: full `prim_fifo_sync` or other module equivalence;")
    A("  synthesis/gate-level/physical equivalence; X/4-state or timing/glitch/")
    A("  metastability behavior; arbitrary parameter sweep beyond the listed")
    A("  configs; INC_ASSERT assertion behavior (assertions are preprocessed out);")
    A("  physical/security/fault-completeness guarantees; publication or artifact")
    A("  metadata changes.")
    A("- Inputs are read-only snapshots; existing tasks/contracts/JSON/Lean/")
    A("  crosscheck scripts are not modified.")
    A("")
    A("## Provenance, tools and reproduction")
    A("")
    A(f"- Probe id: `{meta['probe_id']}`; subject: {meta['subject']}.")
    A(f"- Upstream: `{meta['upstream']}` commit `{meta['upstream_commit']}`.")
    A(f"- Builder script: `{meta['script_path']}` (SHA-256 `{meta['script_sha256']}`).")
    A(f"- Seed: {meta['seed']} (`{meta['seed_hex']}`): {meta['seed_usage']}.")
    A("- Reproduce: `python3 research/explorations/shim-equivalence/run.py`.")
    A("- Determinism: same Python/platform reruns/checkout paths give byte-identical")
    A("  `results.json`, `REPORT.md`, `README.md`, `manifest.json`; `logs/` and")
    A("  `run.log` contain tool output/timestamps wall-times and are excluded.")
    A("")
    A("### Tool versions")
    A("")
    A("| tool | version | expected |")
    A("|---|---|---|")
    for name, v in meta["tool_versions"].items():
        A(f"| {name} | `{v.get('version')}` | {v.get('expected_match')} |")
    A("")
    A(f"- Resolution source: `{meta['tool_provenance']['resolution_source']}`.")
    A(f"- Provisioning/acquisition: {meta['tool_provenance']['acquisition']}")
    A("")
    A("### Input pins (path + size + SHA-256; expected from repo manifests)")
    A("")
    A("| role | path | size | SHA-256 | match |")
    A("|---|---|---:|---|---|")
    for e in res["inputs"]:
        A(f"| {e['role']} | `{e['path']}` | {e['size']} | "
          f"`{e['sha256']}` | {e['match']} |")
    A("")
    A("## Shim transform scope and representation-only checks")
    A("")
    A("Transform claims (text in `results.json:config.transforms_claimed`):")
    A("")
    for line in cfg["transforms_claimed"]:
        A(f"- {line}")
    A("")
    A("| transform check | pass | sabotage detected |")
    A("|---|---|---|")
    tc = res["transform_checks"]
    A(f"| prim_count_pkg enum->localparam values | {tc['prim_count_pkg']['pass']} | "
      f"{tc['prim_count_pkg']['sabotage_constant_change_detected']} |")
    A(f"| prim_flop rename-only reconstructs upstream | "
      f"{tc['prim_flop_rename']['pass']} | "
      f"{tc['prim_flop_rename']['sabotage_body_change_detected']} |")
    A(f"| prim_count representation tokens | "
      f"{tc['prim_count_representation']['pass']} | "
      f"{tc['prim_count_representation']['sabotage_saturation_change_detected']} |")
    A("")
    A("The prim_count shim transform is additionally checked formally below")
    A("(stronger than textual token checks); the package check establishes exact")
    A("constant values/widths, and the flop check establishes byte-identical")
    A("rename-only reconstruction of upstream `prim_generic_flop.sv`.")
    A("")
    A("Transform check limits: these text/local checks are necessary")
    A("representation-only evidence and are sabotage-checked, but by themselves")
    A("they do not prove all active logic unchanged; the formal equivalence runs")
    A("below support only the listed parameter configs, not a parameter-wide proof.")
    A("")
    A("## Formal equivalence results")
    A("")
    A("Semantics/setup (from `results.json:config.semantics`):")
    A("")
    for k, v in cfg["semantics"].items():
        A(f"- `{k}`: {v}.")
    A(f"- SBY BMC depth: {cfg['sby_bmc_depth']}; SBY prove depth: {cfg['sby_prove_depth']}; "
      f"EQY: strategy `{cfg['eqy_strategy']['name']}`, `use {cfg['eqy_strategy']['engine']}`, "
      f"depth {cfg['eqy_strategy']['depth']}.")
    limits = cfg.get("claim_limits", {})
    if limits:
        A("")
        A("Claim limits (explicit):")
        for k, v in limits.items():
            A(f"- `{k}`: {v}")
    A("")
    A("### Commands")
    A("")
    for k, v in (cfg.get("commands") or {}).items():
        if isinstance(v, dict):
            for kk, vv in v.items():
                A(f"- `{k}.{kk}`: `{vv}`")
        else:
            A(f"- `{k}`: `{v}`")
    A("")
    A("| config | Width | ResetValue | Yosys equiv (cells proven/unproven) | SBY BMC plain | SBY prove (+dbg state) | EQY simple (partitions proved) |")
    A("|---|---:|---:|---|---|---|---|")
    for c in res["equivalence"]:
        r = c["runs"]
        ye = r["yosys_equiv"]
        bmc = r["sby_bmc_plain"]
        pv = r["sby_prove_dbg"]
        eq = r["eqy_simple"]
        A(f"| {c['name']} | {c['width']} | {c['reset_value']} | "
          f"{ye['status']} ({ye.get('proven_cells')}/{ye.get('unproven_cells')}) | "
          f"{bmc['status']} | {pv['status']} | "
          f"{eq['status']} ({eq.get('proved_partitions')}) |")
    A("")
    A("- `yosys_equiv`: `read_slang` compiles gold/gate separately, `async2sync`,")
    A("  `equiv_make` + `equiv_simple` + `equiv_induct` + `equiv_status -assert`.")
    A("- `sby_bmc_plain`: bounded miter on original interfaces with initial-reset")
    A("  assumption (`mode bmc`, depth 12, `smtbmc bitwuzla`); outputs compared.")
    A("- `sby_prove_dbg`: unbounded `mode prove` (k-induction) with identical")
    A("  `dbg_state_o = {err_q, cnt_q}` observation outputs added to both")
    A("  verification copies (no logic change), plus output assertions.")
    A("- `eqy_simple`: EQY partition equivalence on compiled JSON (`sat`, depth 10);")
    A("  both designs use the same `prim_flop` shim flop while gold uses upstream")
    A("  `prim_count.sv` + `prim_count_pkg.sv` and gate uses shim `prim_count.sv`.")
    A("")
    A("## Sabotage controls")
    A("")
    A("| sabotage | description | Yosys equiv | SBY BMC | CEX step | detected | log |")
    A("|---|---|---|---|---:|---|---|")
    for s in res["sabotage_controls"]:
        y = s["yosys_equiv"]
        b = s["sby_bmc"]
        A(f"| {s['name']} | {s['description']} | {y['status']} | "
          f"{b['status']} | {b.get('cex_step')} | {s['detected']} | "
          f"`{b.get('log')}` |")
    A("")
    A("Both semantically broken shim variants are rejected by both the Yosys")
    A("equivalence flow and SBY BMC (counterexample found); CEX VCD files are")
    A("saved under `logs/` when produced.")
    A("")
    A("## Negative results and tool constraints (not hidden)")
    A("")
    A(f"- **Built-in Yosys 0.71 `read_verilog -sv` limitation**: "
      f"{res['diagnostics']['builtin_read_verilog_limitation']['status']}; "
      f"exit codes `{res['diagnostics']['builtin_read_verilog_limitation']['exit_codes']}`; "
      f"errors `{res['diagnostics']['builtin_read_verilog_limitation']['errors']}`. "
      f"Resolution: {res['diagnostics']['builtin_read_verilog_limitation']['resolution']}")
    A(f"- **Async-FF normalization needed**: "
      f"{res['diagnostics']['equiv_requires_async2sync']['status']}; "
      f"exit code `{res['diagnostics']['equiv_requires_async2sync']['exit_code']}`; "
      f"errors `{res['diagnostics']['equiv_requires_async2sync']['errors']}`. "
      f"Resolution: {res['diagnostics']['equiv_requires_async2sync']['resolution']}")
    A(f"- **SBY prove without state observation**: status "
      f"`{res['diagnostics']['sby_prove_without_state_observation']['status']}` "
      f"(exit code {res['diagnostics']['sby_prove_without_state_observation']['exit_code']}); "
      f"expected `{res['diagnostics']['sby_prove_without_state_observation']['expected']}`. "
      f"{res['diagnostics']['sby_prove_without_state_observation']['note']}")
    A("- Full logs for all runs are in `logs/` (excluded from byte-identical")
    A("  determinism claims because tools print wall times/absolute temp paths).")
    A("")
    A("## Outcome classification (pass / CEX / inconclusive / unsupported / timeout)")
    A("")
    outs = res.get("outcome_summary", {})
    A(f"- Rule: {outs.get('pass_rule', '')}")
    A(f"- Positive equivalence runs: {outs.get('positive_equivalence_pass')}/"
      f"{outs.get('positive_equivalence_runs')} pass; sabotage controls detected: "
      f"{outs.get('sabotage_controls_detected')}/{outs.get('sabotage_controls')}.")
    A("")
    A("| status | count |")
    A("|---|---:|")
    for k, v in (outs.get("status_counts") or {}).items():
        A(f"| {k} | {v} |")
    A("")
    A(f"- Diagnostic statuses: `{outs.get('diagnostic_statuses')}`")
    A("- CEX traces from sabotage controls are saved under `logs/` (`*_trace.vcd`);")
    A("  timeout/inconclusive/unsupported are never counted as pass.")
    A("")
    A("## Controls and existing regression")
    A("")
    A("| control | pass |")
    A("|---|---|")
    for name, c in res["controls"].items():
        A(f"| {name} | {c['pass']} |")
    A("")
    A(f"- Failures: `{res['failures']}`.")
    A("")
    A("| existing regression | command | exit | pass | log |")
    A("|---|---|---:|---|---|")
    for name, reg in res["regression_checks"].items():
        checks = f" (checks {reg.get('checks')})" if reg.get("checks") is not None else ""
        A(f"| {name} | `{reg['command']}` | {reg['exit_code']} | {reg['pass']}{checks} | `{reg['log']}` |")
    A("")
    A("## Limitations")
    A("")
    A("- Formal equivalence covers `prim_count` only for the listed parameter")
    A("  instances and default `PossibleActions=4'hF`; not a parameter-wide proof.")
    A("- The Yosys equiv/SBY/EQY runs operate after tool normalization")
    A("  (`async2sync`, packetized/2-state SMT bitvectors); X/4-state semantics have")
    A("  no representation in these tools and are out of scope.")
    A("- The gold RTL is parsed by the `yosys-slang` plugin (required because the")
    A("  built-in Yosys 0.71 frontend rejects upstream enum/import syntax); this is a")
    A("  trusted tool dependency recorded with version/hash provenance.")
    A("- The unbounded SBY proof uses verification-only copies with an added")
    A("  internal-state observation port applied identically to gold and gate;")
    A("  this is a proof harness transform, not part of the shipped shim.")
    A("- `prim_util_pkg.sv` is pinned/checked for snapshot consistency but is not")
    A("  instantiated by `prim_count`; assertion code (`INC_ASSERT`) is excluded.")
    A("- Bounded results are only for the stated depths: SBY BMC depth 12 and EQY")
    A("  sat depth 10; no claim is made for longer bounds. SBY prove is k-induction")
    A("  unbounded only under its reset/state-observation assumptions.")
    A("- Active-logic invariance beyond the tested parameter configs is not proved")
    A("  by the textual transform checks; the formal runs cover only the listed")
    A("  instances. `step_i`, `set_cnt_i`, `commit_i` and all other inputs are")
    A("  unconstrained after the initial reset assumption.")
    A("- No physical-fault, security, synthesis-quality, or publication claim is")
    A("  made; this is an exploration artifact only.")
    A("")

    (d / "REPORT.md").write_text("\n".join(L), encoding="utf-8")
    print(f"wrote {d / 'REPORT.md'} ({len(L)} lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

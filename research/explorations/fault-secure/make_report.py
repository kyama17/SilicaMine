#!/usr/bin/env python3
"""Render REPORT.md from script-generated results.json (no handwritten counts)."""
from __future__ import annotations

import argparse
import json
from pathlib import Path


def pct(n, d):
    return f"{(100.0 * n / d):.1f}%" if d else "n/a"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dir", type=Path, required=True)
    args = ap.parse_args()
    d = args.dir
    res = json.loads((d / "results.json").read_text(encoding="utf-8"))
    meta = res["meta"]
    ff = res["fault_free_separation"]
    rows = res["rows"]

    def get_row(kind, field, bit, value=None):
        for r in rows:
            if r["fault_class"] == kind and r["field"] == field and r["bit"] == bit:
                if value is None or r["value"] == value:
                    return r
        return None

    L = []
    A = L.append
    A("# Fault-injection probe: pinned prim_fifo_sync Secure=1 (140-cell JSON)")
    A("")
    A("Exploration probe for T-013 (non-Lean chip-verification exploration).")
    A("Synthetic 2-state sensitivity analysis on the existing #148 pinned image;")
    A("not a publication and not a physical/security guarantee.")
    A("")
    A("## Provenance, inputs and reproduction")
    A("")
    A(f"- Probe id: `{meta['probe_id']}`.")
    A(f"- Pinned JSON: `{meta['json_path']}` (size {meta['json_size']} bytes, SHA-256 `{meta['json_sha256']}`).")
    A(f"- Evaluator source: `{meta['crosscheck_path']}` (size {meta['crosscheck_size']} bytes, SHA-256 `{meta['crosscheck_sha256']}`).")
    A(f"- Campaign script: `{meta['script_path']}` (SHA-256 `{meta['script_sha256']}`).")
    A(f"- Tool: Python {meta['tool_versions']['python']} ({meta['tool_versions']['implementation']}), stdlib only.")
    A(f"- Seed: {meta['seed']} (`{meta['seed_hex']}`); traces: {meta['traces']}; normal cycles: {meta['trace_cycles']}; fault runs: {meta['total_fault_runs']}; quick={meta['quick']}.")
    A("- Reproduce from the repository root: `python3 research/explorations/fault-secure/run.py`.")
    A("- Determinism: on the same Python/platform, reruns and different checkout")
    A("  paths produce byte-identical `results.json`, `fault_summary.csv`,")
    A("  `counterexamples.*`, and `REPORT.md` (no absolute repo path or timestamps;")
    A("  `run.log` is excluded because it records wall times).")
    A("- Single-entry runner also executes the unchanged existing crosscheck")
    A("  `python3 scripts/crosscheck/prim-fifo-secure.py` and records its exit code,")
    A("  pass flag and checks count in `manifest.json` / `run.log`.")
    A("- Inputs are read-only snapshots; `research/tasks/**`, `scripts/crosscheck/**`")
    A("  and existing frozen artifacts were not modified.")
    A("")
    A("## Scope and relation to existing assets")
    A("")
    A("- Reuses the exact 140-cell netlist evaluator (`Netlist`) from")
    A("  `scripts/crosscheck/prim-fifo-secure.py` and the pinned Secure=1 JSON.")
    A("- Evaluates the pinned image cell-by-cell in 2-state logic; no Lean")
    A("  re-proof, no Yosys re-run, no waveform/timing model.")
    A("- Targets register faults only (see fault model below); combinational-cell")
    A("  output faults, clock/reset-network faults, physical fault models, X/4-state,")
    A("  and multi-fault campaigns are out of scope.")
    A("")
    A("## Fault model and detection definitions")
    A("")
    A("Fault models (from `results.json:meta.fault_models`):")
    A("")
    for line in meta["fault_models"]:
        A(f"- {line}")
    A("")
    A("Configuration and sampling:")
    A("")
    cfg = res["config"]
    A(f"- `clr_i={cfg['clr_i']}`; seed `{cfg['seed_hex']}`; {cfg['traces_count']} traces / {cfg['trace_cycles']} normal cycles.")
    A(f"- Trajectory: {res['detection_definitions']['projection_trajectory']}.")
    A(f"- Observation: {res['detection_definitions']['observation_convention']}.")
    for k, v in cfg["injection_schedule"].items():
        A(f"- Injection schedule `{k}`: {v}.")
    A(f"- Initial storage: {cfg['initial_storage']}.")
    A("")
    A("Detection definitions (from `results.json:detection_definitions`; flags")
    A("are independent, so `detected` is the union and categories can overlap):")
    A("")
    for k in ("observable_detected", "err_o_flag", "functional_output_mismatch",
              "silent_corruption", "err_only", "both_err_and_functional",
              "undetected", "state_diff", "invariant_violated"):
        A(f"- `{k}`: {res['detection_definitions'][k]}.")
    A("")
    A("## Fault-free separation and controls")
    A("")
    A(f"- Normal steps checked against independent hand model + `Gen` projection: {ff['normal_steps_checked']}.")
    A(f"- Reset-state mismatches: {ff['reset_state_mismatches']}; hand-model/Gen mismatches: {ff['hand_model_gen_mismatches']}; invariant violations: {ff['invariant_violations']}; `err_o != 0`: {ff['err_o_nonzero']}.")
    A(f"- Fault-free pass: `{ff['pass']}`. All detections below are relative to this fault-free trajectory per trace.")
    A("")
    A("| control | pass | detail |")
    A("|---|---|---|")
    for name, c in res["controls"].items():
        A(f"| {name} | {c['pass']} | `{json.dumps(c['detail'], ensure_ascii=False)}` |")
    A("")
    A(f"- Failures recorded by the script: `{res['failures']}`.")
    A("")
    A("## Detection overview by fault class")
    A("")
    A("`det/runs` = observable output mismatch (union of functional and `err_o`);")
    A("`silent` = functional mismatch while `err_o` stayed equal to golden (0);")
    A("`err_only` and `both` partition the remaining observed runs; `undet` = no")
    A("output/err mismatch within the finite horizon (internal state may still differ).")
    A("")
    A("| class | variants | runs | detected | det. rate | functional mismatch | `err_o` flagged | silent corruption | err-only | both | undetected | invariant violated |")
    A("|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for kind in ("flip", "stuck0", "stuck1", "arst_bitflip", "spurious_reset"):
        c = res["by_class"][kind]
        A(f"| {kind} | {c['faults']} | {c['runs']} | {c['detected']} | "
          f"{pct(c['detected'], c['runs'])} | {c['functional_mismatch']} | "
          f"{c['err_flagged']} | {c['silent_corruption']} | {c['err_only']} | "
          f"{c['both_err_and_functional']} | {c['undetected']} | "
          f"{c['invariant_violated']} |")
    A("")
    A("### Detection by fault location (detected/runs)")
    A("")
    cats = ["wptrPri", "wptrSec", "rptrPri", "rptrSec", "error_flags",
            "underRst", "storage", "reset_control"]
    A("| location | flip | stuck0 | stuck1 | arst_bitflip | spurious_reset |")
    A("|---|---|---|---|---|---|")
    for cat in cats:
        if cat not in res["by_category"]:
            continue
        entries = []
        for kind in ("flip", "stuck0", "stuck1", "arst_bitflip", "spurious_reset"):
            e = res["by_category"][cat].get(kind)
            if not e:
                entries.append("—")
            else:
                entries.append(f"{e['detected']}/{e['runs']} ({pct(e['detected'], e['runs'])})")
        A(f"| {cat} | " + " | ".join(entries) + " |")
    A("")
    A("### Non-storage single-bit details")
    A("")
    A("Cell format: `detected/runs (silent corruption / err_o flagged / undetected)`.")
    A("")
    non_storage = [
        ("wptrPri", 0), ("wptrPri", 1), ("wptrSec", 0), ("wptrSec", 1),
        ("rptrPri", 0), ("rptrPri", 1), ("rptrSec", 0), ("rptrSec", 1),
        ("wErr", 0), ("rErr", 0), ("underRst", 0),
    ]
    A("| bit | flip | stuck0 | stuck1 |")
    A("|---|---|---|---|")
    for field, bit in non_storage:
        cells = []
        for kind in ("flip", "stuck0", "stuck1"):
            r = get_row(kind, field, bit)
            if not r:
                cells.append("—")
            else:
                cells.append(
                    f"{r['detected']}/{r['runs']} "
                    f"(silent {r['silent_corruption']} / err {r['err_flagged']} / "
                    f"undet {r['runs'] - r['detected']})")
        A(f"| {field}[{bit}] | " + " | ".join(cells) + " |")
    A("")
    A("### Storage bits 0..15")
    A("")
    A("| bit | flip det. | stuck0 det. | stuck1 det. |")
    A("|---|---:|---:|---:|")
    for bit in range(16):
        cells = []
        for kind in ("flip", "stuck0", "stuck1"):
            r = get_row(kind, "storage", bit)
            cells.append(f"{r['detected']}/{r['runs']}" if r else "—")
        A(f"| storage[{bit}] | " + " | ".join(cells) + " |")
    A("")
    A("### ARST_VALUE bit flips and spurious reset")
    A("")
    A("| field | bit | faulty value | detected/runs | err_o flagged | functional mismatch | silent corruption | invariant violated |")
    A("|---|---:|---:|---|---:|---:|---:|---:|")
    for r in rows:
        if r["fault_class"] == "arst_bitflip":
            A(f"| {r['field']} | {r['bit']} | {r['value']} | {r['detected']}/{r['runs']} | "
              f"{r['err_flagged']} | {r['functional_mismatch']} | "
              f"{r['silent_corruption']} | {r['invariant_violated']} |")
    A("")
    A("Spurious one-cycle `rst_ni=0` pulse on the pristine netlist:")
    A("")
    for r in rows:
        if r["fault_class"] == "spurious_reset":
            A(f"- {r['detected']}/{r['runs']} detected by output mismatch; `err_o` flagged {r['err_flagged']}; "
              f"functional mismatch {r['functional_mismatch']}; silent corruption {r['silent_corruption']}; "
              f"invariant violated {r['invariant_violated']}; state diverged {r['state_diff']}.")
            A("  This class is a separate one-cycle reset event (mid-stream reset caveat),")
            A("  not mixed into the register-bit fault totals.")
    A("")
    A("## Undetected corners and observations")
    A("")
    A("Rows with at least one undetected run (sorted by undetected fraction; full")
    A("detail in `fault_summary.csv` and `results.json:rows`):")
    A("")
    A("| class | bit | value | undetected/runs | silent state-only |")
    A("|---|---|---:|---|---:|")
    for u in res["undetected_summary"][:40]:
        A(f"| {u['fault_class']} | {u['label']} | {u['value']} | "
          f"{u['undetected_runs']}/{u['runs']} | {u['silent_state_only']} |")
    A("")
    # Evidence-based observations from the generated results.
    for kind in ("flip", "stuck0", "stuck1"):
        zero = [r for r in rows if r["fault_class"] == kind and r["detected"] == 0]
        if zero:
            labels = ", ".join(sorted({f"{r['field']}[{r['bit']}]" for r in zero}))
            A(f"- **{kind} with zero observable detection**: {labels}. "
              "These faults do not change any output port on the tested traces.")
    A("- **`err_o` separation**: `err_o` assertion, functional-only mismatch (silent")
    A("  corruption), and undetected runs are counted independently in every table above.")
    A("  A functional mismatch with `err_o=0` is still observable (silent corruption),")
    A("  not \"undetected\".")
    A("- **Error-register stuck-at-0**: `wErr`/`rErr` are 0 on legal trajectories, so a")
    A("  single stuck-at-0 fault on an error register does not raise `err_o` by itself")
    A("  (masking appears only in a multi-fault scenario, out of scope here).")
    A("- **`underRst` stuck-at-0**: after the deasserted reset cycle `underRst` is")
    A("  already 0; late stuck-at-0 injections are mostly behaviorally identical to")
    A("  the fault-free state. Stuck-at-1 or early injections can gate handshakes.")
    A("- **Storage bits**: observable only when the affected byte lane is read")
    A("  before the bit is overwritten; otherwise the state corrupts silently.")
    A("- **Secondary pointers / error registers**: outputs depend on the primary")
    A("  pointer, so secondary/error divergence is exposed on a subsequent clock via")
    A("  the redundant-counter check. Last-cycle injections can fall outside the finite")
    A("  trace horizon and are counted as undetected, not as impossible to detect.")
    A("- **ARST_VALUE and spurious reset**: reset-value-bit faults diverge in all")
    A("  sampled runs; a one-cycle spurious reset changes handshake outputs without")
    A("  asserting `err_o` and is kept as a separate class (mid-stream reset caveat).")
    A("")
    A("## Counterexample replays")
    A("")
    ce = d / "counterexamples.md"
    if ce.exists():
        A("Cycle-by-cycle replays of representative detected/silent cases are in")
        A("`counterexamples.md` and `counterexamples.json`. Excerpt:")
        A("")
        A("```markdown")
        A(ce.read_text(encoding="utf-8"))
        A("```")
    else:
        A("Run `counterexamples_replay.py` to generate cycle-by-cycle traces.")
    A("")
    A("## Limitations and non-claims")
    A("")
    A("- **Synthetic 2-state model only**: no X/4-state values, timing, glitches,")
    A("  metastability, pulse-width effects, or analog/physical fault modeling.")
    A("- **Register-bit faults only**: the 8 sequential cells (27 state bits) are")
    A("  covered for flip/stuck-at; combinational-cell output faults, clock/reset")
    A("  network faults, and combinational permanent faults were not injected.")
    A("- **Single fault only**: no multiple simultaneous faults or fault sequences;")
    A("  masking combinations (e.g. error flag stuck-at-0 plus pointer fault) are")
    A("  not explored.")
    random_tr = [t for t in cfg["traces"] if t["name"].startswith("random_")]
    directed_tr = [t for t in cfg["traces"] if t["name"].startswith("directed_")]
    A(f"- **Finite sampling, not a proof**: {len(cfg['traces'])} traces "
      f"({len(random_tr)} random, {len(directed_tr)} directed; "
      f"{cfg['trace_cycles']} normal cycles total; fixed seed `{cfg['seed_hex']}`); "
      "undetected means not detected within this campaign/horizon, not proven undetectable.")
    A("- **Stuck-at abstraction**: modeled as a permanent post-edge Q override from")
    A("  the injection cycle onward; reset cannot clear it; cell-library stuck-at")
    A("  fault semantics were not derived.")
    A("- **`clr_i=0`** in the main campaign (contract scope); `clr_i=1` and mid-stream")
    A("  reset storage-write caveats are not mixed into the main totals.")
    A("- **No physical fault completeness, security guarantee, or real-chip claim**;")
    A("  results are exploratory sensitivity evidence for the synthetic model and")
    A("  not a publication/artifact metadata change.")
    A("")

    (d / "REPORT.md").write_text("\n".join(L), encoding="utf-8")
    print(f"wrote {d / 'REPORT.md'} ({len(L)} lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

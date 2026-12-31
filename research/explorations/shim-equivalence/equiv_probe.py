#!/usr/bin/env python3
"""prim_count representation-only shim equivalence probe (T-013 probe3).

Read-only pins the existing shim/upstream files, verifies representation-only
transform checks, and runs Yosys equiv / SBY / EQY flows for small parameter
instances from reset-deasserted trajectories.  No repository inputs are
modified; tool logs/workdirs are temporary except copied evidence logs.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

TOOL_EXPECT = {
    "yosys": ["Yosys 0.71+164", "git sha1 9e75a4385"],
    "sby": ["SBY v0.71-7-gb21f778"],
    "eqy": ["EQY v0.71-3-gd35005d"],
    "slang": ["slang version 12.1.0+42710c788"],
    "bitwuzla": ["0.9.1"],
    "z3": ["Z3 version 4.15.5"],
    "yosys-abc": ["UC Berkeley, ABC 1.01"],
}

CONFIGS = [
    {"name": "w2_r0", "width": 2, "reset_value": 0},
    {"name": "w2_r1", "width": 2, "reset_value": 1},
    {"name": "w3_r2", "width": 3, "reset_value": 2},
]


def find_repo(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit.resolve()
    env = os.environ.get("SILICAMINE_REPO")
    if env:
        return Path(env).resolve()
    here = Path(__file__).resolve().parent
    for cand in [here, *here.parents]:
        if (cand / "external/opentitan/sources-prim-fifo-secure.json").is_file():
            return cand
    raise SystemExit(
        "cannot locate repository root containing "
        "external/opentitan/sources-prim-fifo-secure.json; pass --repo or set SILICAMINE_REPO")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def relpath(path: Path, repo: Path) -> str:
    try:
        return str(path.resolve().relative_to(repo.resolve()))
    except ValueError:
        return str(path.resolve())


def strip_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    text = re.sub(r"//[^\n]*", "", text)
    return text


def norm_ws(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


def resolve_tool_dir(explicit: Path | None, repo: Path):
    candidates = []
    if explicit is not None:
        candidates.append(("explicit", explicit.resolve()))
    env = os.environ.get("OSS_CAD_SUITE_BIN")
    if env:
        candidates.append(("env:OSS_CAD_SUITE_BIN", Path(env).resolve()))
    # PATH lookup
    for name in ("yosys", "sby", "eqy"):
        w = shutil.which(name)
        if w:
            candidates.append(("PATH", Path(w).resolve().parent))
            break
    # Documented local provisioning path (volatile; recorded in manifest)
    fallback = Path("/tmp/opencode/ocs-second/oss-cad-suite/bin")
    if fallback.is_dir():
        candidates.append(("documented_local_fallback", fallback))
    for source, d in candidates:
        if all((d / t).is_file() for t in ("yosys", "sby", "eqy")):
            return d, source
    raise SystemExit(
        "cannot find yosys/sby/eqy; pass --tools-bin, set OSS_CAD_SUITE_BIN, "
        "or install a matching oss-cad-suite (see README)")


def run_cmd(cmd: list[str], cwd: Path, env: dict | None = None):
    cp = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, env=env)
    return cp.returncode, cp.stdout, cp.stderr


def parse_last_int(pattern: str, text: str):
    m = re.search(pattern, text)
    return int(m.group(1)) if m else None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, default=None)
    ap.add_argument("--out-dir", type=Path, default=Path(__file__).resolve().parent)
    ap.add_argument("--tools-bin", type=Path, default=None)
    args = ap.parse_args()
    repo = find_repo(args.repo)
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    logs_dir = out_dir / "logs"
    logs_dir.mkdir(parents=True, exist_ok=True)

    failures: list[str] = []
    controls: dict[str, dict] = {}

    # ---------------- tools ----------------
    tool_dir, tool_source = resolve_tool_dir(args.tools_bin, repo)
    env = dict(os.environ)
    env["PATH"] = str(tool_dir) + os.pathsep + env.get("PATH", "")
    tool_versions = {}
    tool_args = {"yosys": ["--version"], "sby": ["--version"], "eqy": ["--version"],
                 "slang": ["--version"], "bitwuzla": ["--version"],
                 "z3": ["--version"], "yosys-abc": ["-h"]}
    for t in ("yosys", "sby", "eqy", "slang", "bitwuzla", "z3", "yosys-abc"):
        exe = tool_dir / t
        if not exe.is_file():
            tool_versions[t] = {"available": False, "version": None,
                                "expected_match": False}
            continue
        rc, out, err = run_cmd([str(exe)] + tool_args[t], repo, env)
        ver = (out.strip().splitlines() or err.strip().splitlines() or [""])[0]
        expected_match = (all(s in ver for s in TOOL_EXPECT[t]))
        tool_versions[t] = {
            "available": True, "version": ver, "exit_code": rc,
            "expected_match": expected_match,
            "used_directly": t in ("yosys", "sby", "eqy", "bitwuzla", "slang")}
    # Check yosys-slang plugin availability.
    rc_slang, out_slang, err_slang = run_cmd(
        [str(tool_dir / "yosys"), "-p", "help read_slang"], repo, env)
    slang_plugin_available = (rc_slang == 0 and "read_slang" in out_slang)
    controls["tool_versions_match"] = {
        "pass": all(v["expected_match"] for v in tool_versions.values()),
        "detail": {k: v["version"] for k, v in tool_versions.items()},
    }
    controls["yosys_slang_plugin_available"] = {
        "pass": bool(slang_plugin_available),
        "command": "yosys -p 'help read_slang'",
        "exit_code": rc_slang,
    }
    controls["tool_resolution"] = {
        "pass": True,
        "source": tool_source,
        "note": "tool binaries are not committed; see manifest tool_provenance.acquisition",
    }

    # ---------------- pinned inputs ----------------
    src_main = json.loads((repo / "external/opentitan/sources.json").read_text())
    src_secure = json.loads(
        (repo / "external/opentitan/sources-prim-fifo-secure.json").read_text())
    main_files = {e["path"]: e["sha256"] for e in src_main["files"]}
    secure_files = {e["path"]: e["sha256"] for e in src_secure["files"]}
    shim_entries = {Path(e["path"]).name: e for e in src_secure["shim"]}

    probe_up = repo / "research/explorations/shim-equivalence/inputs/upstream"
    repo_shim = repo / "research/tasks/prim-fifo-secure/probe/shim"
    ext_shim = repo / "external/opentitan/shim"
    expected_inputs = [
        ("research/explorations/shim-equivalence/inputs/upstream/prim_count.sv",
         secure_files.get("hw/ip/prim/rtl/prim_count.sv"), "upstream:prim_count"),
        ("research/explorations/shim-equivalence/inputs/upstream/prim_count_pkg.sv",
         secure_files.get("hw/ip/prim/rtl/prim_count_pkg.sv"), "upstream:prim_count_pkg"),
        ("research/explorations/shim-equivalence/inputs/upstream/prim_generic_flop.sv",
         secure_files.get("hw/ip/prim_generic/rtl/prim_generic_flop.sv"), "upstream:prim_generic_flop"),
        ("research/explorations/shim-equivalence/inputs/upstream/prim_assert.sv",
         main_files.get("hw/ip/prim/rtl/prim_assert.sv"), "upstream:prim_assert"),
        ("research/explorations/shim-equivalence/inputs/upstream/prim_assert_dummy_macros.svh",
         main_files.get("hw/ip/prim/rtl/prim_assert_dummy_macros.svh"), "upstream:assert_dummy_macros"),
        ("research/explorations/shim-equivalence/inputs/upstream/prim_assert_standard_macros.svh",
         main_files.get("hw/ip/prim/rtl/prim_assert_standard_macros.svh"), "upstream:assert_standard_macros"),
        ("research/explorations/shim-equivalence/inputs/upstream/prim_assert_yosys_macros.svh",
         main_files.get("hw/ip/prim/rtl/prim_assert_yosys_macros.svh"), "upstream:assert_yosys_macros"),
        ("research/explorations/shim-equivalence/inputs/upstream/prim_assert_sec_cm.svh",
         main_files.get("hw/ip/prim/rtl/prim_assert_sec_cm.svh"), "upstream:assert_sec_cm"),
        ("research/explorations/shim-equivalence/inputs/upstream/prim_flop_macros.sv",
         main_files.get("hw/ip/prim/rtl/prim_flop_macros.sv"), "upstream:prim_flop_macros"),
        ("research/explorations/shim-equivalence/inputs/upstream/LICENSE",
         src_secure.get("license_sha256"), "upstream:LICENSE"),
        ("research/tasks/prim-fifo-secure/probe/shim/prim_count.sv",
         shim_entries["prim_count.sv"]["sha256"], "shim:prim_count"),
        ("research/tasks/prim-fifo-secure/probe/shim/prim_count_pkg.sv",
         shim_entries["prim_count_pkg.sv"]["sha256"], "shim:prim_count_pkg"),
        ("research/tasks/prim-fifo-secure/probe/shim/prim_flop.sv",
         shim_entries["prim_flop.sv"]["sha256"], "shim:prim_flop"),
        ("research/tasks/prim-fifo-secure/probe/shim/prim_util_pkg.sv",
         shim_entries["prim_util_pkg.sv"]["sha256"], "shim:prim_util_pkg"),
        ("external/opentitan/sources.json",
         sha256_file(repo / "external/opentitan/sources.json"), "pin:base_manifest"),
        ("external/opentitan/sources-prim-fifo-secure.json",
         sha256_file(repo / "external/opentitan/sources-prim-fifo-secure.json"), "pin:secure_manifest"),
        ("research/explorations/shim-equivalence/harness/miter_plain.sv",
         None, "harness:miter_plain"),
        ("research/explorations/shim-equivalence/harness/miter_dbg.sv",
         None, "harness:miter_dbg"),
    ]
    inputs = []
    for rp, expected_sha, role in expected_inputs:
        p = repo / rp
        if not p.is_file():
            failures.append(f"missing_input:{rp}")
            inputs.append({"path": rp, "role": role, "exists": False,
                           "size": None, "sha256": None, "expected_sha256": expected_sha,
                           "match": False})
            continue
        actual = sha256_file(p)
        match = (expected_sha is None) or (actual == expected_sha)
        if not match:
            failures.append(f"input_pin_mismatch:{rp}")
        inputs.append({
            "path": rp, "role": role, "exists": True,
            "size": p.stat().st_size, "sha256": actual,
            "expected_sha256": expected_sha, "match": match,
        })
    controls["pinned_inputs_match"] = {
        "pass": all(e["match"] for e in inputs),
        "inputs_count": len(inputs),
        "missing": [e["path"] for e in inputs if not e["exists"]],
        "mismatches": [e["path"] for e in inputs if e["exists"] and not e["match"]],
    }
    # Early snapshot consistency against promoted external/shim copies.
    snap_checks = []
    for name, probe_rel, ext_rel in [
        ("prim_count.sv", "research/tasks/prim-fifo-secure/probe/shim/prim_count.sv",
         "external/opentitan/shim/prim-fifo-secure/prim_count.sv"),
        ("prim_count_pkg.sv", "research/tasks/prim-fifo-secure/probe/shim/prim_count_pkg.sv",
         "external/opentitan/shim/prim-fifo-secure/prim_count_pkg.sv"),
        ("prim_flop.sv", "research/tasks/prim-fifo-secure/probe/shim/prim_flop.sv",
         "external/opentitan/shim/prim-fifo-secure/prim_flop.sv"),
        ("prim_util_pkg.sv", "research/tasks/prim-fifo-secure/probe/shim/prim_util_pkg.sv",
         "external/opentitan/shim/prim_util_pkg.sv"),
    ]:
        a = repo / probe_rel
        b = repo / ext_rel
        ok = a.is_file() and b.is_file() and sha256_file(a) == sha256_file(b)
        snap_checks.append({"file": name, "probe_path": probe_rel, "promoted_path": ext_rel,
                            "match": ok})
    controls["shim_snapshot_matches_promoted"] = {
        "pass": all(s["match"] for s in snap_checks),
        "detail": snap_checks,
    }
    if not controls["shim_snapshot_matches_promoted"]["pass"]:
        failures.append("control_failed:shim_snapshot_matches_promoted")

    upstream_count = (probe_up / "prim_count.sv").read_text()
    upstream_pkg = (probe_up / "prim_count_pkg.sv").read_text()
    upstream_generic_flop = (probe_up / "prim_generic_flop.sv").read_text()
    shim_count = (repo_shim / "prim_count.sv").read_text()
    shim_pkg = (repo_shim / "prim_count_pkg.sv").read_text()
    shim_flop = (repo_shim / "prim_flop.sv").read_text()

    # ---------------- representation-only transform checks ----------------
    def check_pkg(up_text: str, shim_text: str) -> tuple[bool, dict]:
        enum_vals = {m.group(1): int(m.group(2), 16) for m in re.finditer(
            r"(\w+)\s*=\s*4'h([0-9A-Fa-f])", up_text)}
        lp_vals = {m.group(1): int(m.group(2), 16) for m in re.finditer(
            r"localparam\s+logic\s*\[3:0\]\s+(\w+)\s*=\s*4'h([0-9A-Fa-f])",
            strip_comments(shim_text))}
        active = norm_ws(strip_comments(shim_text))
        tokens = {
            "same_constant_values": enum_vals == lp_vals and set(lp_vals) == {"Clr", "Set", "Incr", "Decr"},
            "action_mask_t_preserved": "typedef logic [3:0] action_mask_t;" in active,
            "enum_removed_from_shim": "enum" not in active and "action_e" not in active,
            "upstream_enum_present": "typedef enum action_mask_t" in norm_ws(strip_comments(up_text)),
            "localparam_width_4bit": True if lp_vals else False,
        }
        return all(tokens.values()), {"tokens": tokens, "values": lp_vals,
                                      "upstream_values": enum_vals}

    def check_flop(up_text: str, shim_text: str) -> tuple[bool, dict]:
        rebuilt = shim_text.replace("module prim_flop #", "module prim_generic_flop #")
        active = norm_ws(strip_comments(shim_text))
        tokens = {
            "rename_only_reconstructs_upstream": rebuilt == up_text,
            "active_body_unchanged": (
                "always_ff @(posedge clk_i or negedge rst_ni)" in active
                and "q_o <= ResetValue;" in active and "q_o <= d_i;" in active),
        }
        return all(tokens.values()), {"tokens": tokens}

    def check_count(up_text: str, shim_text: str) -> tuple[bool, dict]:
        up_norm = norm_ws(strip_comments(up_text))
        sh_norm = norm_ws(strip_comments(shim_text))
        tokens = {
            "upstream_import_present": "import prim_count_pkg::*;" in up_norm,
            "shim_import_removed": "import prim_count_pkg" not in sh_norm,
            "parameter_type_default_4bit_allones": bool(re.search(
                r"parameter\s+logic\s*\[3:0\]\s+PossibleActions\s*=\s*4'hF", sh_norm)),
            "upstream_action_mask_param_present": bool(re.search(
                r"parameter\s+action_mask_t\s+PossibleActions", up_norm)),
            "upstream_uses_2d_arrays": "logic [NumCnt-1:0][Width-1:0] cnt_d, cnt_d_committed, cnt_q;" in up_norm,
            "shim_uses_flat_indexed_part_select": (
                "logic [NumCnt*Width-1:0] cnt_d, cnt_d_committed, cnt_q;" in sh_norm
                and "cnt_q[k*Width +: Width]" in sh_norm and "cnt_q[k]" not in sh_norm),
            "active_logic_tokens_preserved": all(tok in sh_norm for tok in [
                "assign ext_cnt = (decr_en) ? {1'b0, cnt_q[k*Width +: Width]} - {1'b0, step_i} : (incr_en) ? {1'b0, cnt_q[k*Width +: Width]} + {1'b0, step_i} : {1'b0, cnt_q[k*Width +: Width]};",
                "assign cnt_sat = (uflow) ? '0 : (oflow) ? {Width{1'b1}} : ext_cnt[Width-1:0];",
                "assign cnt_en = (incr_en ^ decr_en) && ((incr_en && !(&cnt_q[k*Width +: Width])) || (decr_en && !(cnt_q[k*Width +: Width] == '0)));",
                "assign err_d = (sum != {1'b0, {Width{1'b1}}});",
            ]),
        }
        return all(tokens.values()), {"tokens": tokens}

    pkg_ok, pkg_detail = check_pkg(upstream_pkg, shim_pkg)
    pkg_sab_ok, _ = check_pkg(upstream_pkg, shim_pkg.replace("Clr  = 4'h1", "Clr  = 4'h9"))
    flop_ok, flop_detail = check_flop(upstream_generic_flop, shim_flop)
    flop_sab_ok, _ = check_flop(upstream_generic_flop,
                                shim_flop.replace("q_o <= d_i;", "q_o <= ~d_i;"))
    count_ok, count_detail = check_count(upstream_count, shim_count)
    count_sab_text = shim_count.replace(
        "assign cnt_sat = (uflow) ? '0            :\n                     (oflow) ? {Width{1'b1}} : ext_cnt[Width-1:0];",
        "assign cnt_sat = (uflow) ? '0 : ext_cnt[Width-1:0];")
    count_sab_ok = (count_sab_text != shim_count and not check_count(upstream_count, count_sab_text)[0])
    transform_checks = {
        "prim_count_pkg": {"pass": pkg_ok, "detail": pkg_detail,
                           "sabotage_constant_change_detected": not pkg_sab_ok},
        "prim_flop_rename": {"pass": flop_ok, "detail": flop_detail,
                             "sabotage_body_change_detected": not flop_sab_ok},
        "prim_count_representation": {
            "pass": count_ok, "detail": count_detail,
            "sabotage_saturation_change_detected": bool(count_sab_ok)},
    }
    for name in ("prim_count_pkg", "prim_flop_rename", "prim_count_representation"):
        ok = transform_checks[name]["pass"]
        controls[f"transform_{name}"] = {"pass": bool(ok)}
        if not ok:
            failures.append(f"control_failed:transform_{name}")
    sab_transform_ok = (
        transform_checks["prim_count_pkg"]["sabotage_constant_change_detected"]
        and transform_checks["prim_flop_rename"]["sabotage_body_change_detected"]
        and transform_checks["prim_count_representation"]["sabotage_saturation_change_detected"])
    controls["transform_sabotage_checks_detected"] = {"pass": bool(sab_transform_ok)}
    if not sab_transform_ok:
        failures.append("control_failed:transform_sabotage_checks_detected")

    # ---------------- work-copy generation helpers ----------------
    inc_files = [
        "prim_assert.sv", "prim_assert_dummy_macros.svh",
        "prim_assert_standard_macros.svh", "prim_assert_yosys_macros.svh",
        "prim_assert_sec_cm.svh", "prim_flop_macros.sv",
    ]

    def make_gold(up_text: str, dbg: bool) -> str:
        s = up_text.replace(
            "module prim_count\n  import prim_count_pkg::*;",
            "module prim_count_gold\n  import prim_count_pkg::*;")
        s = s.replace("prim_flop #(", "prim_flop_gold #(")
        assert "module prim_count_gold" in s and "prim_flop_gold #(" in s
        if dbg:
            old = "  output logic err_o\n);"
            new = "  output logic err_o,\n  output logic [2*Width:0] dbg_state_o\n);"
            assert old in s
            s = s.replace(old, new)
            marker = "  // Output count values\n"
            assert marker in s
            s = s.replace(marker, "  assign dbg_state_o = {err_q, cnt_q};\n\n" + marker)
        return s

    def make_gate(sh_text: str, dbg: bool) -> str:
        s = sh_text.replace("module prim_count\n#(", "module prim_count_gate\n#(")
        s = s.replace("prim_flop #(", "prim_flop_gate #(")
        assert "module prim_count_gate" in s and "prim_flop_gate #(" in s
        if dbg:
            old = "  output logic err_o\n);"
            new = "  output logic err_o,\n  output logic [2*Width:0] dbg_state_o\n);"
            assert old in s
            s = s.replace(old, new)
            marker = "  // Output count values\n"
            assert marker in s
            s = s.replace(marker, "  assign dbg_state_o = {err_q, cnt_q};\n\n" + marker)
        return s

    gold_flop = upstream_generic_flop.replace(
        "module prim_generic_flop #(", "module prim_flop_gold #(")
    gate_flop = shim_flop.replace("module prim_flop #(", "module prim_flop_gate #(")

    parameter_configs = [dict(c) for c in CONFIGS]
    depth_bmc = 12
    depth_prove = 12
    eqy_depth = 10

    read_slang_commands = []
    equivalence = []
    sabotage_results = []
    diagnostics = {}

    def setup_files(base: Path):
        up = base / "upstream"
        up.mkdir(parents=True, exist_ok=True)
        for name in inc_files:
            shutil.copyfile(probe_up / name, up / name)
        shutil.copyfile(probe_up / "prim_count_pkg.sv", up / "prim_count_pkg.sv")
        return up

    def yosys_compile_json(work: Path, which: str, width: int, reset_value: int,
                           gold_text: str, gate_text: str, out_json: Path):
        cmd = [str(tool_dir / "yosys"), "-q", "-p"]
        if which == "gold":
            script = (
                f"read_slang --top prim_count_gold -G Width={width} -G ResetValue={reset_value} "
                "-I upstream work/gold/prim_count_pkg.sv work/gold/prim_flop_gold.sv work/gold/prim_count_gold.sv; "
                "hierarchy -check -top prim_count_gold; proc; opt; memory; opt; flatten; opt; "
                f"write_json {out_json.name}")
            files = [
                work / "work/gold/prim_count_pkg.sv",
                work / "work/gold/prim_flop_gold.sv",
                work / "work/gold/prim_count_gold.sv",
            ]
        else:
            script = (
                f"read_slang --top prim_count_gate -G Width={width} -G ResetValue={reset_value} "
                "-I upstream work/gate/prim_flop_gate.sv work/gate/prim_count_gate.sv; "
                "hierarchy -check -top prim_count_gate; proc; opt; memory; opt; flatten; opt; "
                f"write_json {out_json.name}")
            files = [
                work / "work/gate/prim_flop_gate.sv",
                work / "work/gate/prim_count_gate.sv",
            ]
        cmd.append(script)
        rc, out, err = run_cmd(cmd, work, env)
        return rc, out, err

    def run_yosys_equiv(work: Path, cfg: dict, gold_text: str, gate_text: str,
                        log_name: str, audit_dir: Path):
        gdir = work / "work/gold"
        kdir = work / "work/gate"
        gdir.mkdir(parents=True, exist_ok=True)
        kdir.mkdir(parents=True, exist_ok=True)
        (gdir / "prim_count_pkg.sv").write_text(upstream_pkg)
        (gdir / "prim_flop_gold.sv").write_text(gold_flop)
        (gdir / "prim_count_gold.sv").write_text(gold_text)
        (kdir / "prim_flop_gate.sv").write_text(gate_flop)
        (kdir / "prim_count_gate.sv").write_text(gate_text)
        gjson = work / "gold.json"
        kjson = work / "gate.json"
        rc1, out1, err1 = yosys_compile_json(work, "gold", cfg["width"],
                                             cfg["reset_value"], gold_text, gate_text, gjson)
        rc2, out2, err2 = yosys_compile_json(work, "gate", cfg["width"],
                                             cfg["reset_value"], gold_text, gate_text, kjson)
        log_lines = [f"[compile gold] rc={rc1}", out1, err1,
                     f"[compile gate] rc={rc2}", out2, err2]
        if rc1 != 0 or rc2 != 0:
            log = "\n".join(log_lines)
            (logs_dir / log_name).write_text(log)
            return {"status": "compile_error", "pass": False,
                    "proven_cells": None, "unproven_cells": None,
                    "log": f"logs/{log_name}"}
        script = (
            f"read_json gold.json; read_json gate.json; async2sync; "
            "equiv_make prim_count_gold prim_count_gate equiv; hierarchy -top equiv; "
            "equiv_simple -seq 5; equiv_induct; equiv_status -assert")
        rc, out, err = run_cmd([str(tool_dir / "yosys"), "-p", script], work, env)
        text = out + ("\n[stderr]\n" + err if err else "")
        (logs_dir / log_name).write_text(text)
        proven = parse_last_int(r"Of those cells (\d+) are proven", text)
        unproven = parse_last_int(r"and (\d+) are unproven", text)
        ok = (rc == 0 and "Equivalence successfully proven!" in text)
        if ok:
            st = "pass"
        elif unproven and unproven > 0:
            st = "unproven"
        else:
            st = "fail"
        return {"status": st, "pass": ok,
                "exit_code": rc, "proven_cells": proven,
                "unproven_cells": unproven, "log": f"logs/{log_name}"}

    def run_sby(work: Path, cfg: dict, mode: str, dbg: bool, log_name: str,
                sabotage_gate_text: str | None = None):
        job_name = f"sby_{mode}_{'dbg' if dbg else 'plain'}"
        job = work / job_name
        if job.exists():
            shutil.rmtree(job)
        job.mkdir(parents=True)
        up = setup_files(job)
        src = job / "src"
        src.mkdir()
        shutil.copyfile(probe_up / "prim_count_pkg.sv", src / "prim_count_pkg.sv")
        shutil.copyfile(probe_up / "prim_count.sv", src / "prim_count_original.sv")
        # write gold/gate/flop/miter files
        (src / "prim_flop_gold.sv").write_text(gold_flop)
        (src / "prim_flop_gate.sv").write_text(gate_flop)
        (src / "prim_count_gold.sv").write_text(make_gold(upstream_count, dbg))
        gate_text = (sabotage_gate_text if sabotage_gate_text is not None
                     else make_gate(shim_count, dbg))
        (src / "prim_count_gate.sv").write_text(gate_text)
        miter_src = (repo / "research/explorations/shim-equivalence/harness" /
                     ("miter_dbg.sv" if dbg else "miter_plain.sv"))
        shutil.copyfile(miter_src, src / "miter.sv")
        # copy include files into src for read_slang -I .
        for name in inc_files:
            shutil.copyfile(probe_up / name, src / name)
        files_list = [
            "prim_assert.sv", "prim_assert_dummy_macros.svh",
            "prim_assert_standard_macros.svh", "prim_assert_yosys_macros.svh",
            "prim_assert_sec_cm.svh", "prim_flop_macros.sv",
            "prim_count_pkg.sv", "prim_flop_gold.sv", "prim_flop_gate.sv",
            "prim_count_gold.sv", "prim_count_gate.sv", "miter.sv",
        ]
        # top-level files section is relative to job dir; SBY copies them
        # into its own workdir. We place them in job/src? SBY looks relative
        # to config file directory; simplify by copying to job root.
        for name in files_list:
            src_file = src / name
            if src_file.exists():
                shutil.copyfile(src_file, job / name)
        # For SBY [files], it copies from config dir; files can be in job root.
        sby_text = "\n".join([
            "[options]",
            f"mode {mode}",
            f"depth {depth_bmc if mode == 'bmc' else depth_prove}",
            "",
            "[engines]",
            "smtbmc bitwuzla",
            "",
            "[script]",
            ("read_slang -I . --top prim_count_miter "
             f"-G Width={cfg['width']} -G ResetValue={cfg['reset_value']} "
             "prim_count_pkg.sv prim_flop_gold.sv prim_flop_gate.sv "
             "prim_count_gold.sv prim_count_gate.sv miter.sv"),
            "prep -top prim_count_miter",
            "",
            "[files]",
        ] + files_list) + "\n"
        (job / "job.sby").write_text(sby_text)
        rc, out, err = run_cmd([str(tool_dir / "sby"), "-f", "job.sby"], job, env)
        text = out + ("\n[stderr]\n" + err if err else "")
        (logs_dir / log_name).write_text(text)
        done_pass = ("DONE (PASS" in text)
        done_fail = ("DONE (FAIL" in text)
        if rc == 0 and done_pass:
            status = "pass"
        elif done_fail:
            status = "cex"
        elif "DONE (UNKNOWN" in text or rc == 4:
            status = "inconclusive"
        elif "Assert failed" in text:
            status = "cex"
        elif "timeout" in text.lower():
            status = "timeout"
        else:
            status = "fail"
        cex = None
        m = re.search(r"failed assertion .*? step (\d+)", text)
        if m:
            cex = int(m.group(1))
        # Save a counterexample VCD if one was produced.
        cex_vcd = None
        if status == "cex":
            trace = job / "job" / "engine_0" / "trace.vcd"
            if trace.is_file():
                dest = logs_dir / (Path(log_name).stem + "_trace.vcd")
                shutil.copyfile(trace, dest)
                cex_vcd = f"logs/{dest.name}"
        return {
            "run": "sby", "mode": mode, "miter": "dbg" if dbg else "plain",
            "status": status, "pass": status == "pass",
            "exit_code": rc, "cex_step": cex, "cex_vcd": cex_vcd,
            "log": f"logs/{log_name}",
        }

    def run_eqy(work: Path, cfg: dict, log_name: str):
        edir = work / f"eqy_{cfg['name']}"
        if edir.exists():
            shutil.rmtree(edir)
        edir.mkdir(parents=True)
        # compile gold/gate JSON with original module name prim_count
        up = setup_files(edir)
        g_script = (
            f"read_slang --top prim_count -G Width={cfg['width']} -G ResetValue={cfg['reset_value']} "
            "-I upstream upstream/prim_count_pkg.sv upstream/prim_flop.sv upstream/prim_count_gold_json.sv; "
            "hierarchy -check -top prim_count; proc; opt; memory; opt; flatten; opt; write_json gold.json")
        # Use plain upstream prim_count + shim prim_flop (module name prim_flop)
        shim_flop_orig = shim_flop
        (edir / "upstream" / "prim_flop.sv").write_text(shim_flop_orig)
        (edir / "upstream" / "prim_count_gold_json.sv").write_text(upstream_count)
        # gate: shim prim_count + shim prim_flop
        k_script = (
            f"read_slang --top prim_count -G Width={cfg['width']} -G ResetValue={cfg['reset_value']} "
            "-I upstream upstream/prim_flop.sv upstream/prim_count_gate_json.sv; "
            "hierarchy -check -top prim_count; proc; opt; memory; opt; flatten; opt; write_json gate.json")
        (edir / "upstream" / "prim_count_gate_json.sv").write_text(shim_count)
        rc1, out1, err1 = run_cmd([str(tool_dir / "yosys"), "-q", "-p", g_script], edir, env)
        rc2, out2, err2 = run_cmd([str(tool_dir / "yosys"), "-q", "-p", k_script], edir, env)
        log_lines = [f"[eqy compile gold] rc={rc1}", out1, err1,
                     f"[eqy compile gate] rc={rc2}", out2, err2]
        if rc1 != 0 or rc2 != 0:
            log_lines.append("[eqy skipped: compile failure]")
            (logs_dir / log_name).write_text("\n".join(log_lines))
            return {"run": "eqy", "status": "compile_error", "pass": False,
                    "proved_partitions": 0, "log": f"logs/{log_name}"}
        eqy_cfg = "\n".join([
            "[options]",
            "",
            "[gold]",
            "read_json gold.json",
            "prep -top prim_count",
            "",
            "[gate]",
            "read_json gate.json",
            "prep -top prim_count",
            "",
            "[strategy simple]",
            "use sat",
            f"depth {eqy_depth}",
        ]) + "\n"
        (edir / "prim_count.eqy").write_text(eqy_cfg)
        rc, out, err = run_cmd([str(tool_dir / "eqy"), "-f", "prim_count.eqy", "-j", "1"],
                               edir, env)
        text = out + ("\n[stderr]\n" + err if err else "")
        # Prefix compile info into log
        full_log = "\n".join(log_lines + ["[eqy run]", text])
        (logs_dir / log_name).write_text(full_log)
        proved_parts = len(re.findall(
            r"Successfully proved equivalence of partition", text))
        ok = (rc == 0 and "Successfully proved designs equivalent" in text)
        return {"run": "eqy", "status": "pass" if ok else "fail",
                "pass": ok, "exit_code": rc,
                "proved_partitions": proved_parts,
                "log": f"logs/{log_name}"}

    # ---------------- main equivalence loop ----------------
    sabA_gate = make_gate(shim_count, False).replace(
        "assign cnt_sat = (uflow) ? '0            :\n                     (oflow) ? {Width{1'b1}} : ext_cnt[Width-1:0];",
        "assign cnt_sat = (uflow) ? '0 : ext_cnt[Width-1:0];")
    assert sabA_gate != make_gate(shim_count, False)
    sabB_gate = make_gate(shim_count, False).replace(
        "assign err_d = (sum != {1'b0, {Width{1'b1}}});",
        "assign err_d = (sum != {1'b0, {Width{1'b0}}});")
    assert sabB_gate != make_gate(shim_count, False)

    with tempfile.TemporaryDirectory(prefix="shim-eq-probe-") as td:
        work_root = Path(td)
        for cfg in parameter_configs:
            cfg_work = work_root / cfg["name"]
            cfg_work.mkdir(parents=True)
            setup_files(cfg_work)
            (cfg_work / "work/gold").mkdir(parents=True)
            (cfg_work / "work/gate").mkdir(parents=True)
            gold_plain = make_gold(upstream_count, False)
            gold_dbg = make_gold(upstream_count, True)
            gate_plain = make_gate(shim_count, False)
            gate_dbg = make_gate(shim_count, True)
            # hashes of generated harness copies (for provenance)
            gen_hashes = {
                "gold_plain_sha256": hashlib.sha256(gold_plain.encode()).hexdigest(),
                "gate_plain_sha256": hashlib.sha256(gate_plain.encode()).hexdigest(),
                "gold_dbg_sha256": hashlib.sha256(gold_dbg.encode()).hexdigest(),
                "gate_dbg_sha256": hashlib.sha256(gate_dbg.encode()).hexdigest(),
            }
            res_cfg = {
                "name": cfg["name"], "width": cfg["width"],
                "reset_value": cfg["reset_value"],
                "generated_harness_sha256": gen_hashes,
                "runs": {},
            }
            # Yosys equivalence (plain, no debug port)
            eq_work = cfg_work / "yosys_equiv"
            eq_work.mkdir()
            setup_files(eq_work)
            (eq_work / "work/gold").mkdir(parents=True)
            (eq_work / "work/gate").mkdir(parents=True)
            # need generated files in eq_work
            (eq_work / "work/gold/prim_count_pkg.sv").write_text(upstream_pkg)
            (eq_work / "work/gold/prim_flop_gold.sv").write_text(gold_flop)
            (eq_work / "work/gold/prim_count_gold.sv").write_text(gold_plain)
            (eq_work / "work/gate/prim_flop_gate.sv").write_text(gate_flop)
            (eq_work / "work/gate/prim_count_gate.sv").write_text(gate_plain)
            # run_yosys_equiv expects a work dir with work/gold etc; give eq_work
            res_cfg["runs"]["yosys_equiv"] = run_yosys_equiv(
                eq_work, cfg, gold_plain, gate_plain,
                f"{cfg['name']}_yosys_equiv.log", logs_dir)
            # SBY BMC plain
            res_cfg["runs"]["sby_bmc_plain"] = run_sby(
                cfg_work, cfg, "bmc", False,
                f"{cfg['name']}_sby_bmc_plain.log")
            # SBY prove with internal-state observation ports
            res_cfg["runs"]["sby_prove_dbg"] = run_sby(
                cfg_work, cfg, "prove", True,
                f"{cfg['name']}_sby_prove_dbg.log")
            # EQY
            res_cfg["runs"]["eqy_simple"] = run_eqy(
                cfg_work, cfg, f"{cfg['name']}_eqy_simple.log")
            equivalence.append(res_cfg)

        # ---------------- sabotage controls (main config w2_r0) ----------------
        cfg0 = parameter_configs[0]
        for sab_name, sab_text, desc in [
            ("sabotage_saturation_removed", sabA_gate,
             "overflow saturation removed from gate prim_count copy"),
            ("sabotage_error_compare_changed", sabB_gate,
             "err_d sum comparison changed from all-ones to all-zeros"),
        ]:
            sw = work_root / sab_name
            sw.mkdir()
            setup_files(sw)
            ew = sw / "ew"
            ew.mkdir()
            setup_files(ew)
            (ew / "work/gold").mkdir(parents=True)
            (ew / "work/gate").mkdir(parents=True)
            (ew / "work/gold/prim_count_pkg.sv").write_text(upstream_pkg)
            (ew / "work/gold/prim_flop_gold.sv").write_text(gold_flop)
            (ew / "work/gold/prim_count_gold.sv").write_text(make_gold(upstream_count, False))
            (ew / "work/gate/prim_flop_gate.sv").write_text(gate_flop)
            (ew / "work/gate/prim_count_gate.sv").write_text(sab_text)
            yres = run_yosys_equiv(ew, cfg0, make_gold(upstream_count, False),
                                   sab_text, f"{sab_name}_yosys_equiv.log", logs_dir)
            sres = run_sby(sw, cfg0, "bmc", False,
                           f"{sab_name}_sby_bmc.log", sabotage_gate_text=sab_text)
            detected = (not yres["pass"]) and (not sres["pass"])
            sab_entry = {
                "name": sab_name, "description": desc,
                "expected": "not_equivalent / counterexample",
                "yosys_equiv": yres, "sby_bmc": sres,
                "detected": detected,
            }
            sabotage_results.append(sab_entry)

        # ---------------- diagnostics / negative tool results ----------------
        diag_work = work_root / "diagnostics"
        diag_work.mkdir()
        up = setup_files(diag_work)
        # 1) built-in read_verilog rejects upstream pkg and module-header import
        (diag_work / "shim").mkdir(parents=True, exist_ok=True)
        shutil.copyfile(probe_up / "prim_count.sv", diag_work / "upstream/prim_count.sv")
        shutil.copyfile(repo_shim / "prim_count_pkg.sv",
                        diag_work / "shim/prim_count_pkg.sv")
        rc_a, out_a, err_a = run_cmd(
            [str(tool_dir / "yosys"), "-q", "-p",
             "read_verilog -sv -I upstream upstream/prim_count_pkg.sv upstream/prim_count.sv; hierarchy -top prim_count"],
            diag_work, env)
        rc_b, out_b, err_b = run_cmd(
            [str(tool_dir / "yosys"), "-q", "-p",
             "read_verilog -sv -I upstream shim/prim_count_pkg.sv upstream/prim_count.sv"],
            diag_work, env)
        diag_text = (out_a + err_a + out_b + err_b)
        (logs_dir / "diag_builtin_read_verilog.log").write_text(diag_text)
        err_lines = [re.sub(r"^.*?ERROR:", "ERROR:", l.strip())
                     for l in diag_text.splitlines() if "ERROR:" in l]
        diagnostics["builtin_read_verilog_limitation"] = {
            "status": "unsupported_by_builtin_frontend",
            "exit_codes": [rc_a, rc_b],
            "errors": err_lines[:4],
            "log": "logs/diag_builtin_read_verilog.log",
            "resolution": "Yosys 0.71 built-in -sv frontend rejected upstream enum typedef / module import; used yosys-slang read_slang plugin (slang 12.1.0+42710c788) instead.",
        }
        # 2) equiv flow without async2sync fails on async FF cells
        # compile gold/gate once in diag work for w2_r0
        (diag_work / "work/gold").mkdir(parents=True)
        (diag_work / "work/gate").mkdir(parents=True)
        (diag_work / "work/gold/prim_count_pkg.sv").write_text(upstream_pkg)
        (diag_work / "work/gold/prim_flop_gold.sv").write_text(gold_flop)
        (diag_work / "work/gold/prim_count_gold.sv").write_text(make_gold(upstream_count, False))
        (diag_work / "work/gate/prim_flop_gate.sv").write_text(gate_flop)
        (diag_work / "work/gate/prim_count_gate.sv").write_text(make_gate(shim_count, False))
        yosys_compile_json(diag_work, "gold", cfg0["width"], cfg0["reset_value"],
                           make_gold(upstream_count, False), make_gate(shim_count, False),
                           diag_work / "gold.json")
        yosys_compile_json(diag_work, "gate", cfg0["width"], cfg0["reset_value"],
                           make_gold(upstream_count, False), make_gate(shim_count, False),
                           diag_work / "gate.json")
        rc_no, out_no, err_no = run_cmd(
            [str(tool_dir / "yosys"), "-p",
             "read_json gold.json; read_json gate.json; "
             "equiv_make prim_count_gold prim_count_gate equiv; hierarchy -top equiv; "
             "equiv_simple -seq 5; equiv_status -assert"], diag_work, env)
        no_text = out_no + ("\n" + err_no if err_no else "")
        (logs_dir / "diag_equiv_without_async2sync.log").write_text(no_text)
        no_err = [re.sub(r"^.*?ERROR:", "ERROR:", l.strip())
                  for l in no_text.splitlines() if "ERROR:" in l]
        diagnostics["equiv_requires_async2sync"] = {
            "status": "unsupported_without_normalization",
            "exit_code": rc_no,
            "errors": no_err[:4],
            "log": "logs/diag_equiv_without_async2sync.log",
            "resolution": "Yosys SAT/equiv flow rejected async FF cells ($adff/$adffe); applied async2sync before equiv_make (SBY prep also applies async2sync).",
        }
        # 3) SBY prove without internal-state observation fails induction
        dpw = work_root / "diag_sby_plain"
        dpw.mkdir()
        setup_files(dpw)
        diag_plain = run_sby(dpw, cfg0, "prove", False,
                             "diag_sby_prove_plain_without_dbg.log")
        diagnostics["sby_prove_without_state_observation"] = {
            "status": diag_plain["status"],
            "expected": "not_pass (basecase bounded pass, induction fails on unreachable mismatched states)",
            "exit_code": diag_plain["exit_code"],
            "log": diag_plain["log"],
            "note": "Adding identical dbg_state_o observation ports to both verification copies makes the property inductive; see sby_prove_dbg runs.",
        }

    # ---------------- aggregate controls ----------------
    eq_all_pass = all(
        all(run["pass"] for run in cfg["runs"].values())
        for cfg in equivalence)
    controls["all_equivalence_runs_pass"] = {
        "pass": bool(eq_all_pass),
        "configs": len(equivalence),
        "runs_per_config": sorted(equivalence[0]["runs"].keys()) if equivalence else [],
        "failed": [
            {"config": c["name"], "run": k}
            for c in equivalence for k, r in c["runs"].items() if not r["pass"]
        ],
    }
    if not eq_all_pass:
        failures.append("control_failed:all_equivalence_runs_pass")
    sab_all_detected = all(s["detected"] for s in sabotage_results) and bool(sabotage_results)
    controls["sabotage_controls_detected"] = {
        "pass": bool(sab_all_detected),
        "cases": [{"name": s["name"], "detected": s["detected"]} for s in sabotage_results],
    }
    if not sab_all_detected:
        failures.append("control_failed:sabotage_controls_detected")
    diag_ok = (
        diagnostics["builtin_read_verilog_limitation"]["exit_codes"][0] != 0
        and any("TOK_USER_TYPE" in e for e in diagnostics["builtin_read_verilog_limitation"]["errors"])
        and diagnostics["equiv_requires_async2sync"]["exit_code"] != 0
        and any("No SAT model available for async FF cell" in e
                for e in diagnostics["equiv_requires_async2sync"]["errors"])
        and diagnostics["sby_prove_without_state_observation"]["status"] != "pass"
    )
    controls["negative_diagnostics_recorded"] = {
        "pass": bool(diag_ok),
    }
    if not diag_ok:
        failures.append("control_failed:negative_diagnostics_recorded")

    # existing crosscheck regression (read-only)
    cc_rc, cc_out, cc_err = run_cmd(
        [sys.executable, str(repo / "scripts/crosscheck/prim-fifo-secure.py")],
        repo, env)
    (logs_dir / "crosscheck_regression.log").write_text(
        cc_out + ("\n[stderr]\n" + cc_err if cc_err else ""))
    cc_checks = parse_last_int(r'"checks": (\d+)', cc_out)
    cc_pass = (cc_rc == 0 and '"pass": true' in cc_out)
    controls["existing_crosscheck_regression"] = {
        "pass": bool(cc_pass),
        "command": "python3 scripts/crosscheck/prim-fifo-secure.py",
        "exit_code": cc_rc,
        "checks": cc_checks,
    }
    if not cc_pass:
        failures.append("control_failed:existing_crosscheck_regression")

    as_rc, as_out, as_err = run_cmd(
        [sys.executable, str(repo / "scripts/audit_stats.py"), "--check"],
        repo, env)
    (logs_dir / "audit_stats_check.log").write_text(
        as_out + ("\n[stderr]\n" + as_err if as_err else ""))
    controls["existing_audit_stats_check"] = {
        "pass": as_rc == 0,
        "command": "python3 scripts/audit_stats.py --check",
        "exit_code": as_rc,
    }
    if as_rc != 0:
        failures.append("control_failed:existing_audit_stats_check")

    cl_rc, cl_out, cl_err = run_cmd(
        [sys.executable, str(repo / "scripts/claims.py"), "check"],
        repo, env)
    (logs_dir / "claims_check.log").write_text(
        cl_out + ("\n[stderr]\n" + cl_err if cl_err else ""))
    controls["existing_claims_check"] = {
        "pass": cl_rc == 0,
        "command": "python3 scripts/claims.py check",
        "exit_code": cl_rc,
    }
    if cl_rc != 0:
        failures.append("control_failed:existing_claims_check")

    for name, c in controls.items():
        if not c["pass"] and f"control_failed:{name}" not in failures:
            failures.append(f"control_failed:{name}")
    failures = list(dict.fromkeys(failures))

    # Outcome classification (pass / cex / inconclusive / unsupported / timeout).
    status_counts = Counter()
    for cfg_item in equivalence:
        for run in cfg_item["runs"].values():
            status_counts[run["status"]] += 1
    for sab in sabotage_results:
        status_counts[sab["yosys_equiv"]["status"]] += 1
        status_counts[sab["sby_bmc"]["status"]] += 1
    for _dk, dv in diagnostics.items():
        st = dv.get("status", "unknown")
        if "unsupported" in st:
            status_counts["unsupported"] += 1
        elif st == "inconclusive":
            status_counts["inconclusive"] += 1
        elif st == "fail":
            status_counts["inconclusive"] += 1
    outcome_summary = {
        "pass_rule": "only explicit status == pass is counted as equivalence pass; cex, unproven, inconclusive, unsupported, compile_error, and timeout are never counted as pass",
        "positive_equivalence_runs": sum(len(c["runs"]) for c in equivalence),
        "positive_equivalence_pass": sum(
            1 for c in equivalence for r in c["runs"].values() if r["pass"]),
        "sabotage_controls": len(sabotage_results),
        "sabotage_controls_detected": sum(1 for s in sabotage_results if s["detected"]),
        "status_counts": {k: status_counts.get(k, 0)
                          for k in ("pass", "cex", "unproven", "inconclusive",
                                    "unsupported", "fail", "compile_error", "timeout")},
        "timeout_count": status_counts.get("timeout", 0),
        "inconclusive_count": status_counts.get("inconclusive", 0),
        "unsupported_count": status_counts.get("unsupported", 0),
        "diagnostic_statuses": {k: v.get("status", "unknown")
                                for k, v in diagnostics.items()},
    }
    commands = {
        "yosys_equiv": (
            "yosys -q -p 'read_slang --top <gold|gate> -G Width=<W> -G ResetValue=<R> -I upstream <files>; "
            "hierarchy -check -top <gold|gate>; proc; opt; memory; opt; flatten; opt; write_json <gold|gate>.json'; "
            "yosys -p 'read_json gold.json; read_json gate.json; async2sync; "
            "equiv_make prim_count_gold prim_count_gate equiv; hierarchy -top equiv; "
            "equiv_simple -seq 5; equiv_induct; equiv_status -assert'"),
        "sby_bmc_plain": (
            "sby -f job.sby  # [options] mode bmc, depth 12; [engines] smtbmc bitwuzla; "
            "[script] read_slang -I . --top prim_count_miter -G Width=<W> -G ResetValue=<R> "
            "prim_count_pkg.sv prim_flop_gold.sv prim_flop_gate.sv prim_count_gold.sv "
            "prim_count_gate.sv miter.sv; prep -top prim_count_miter"),
        "sby_prove_dbg": (
            "same as sby_bmc_plain but [options] mode prove, depth 12 and harness miter_dbg.sv "
            "(identical dbg_state_o={err_q,cnt_q} observation port added to gold/gate verification copies)"),
        "eqy_simple": (
            "eqy -f prim_count.eqy -j 1  # [gold] read_json gold.json; prep -top prim_count; "
            "[gate] read_json gate.json; prep -top prim_count; "
            "[strategy simple] use sat; depth 10"),
        "supporting_commands": {
            "compile_gold_eqy": "yosys -q -p 'read_slang --top prim_count -G Width=<W> -G ResetValue=<R> -I upstream upstream/prim_count_pkg.sv upstream/prim_flop.sv upstream/prim_count_gold_json.sv; hierarchy -check -top prim_count; proc; opt; memory; opt; flatten; opt; write_json gold.json'",
            "compile_gate_eqy": "yosys -q -p 'read_slang --top prim_count -G Width=<W> -G ResetValue=<R> -I upstream upstream/prim_flop.sv upstream/prim_count_gate_json.sv; hierarchy -check -top prim_count; proc; opt; memory; opt; flatten; opt; write_json gate.json'",
        },
    }
    script_path = Path(__file__).resolve()
    results = {
        "meta": {
            "probe_id": "shim-equivalence",
            "subject": "prim_count representation-only shim vs pinned upstream prim_count",
            "upstream": "lowRISC/opentitan",
            "upstream_commit": src_secure.get("commit"),
            "seed": 0,
            "seed_hex": "0x0",
            "seed_usage": "none; deterministic formal runs, seed is a fixed placeholder",
            "script_path": script_path.name,
            "script_sha256": sha256_file(script_path),
            "tool_versions": tool_versions,
            "tool_provenance": {
                "resolution_source": tool_source,
                "acquisition": (
                    "Preinstalled YosysHQ oss-cad-suite unpacked at volatile "
                    "/tmp/opencode/ocs-second/oss-cad-suite (not committed). "
                    "run.py locates yosys/sby/eqy from --tools-bin, OSS_CAD_SUITE_BIN, "
                    "PATH, or the documented local fallback, and verifies exact versions: "
                    "Yosys 0.71+164 (git sha1 9e75a4385), SBY v0.71-7-gb21f778, "
                    "EQY v0.71-3-gd35005d, yosys-slang plugin with slang 12.1.0+42710c788, "
                    "bitwuzla 0.9.1, z3 4.15.5, yosys-abc (= UC Berkeley ABC 1.01; "
                    "present but not directly invoked by these flows). "
                    "To re-provision: obtain a YosysHQ oss-cad-suite build containing those "
                    "tool versions and the yosys-slang plugin (or point --tools-bin at one)."),
            },
            "tool_versions_expected": TOOL_EXPECT,
            "platform": platform.platform(),
            "python": platform.python_version(),
        },
        "config": {
            "parameter_configs": parameter_configs,
            "sby_bmc_depth": depth_bmc,
            "sby_prove_depth": depth_prove,
            "eqy_strategy": {"name": "simple", "engine": "sat", "depth": eqy_depth},
            "semantics": {
                "state_model": "2-state bitvector formal (no X/4-state abstraction)",
                "reset_assumption": "SBY miter wrapper assumes rst_ni=0 at cycle 0 (f_past_valid initial 0); thereafter rst_ni and all inputs are unconstrained",
                "clr_i": "unconstrained (both 0 and 1 covered by formal runs)",
                "async_reset_normalization": "Yosys equiv and SBY prep apply async2sync to $adff/$adffe cells; EQY also proved without explicit async2sync in this environment",
                "observability_transform": "sby_prove_dbg verification copies add output dbg_state_o = {err_q, cnt_q} identically to gold and gate (no logic change) so state equality is inductive",
                "gold_package": "upstream prim_count_pkg.sv is read unmodified via yosys-slang read_slang; gate prim_count does not import prim_count_pkg",
            },
            "transforms_claimed": [
                "prim_count_pkg: enum typedef action_e -> 4-bit localparam values Clr=1, Set=2, Incr=4, Decr=8; action_mask_t preserved",
                "prim_flop: module rename-only from upstream prim_generic_flop",
                "prim_count: header import removal; PossibleActions parameter type logic[3:0]=4'hF; flattened arrays with indexed part-selects; assertions excluded (INC_ASSERT undefined)",
                "prim_util_pkg: reused #46 vbits shim, not exercised by the prim_count equivalence runs",
            ],
            "claim_limits": {
                "parameter_range": "only Width=2/ResetValue=0, Width=2/ResetValue=1, Width=3/ResetValue=2 with PossibleActions=4'hF; no all-parameter or other module claim",
                "input_range": "after cycle-0 reset assumption in SBY, all module inputs are unconstrained: clr_i, set_i, set_cnt_i, incr_en_i, decr_en_i, step_i, commit_i, and rst_ni (including later reset assertions). Yosys equiv/EQY have no initial-reset assumption and prove after async2sync / partition matching.",
                "bounded_scope": "SBY BMC and EQY sat proofs are bounded at depth 12 and 10 respectively; no claim beyond those depths. SBY prove is k-induction (unbounded under its assumptions); Yosys equiv is unbounded after async2sync for the listed configs.",
                "transform_check_limits": "text/local transform checks provide necessary representation-only evidence and sabotage-checked token preservation; they alone do not prove all active logic unchanged. The formal equivalence runs support only the listed parameter configs, not a parameter-wide proof.",
            },
            "commands": commands,
        },
        "inputs": inputs,
        "transform_checks": transform_checks,
        "equivalence": equivalence,
        "sabotage_controls": sabotage_results,
        "diagnostics": diagnostics,
        "regression_checks": {
            "existing_crosscheck": {
                "command": "python3 scripts/crosscheck/prim-fifo-secure.py",
                "exit_code": cc_rc, "checks": cc_checks, "pass": bool(cc_pass),
                "log": "logs/crosscheck_regression.log",
            },
            "existing_audit_stats_check": {
                "command": "python3 scripts/audit_stats.py --check",
                "exit_code": as_rc, "pass": as_rc == 0,
                "log": "logs/audit_stats_check.log",
            },
            "existing_claims_check": {
                "command": "python3 scripts/claims.py check",
                "exit_code": cl_rc, "pass": cl_rc == 0,
                "log": "logs/claims_check.log",
            },
        },
        "outcome_summary": outcome_summary,
        "controls": controls,
        "failures": failures,
    }
    (out_dir / "results.json").write_text(
        json.dumps(results, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "out_dir": str(out_dir),
        "configs": len(equivalence),
        "equivalence_runs": sum(len(c["runs"]) for c in equivalence),
        "all_equivalence_runs_pass": eq_all_pass,
        "sabotage_detected": sab_all_detected,
        "controls": {k: v["pass"] for k, v in controls.items()},
        "failures": failures,
    }, indent=2))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())

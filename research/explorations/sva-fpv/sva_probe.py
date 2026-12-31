#!/usr/bin/env python3
"""SVA/FPV generation evaluation probe (T-013 probe5).

Two-stage setup: Verilator lint accepts concurrent SVA syntax, while Yosys 0.71
FPV uses immediate-assertion wrappers checked with SBY BMC/cover/induction.
Also measures simple RTL mutant kill rates for baseline vs generated property
sets on rr_arbiter (N_REQ=4) and sync_fifo (DEPTH=4, DATA_W=8).
"""
from __future__ import annotations

import argparse
import difflib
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

SEED = 0
BMC_DEPTH = 8
PROVE_DEPTH = 8
COVER_DEPTH = 8
SBY_TIMEOUT_S = 60
EXPECTED_TOOLS = {
    "yosys": ["Yosys 0.71+164", "git sha1 9e75a4385"],
    "sby": ["SBY v0.71-7-gb21f778"],
    "verilator": ["Verilator 5.055"],
    "bitwuzla": ["0.9.1"],
}
TOOL_ARGS = {
    "yosys": ["--version"], "sby": ["--version"],
    "verilator": ["--version"], "bitwuzla": ["--version"],
}
PINNED = {
    "rtl/rr_arbiter.sv": "1e9d7585e296950b1c0d87726a08a059e808b9bbf1152a76d5c2164ffc50060f",
    "rtl/tb/tb_rr_arbiter.sv": "e4003d7a5a4bb75c41c5fbfcee6bff5b7a22515f1a8a6077059fc9fb9d9b3b2a",
    "rtl/sync_fifo.sv": "74e86b9d4c0862d2b95e37dce98c9bea66f21181b4f951e740b728a89822f385",
    "rtl/axi4_lite_slave.sv": "8b0f4b7d4c9b2ed5929bd3d0daa45f928ac7664ed2edda365b3d1e5a373e2c58",
    "rtl/tb/tb_axi4_lite_slave.sv": "78e3983dd7c94a44be5e7073f39f4dad0599301a5eccd3dd030931896500ac02",
    "scripts/rtl_cosim.py": "4031b3452e8486fb95a26805a00c896d23f7e3e4ba421242964a95eef0804b10",
    "scripts/crosscheck/xbar-liveness.py": "20b22702d24069cbecb20c853737892352378862d69e3a5401ac2c37003878cd",
    "SilicaMine/Protocol/Axi4LiteCrossbarLiveness.lean": "cfd26eb12b97a3b98fb0dc8aedcd1818ce8f5905eb4b8697e5f16bc128affa2d",
    "research/tasks/xbar-liveness/contract.json": "27ad4e7e53f34cd8d3b3d732418b3b108e8c6eb71b45926bdf57275ac5ed71c6",
}

PROPERTY_DESCRIPTIONS = {
    "rr_baseline_top": [
        "B1 one-hot-or-zero: (grant & (grant-1)) == 0",
        "B2 grant subset of previous request: (grant & ~prev_req) == 0",
        "B3 no spurious grant: prev_req == 0 -> grant == 0",
        "B4 work conservation: prev_req != 0 -> grant != 0",
    ],
    "rr_generated_top": [
        "G1 exact cyclic priority: grant == scan(mon_ptr, prev_req) via tracked pointer monitor",
        "G2 bounded fairness: per-request wait counter <= 6",
        "G3 reset clears grant on first cycle after reset release",
    ],
    "fifo_baseline_top": [
        "F1 backpressure stability of out_valid",
        "F2 backpressure stability of out_data",
        "F3 reset empties FIFO and keeps in_ready",
        "F4 accepted push implies out_valid next cycle",
        "F5 empty FIFO implies in_ready",
    ],
    "fifo_generated_top": [
        "G1 write-then-read from empty: valid + data preserved",
        "G2 in_ready matches monitored occupancy < DEPTH",
        "G3 out_valid matches monitored occupancy != 0",
        "G4 out_data matches monitored queue head when valid",
    ],
}
ASSERTION_META = {
    "RR_B1": ("one-hot-or-zero grant", "assert property (@(posedge clk) disable iff (!rst_n) (grant & (grant - 1)) == 0);"),
    "RR_B2": ("grant subset of previous request", "assert property (@(posedge clk) disable iff (!rst_n) (grant & ~$past(req)) == 0);"),
    "RR_B3": ("previous request zero implies grant zero", "assert property (@(posedge clk) disable iff (!rst_n) ($past(req) == 0 |-> grant == 0));"),
    "RR_B4": ("work conservation: nonzero previous request implies grant", "assert property (@(posedge clk) disable iff (!rst_n) ($past(req) != 0 |-> grant != 0));"),
    "RR_G1": ("exact cyclic-priority grant from tracked pointer monitor", "assert property (@(posedge clk) disable iff (!rst_n) (grant == scan_grant(mon_ptr, $past(req))));"),
    "RR_G2_w0": ("bounded fairness wait for request 0 <= 6", "assert property (@(posedge clk) disable iff (!rst_n) (wait0 <= 6));"),
    "RR_G2_w1": ("bounded fairness wait for request 1 <= 6", "assert property (@(posedge clk) disable iff (!rst_n) (wait1 <= 6));"),
    "RR_G2_w2": ("bounded fairness wait for request 2 <= 6", "assert property (@(posedge clk) disable iff (!rst_n) (wait2 <= 6));"),
    "RR_G2_w3": ("bounded fairness wait for request 3 <= 6", "assert property (@(posedge clk) disable iff (!rst_n) (wait3 <= 6));"),
    "RR_G3": ("reset clears registered grant on first post-reset cycle", "assert property (@(posedge clk) disable iff (!rst_n) ($past(!rst_n) |-> grant == 0));"),
    "FIFO_B1": ("backpressure keeps out_valid asserted", "assert property (@(posedge clk) disable iff (!rst_n) ($past(out_valid) && !$past(out_ready) |-> out_valid));"),
    "FIFO_B2": ("backpressure keeps out_data stable", "assert property (@(posedge clk) disable iff (!rst_n) ($past(out_valid) && !$past(out_ready) |-> $stable(out_data)));"),
    "FIFO_B3": ("reset empties FIFO and keeps in_ready", "assert property (@(posedge clk) disable iff (!rst_n) ($past(!rst_n) |-> !out_valid && in_ready));"),
    "FIFO_B4": ("accepted push implies out_valid next cycle", "assert property (@(posedge clk) disable iff (!rst_n) ($past(in_valid) && $past(in_ready) |-> out_valid));"),
    "FIFO_B5": ("empty FIFO implies in_ready", "assert property (@(posedge clk) disable iff (!rst_n) (!out_valid |-> in_ready));"),
    "FIFO_G1": ("write-then-read from empty preserves data and valid", "assert property (@(posedge clk) disable iff (!rst_n) (!$past(out_valid) && $past(in_valid) && $past(in_ready) |-> out_valid && out_data == $past(in_data)));"),
    "FIFO_G2": ("in_ready matches monitored occupancy < DEPTH", "assert property (@(posedge clk) disable iff (!rst_n) (in_ready == (mon_occ < DEPTH)));"),
    "FIFO_G3": ("out_valid matches monitored occupancy != 0", "assert property (@(posedge clk) disable iff (!rst_n) (out_valid == (mon_occ != 0)));"),
    "FIFO_G4": ("out_data matches monitored queue head when valid", "assert property (@(posedge clk) disable iff (!rst_n) (mon_occ != 0 |-> out_data == mon_read(mon_head)));"),
}
WRAPPER_DEFS = [
    ("rr_baseline", "rr_arbiter", "rr_baseline_top", "harness/rr_arbiter_baseline.sv", 3),
    ("rr_generated", "rr_arbiter", "rr_generated_top", "harness/rr_arbiter_generated.sv", 4),
    ("fifo_baseline", "sync_fifo", "fifo_baseline_top", "harness/sync_fifo_baseline.sv", 4),
    ("fifo_generated", "sync_fifo", "fifo_generated_top", "harness/sync_fifo_generated.sv", 4),
]
SVA_FILES = [
    ("rr_arbiter", "sva/rr_arbiter_concurrent.sv", "rr_arbiter_concurrent"),
    ("sync_fifo", "sva/sync_fifo_concurrent.sv", "sync_fifo_concurrent"),
]


def find_repo(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit.resolve()
    env = os.environ.get("SILICAMINE_REPO")
    if env:
        return Path(env).resolve()
    here = Path(__file__).resolve().parent
    for cand in [here, *here.parents]:
        if (cand / "rtl/rr_arbiter.sv").is_file() and (cand / "scripts/rtl_cosim.py").is_file():
            return cand
    raise SystemExit("cannot locate repository root; pass --repo or set SILICAMINE_REPO")


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def relpath(p: Path, repo: Path) -> str:
    try:
        return str(p.resolve().relative_to(repo.resolve()))
    except ValueError:
        return str(p.resolve())


def find_tools(explicit: Path | None):
    candidates = []
    if explicit is not None:
        candidates.append(("explicit", explicit.resolve()))
    env_dir = os.environ.get("OSS_CAD_SUITE_BIN")
    if env_dir:
        candidates.append(("env:OSS_CAD_SUITE_BIN", Path(env_dir).resolve()))
    w = shutil.which("yosys")
    if w:
        candidates.append(("PATH", Path(w).resolve().parent))
    fallback = Path("/tmp/opencode/ocs-second/oss-cad-suite/bin")
    if fallback.is_dir():
        candidates.append(("documented_local_fallback", fallback))
    for source, d in candidates:
        if all((d / t).is_file() for t in ("yosys", "sby", "verilator")):
            return d, source
    raise SystemExit(
        "cannot find yosys/sby/verilator; pass --tools-bin, set OSS_CAD_SUITE_BIN, "
        "or provide matching oss-cad-suite")


def run_cmd(cmd, cwd: Path, env: dict | None = None, timeout: int = 120):
    try:
        cp = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True,
                            timeout=timeout, env=env)
        return cp.returncode, cp.stdout, cp.stderr, False
    except subprocess.TimeoutExpired:
        return 124, "", "timeout", True
    except OSError as e:
        return 127, "", f"oserror:{e}", False


def classify_sby(rc: int, text: str, timed_out: bool):
    if timed_out:
        return "timeout"
    if "DONE (PASS" in text and rc == 0:
        return "pass"
    if "DONE (FAIL" in text:
        return "cex"
    if "DONE (UNKNOWN" in text or rc == 4:
        return "inconclusive"
    if "Status: failed" in text or "Assert failed" in text:
        return "cex"
    if "ERROR:" in text or rc not in (0,):
        if "ERROR:" in text:
            return "unsupported"
        return "fail"
    return "unknown"


def parse_wrapper_assertions(path: Path, set_name: str, target: str):
    lines = path.read_text().splitlines()
    out = []
    line_to_id = {}
    pending_id = None
    group = "generated" if "generated" in set_name else "baseline"
    provenance = ("template-generated monitor/reference property" if group == "generated"
                  else "hand-authored/template baseline from spec/Lean properties/memo examples")
    for lineno, line in enumerate(lines, 1):
        m = re.match(r"\s*//\s*ID:\s*(\S+)", line)
        if m:
            pending_id = m.group(1)
            continue
        if line.strip().startswith("assert(") and pending_id:
            meaning, sva_text = ASSERTION_META.get(pending_id, ("", ""))
            out.append({
                "id": pending_id, "set": set_name, "target": target,
                "group": group, "provenance": provenance,
                "llm_used": False,
                "meaning": meaning, "sva_text": sva_text,
                "immediate_form": re.sub(r"\s+", " ", line.strip()),
                "wrapper_path": "research/explorations/sva-fpv/harness/" +
                                ("rr_arbiter_baseline.sv" if set_name == "rr_baseline" else
                                 "rr_arbiter_generated.sv" if set_name == "rr_generated" else
                                 "sync_fifo_baseline.sv" if set_name == "fifo_baseline" else
                                 "sync_fifo_generated.sv"),
                "wrapper_line": lineno,
            })
            line_to_id[lineno] = pending_id
            pending_id = None
    return out, line_to_id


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
    if logs_dir.exists():
        shutil.rmtree(logs_dir)
    logs_dir.mkdir(parents=True, exist_ok=True)
    cex_dir = out_dir / "cex"
    witness_dir = out_dir / "witnesses"
    mutants_dir = out_dir / "mutants"
    for d in (cex_dir, witness_dir, mutants_dir):
        if d.exists():
            shutil.rmtree(d)
        d.mkdir(parents=True)

    failures: list[str] = []
    controls: dict[str, dict] = {}

    tools_dir, tool_source = find_tools(args.tools_bin)
    env = dict(os.environ)
    env["PATH"] = str(tools_dir) + os.pathsep + env.get("PATH", "")
    tool_versions = {}
    for t, expected in EXPECTED_TOOLS.items():
        exe = tools_dir / t
        if not exe.is_file():
            tool_versions[t] = {"available": False, "version": None, "expected_match": False}
            continue
        rc, out, err, _ = run_cmd([str(exe)] + TOOL_ARGS[t], repo, env, 30)
        ver = (out.strip().splitlines() or err.strip().splitlines() or [""])[0]
        tool_versions[t] = {
            "available": True,
            "version": ver,
            "exit_code": rc,
            "expected_match": all(s in ver for s in expected),
        }
    controls["tool_versions_match"] = {
        "pass": all(v["expected_match"] for v in tool_versions.values()),
        "versions": {k: v["version"] for k, v in tool_versions.items()},
        "source": tool_source,
    }
    if not controls["tool_versions_match"]["pass"]:
        failures.append("control_failed:tool_versions_match")

    # ---------------- input pin checks ----------------
    inputs = []
    for rp, expected in PINNED.items():
        p = repo / rp
        if not p.is_file():
            failures.append(f"missing_input:{rp}")
            inputs.append({"path": rp, "role": "pinned_input", "exists": False,
                           "size": None, "sha256": None, "expected_sha256": expected,
                           "match": False})
            continue
        actual = sha256_file(p)
        match = actual == expected
        if not match:
            failures.append(f"input_pin_mismatch:{rp}")
        inputs.append({"path": rp, "role": "pinned_input", "exists": True,
                       "size": p.stat().st_size, "sha256": actual,
                       "expected_sha256": expected, "match": match})
    harness_paths = [
        "research/explorations/sva-fpv/harness/rr_arbiter_baseline.sv",
        "research/explorations/sva-fpv/harness/rr_arbiter_generated.sv",
        "research/explorations/sva-fpv/harness/sync_fifo_baseline.sv",
        "research/explorations/sva-fpv/harness/sync_fifo_generated.sv",
        "research/explorations/sva-fpv/sva/rr_arbiter_concurrent.sv",
        "research/explorations/sva-fpv/sva/sync_fifo_concurrent.sv",
        "scripts/crosscheck/rtl-arbiter.py",
        "scripts/crosscheck/sync-fifo-rtl.py",
        "scripts/crosscheck/prim-fifo-secure.py",
        "scripts/audit_stats.py",
        "scripts/claims.py",
    ]
    for rp in harness_paths:
        p = repo / rp
        if not p.is_file():
            failures.append(f"missing_input:{rp}")
            inputs.append({"path": rp, "role": "harness_or_regression",
                           "exists": False, "size": None, "sha256": None,
                           "expected_sha256": None, "match": False})
        else:
            inputs.append({"path": rp, "role": "harness_or_regression",
                           "exists": True, "size": p.stat().st_size,
                           "sha256": sha256_file(p), "expected_sha256": None,
                           "match": True})
    controls["inputs_pinned"] = {
        "pass": all(e["exists"] and e["match"] for e in inputs),
        "count": len(inputs),
        "mismatches": [e["path"] for e in inputs if not (e["exists"] and e["match"])],
    }
    if not controls["inputs_pinned"]["pass"]:
        failures.append("control_failed:inputs_pinned")

    # ---------------- SVA interop: Verilator lint vs Yosys negative ----------------
    sva_interop = {"verilator_lint": [], "yosys_concurrent_sva_negative": []}
    for target, sva_rel, top in SVA_FILES:
        sva_rp = "research/explorations/sva-fpv/" + sva_rel
        sva_path = repo / sva_rp
        # Verilator lint (concurrent SVA syntax accepted)
        rc, out, err, to = run_cmd(
            [str(tools_dir / "verilator"), "--lint-only", "-Wall",
             "--top-module", top, str(sva_path)], repo, env, 60)
        log_name = f"verilator_lint_{target}.log"
        (logs_dir / log_name).write_text(out + err, encoding="utf-8")
        ok = (rc == 0 and not to)
        sva_interop["verilator_lint"].append({
            "target": target, "path": sva_rp, "top": top,
            "status": "pass" if ok else ("timeout" if to else "fail"),
            "pass": ok, "exit_code": rc, "log": f"logs/{log_name}",
        })
        if not ok:
            failures.append(f"verilator_lint_failed:{target}")
        # Yosys 0.71 built-in formal frontend rejects concurrent SVA
        rc2, out2, err2, to2 = run_cmd(
            [str(tools_dir / "yosys"), "-q", "-p",
             f"read_verilog -sv -formal {sva_rp}"], repo, env, 60)
        text2 = out2 + ("\n" + err2 if err2 else "")
        log_name2 = f"yosys_concurrent_sva_negative_{target}.log"
        (logs_dir / log_name2).write_text(text2, encoding="utf-8")
        errs = [re.sub(r"^.*?ERROR:", "ERROR:", l.strip())
                for l in text2.splitlines() if "ERROR:" in l]
        negative_ok = (rc2 != 0 and not to2 and any(
            ("syntax error" in e or "TOK_PROPERTY" in e or "unexpected" in e)
            for e in errs))
        sva_interop["yosys_concurrent_sva_negative"].append({
            "target": target, "path": sva_rp, "exit_code": rc2,
            "errors": errs[:4], "rejected_as_expected": bool(negative_ok),
            "log": f"logs/{log_name2}",
        })
    controls["verilator_concurrent_sva_lint_pass"] = {
        "pass": all(x["pass"] for x in sva_interop["verilator_lint"]),
        "results": sva_interop["verilator_lint"],
    }
    controls["yosys_concurrent_sva_rejected_recorded"] = {
        "pass": all(x["rejected_as_expected"] for x in sva_interop["yosys_concurrent_sva_negative"]),
        "results": sva_interop["yosys_concurrent_sva_negative"],
    }
    if not controls["yosys_concurrent_sva_rejected_recorded"]["pass"]:
        failures.append("control_failed:yosys_concurrent_sva_rejected_recorded")

    # ---------------- SBY helper ----------------
    def run_sby(name, wrapper_path: Path, rtl_path: Path, top: str,
                mode: str, depth: int, witness: bool = False,
                line_to_id=None, save_cex: bool = False, cex_meta=None,
                save_witness: bool = False):
        job_dir = work / name
        if job_dir.exists():
            shutil.rmtree(job_dir)
        job_dir.mkdir(parents=True)
        shutil.copyfile(wrapper_path, job_dir / "wrapper.sv")
        shutil.copyfile(rtl_path, job_dir / "dut.sv")
        define = " -DWITNESS" if witness else ""
        sby_text = "\n".join([
            "[options]",
            f"mode {mode}",
            f"depth {depth}",
            "",
            "[engines]",
            "smtbmc bitwuzla",
            "",
            "[script]",
            f"read -formal{define} wrapper.sv dut.sv",
            f"prep -top {top}",
            "",
            "[files]",
            "wrapper.sv",
            "dut.sv",
        ]) + "\n"
        (job_dir / "job.sby").write_text(sby_text)
        rc, out, err, to = run_cmd(
            [str(tools_dir / "sby"), "-f", "job.sby"], job_dir, env, SBY_TIMEOUT_S)
        text = out + ("\n[stderr]\n" + err if err else "")
        log_name = f"{name}.log"
        (logs_dir / log_name).write_text(text, encoding="utf-8")
        status = classify_sby(rc, text, to)
        covers = len(re.findall(r"Reached cover statement", text))
        failed_assert = []
        failed_lines = []
        failed_step = None
        for l in text.splitlines():
            m = re.search(r"(Assert failed in .*|failed assertion .*)", l)
            if m:
                val = m.group(1).strip()
                if val not in failed_assert:
                    failed_assert.append(val)
            for lm in re.finditer(r"wrapper\.sv:(\d+)", l):
                if lm.group(1).isdigit():
                    failed_lines.append(int(lm.group(1)))
        sm = re.search(r"(?:failed assertion|Assert failed).*?step (\d+)", text)
        if sm:
            failed_step = int(sm.group(1))
        failed_ids = []
        if line_to_id:
            for ln in failed_lines:
                if ln in line_to_id and line_to_id[ln] not in failed_ids:
                    failed_ids.append(line_to_id[ln])
        result = {
            "status": status, "exit_code": rc, "timeout": to,
            "covers_reached": covers,
            "failed_assertion": failed_assert[:3],
            "failed_assertion_ids": failed_ids,
            "failed_step": failed_step,
            "log": f"logs/{log_name}",
        }
        if mode == "cover" and save_witness:
            cover_lines = []
            for l in text.splitlines():
                m = re.search(r"(Reached cover statement .*)", l)
                if m:
                    val = re.sub(r"\s+", " ", m.group(1).strip())
                    if val not in cover_lines:
                        cover_lines.append(val)
            vcds = []
            eng = job_dir / "job" / "engine_0"
            if eng.is_dir():
                for v in sorted(eng.glob("trace*.vcd")):
                    dest = witness_dir / f"{name}_{v.name}"
                    shutil.copyfile(v, dest)
                    vcds.append(f"witnesses/{dest.name}")
            wdoc = {
                "name": name, "top": top, "mode": mode,
                "status": status, "covers_reached": covers,
                "cover_lines": cover_lines,
                "vcd_files": vcds,
                "log": f"logs/{log_name}",
            }
            wpath = witness_dir / f"{name}.json"
            wpath.write_text(json.dumps(wdoc, indent=2, ensure_ascii=False) + "\n",
                             encoding="utf-8")
            result["witness_json"] = f"witnesses/{wpath.name}"
        if status == "cex" and save_cex:
            vcd_rel = None
            eng = job_dir / "job" / "engine_0"
            if eng.is_dir():
                for vname in ("trace.vcd", "trace_induct.vcd"):
                    src = eng / vname
                    if src.is_file():
                        dest = cex_dir / f"{name}.vcd"
                        shutil.copyfile(src, dest)
                        vcd_rel = f"cex/{dest.name}"
                        break
            cdoc = {
                "name": name, "top": top, "mode": mode, "depth": depth,
                "status": status,
                "failed_assertion_ids": failed_ids,
                "failed_assertion_messages": failed_assert[:3],
                "failed_step": failed_step,
                "vcd_file": vcd_rel,
                "wrapper_sha256": sha256_file(wrapper_path),
                "dut_sha256": sha256_file(rtl_path),
                "log": f"logs/{log_name}",
                "reproduce_command": "python3 research/explorations/sva-fpv/run.py",
            }
            if cex_meta:
                cdoc.update(cex_meta)
            cpath = cex_dir / f"{name}.json"
            cpath.write_text(json.dumps(cdoc, indent=2, ensure_ascii=False) + "\n",
                             encoding="utf-8")
            result["cex_json"] = f"cex/{cpath.name}"
            result["cex_vcd"] = vcd_rel
        return result

    harness = repo / "research/explorations/sva-fpv/harness"
    rtl_map = {
        "rr_arbiter": repo / "rtl/rr_arbiter.sv",
        "sync_fifo": repo / "rtl/sync_fifo.sv",
    }
    wrapper_info = []
    for set_name, target, top, rel_wrap, witness_expected in WRAPPER_DEFS:
        wrapper_info.append({
            "set": set_name, "target": target, "top": top,
            "wrapper": rel_wrap, "witness_covers": witness_expected,
            "properties": PROPERTY_DESCRIPTIONS[top],
            "assertions_count": len(PROPERTY_DESCRIPTIONS[top]),
        })

    assertion_catalog = []
    wrapper_line_maps = {}
    for set_name, target, top, rel_wrap, _wc in WRAPPER_DEFS:
        wpath = repo / "research/explorations/sva-fpv" / rel_wrap
        cat, lmap = parse_wrapper_assertions(wpath, set_name, target)
        assertion_catalog.extend(cat)
        wrapper_line_maps[set_name] = lmap
    for wi in wrapper_info:
        ids = [a["id"] for a in assertion_catalog if a["set"] == wi["set"]]
        wi["assertion_ids"] = ids
        wi["assertions_count"] = len(ids)

    # ---------------- mutants ----------------
    arb_src = (repo / "rtl/rr_arbiter.sv").read_text()
    fifo_src = (repo / "rtl/sync_fifo.sv").read_text()
    mutant_defs = []

    def add_mutant(mid, target, old, new, desc):
        src = arb_src if target == "rr_arbiter" else fifo_src
        assert old in src, (mid, "old text not found")
        mtext = src.replace(old, new)
        assert mtext != src
        mutant_defs.append({
            "id": mid, "target": target, "description": desc,
            "replacement_old": old, "replacement_new": new,
            "mutant_sha256": hashlib.sha256(mtext.encode()).hexdigest(),
            "text": mtext,
        })

    add_mutant("arb_m1_no_grant", "rr_arbiter",
               "grant_d[idx] = 1'b1;", "grant_d[idx] = 1'b0;",
               "grant bit never set (no grant ever)")
    add_mutant("arb_m2_multi_grant", "rr_arbiter",
               "if (!found && req[idx]) begin", "if (req[idx]) begin",
               "found flag ignored: multiple grant bits possible")
    add_mutant("arb_m3_ptr_frozen", "rr_arbiter",
               "ptr_d        = (idx == N_REQ - 1) ? '0 : PTR_W'(idx + 1);",
               "ptr_d        = ptr_q;",
               "rotating pointer never advances")
    add_mutant("fifo_m1_ready_threshold", "sync_fifo",
               "assign in_ready  = (count_q < DEPTH);",
               "assign in_ready  = (count_q < (DEPTH - 1));",
               "in_ready deasserts one slot early")
    add_mutant("fifo_m2_wrong_read_lane", "sync_fifo",
               "assign out_data  = mem[head_q];",
               "assign out_data  = mem[tail_q];",
               "read data from tail instead of head")
    add_mutant("fifo_m3_count_update", "sync_fifo",
               "2'b10:   count_q <= count_q + 1'b1;",
               "2'b10:   count_q <= count_q - 1'b1;",
               "push decrements count instead of incrementing")

    for m in mutant_defs:
        orig = (arb_src if m["target"] == "rr_arbiter" else fifo_src).splitlines(True)
        mut = m["text"].splitlines(True)
        diff_text = "".join(difflib.unified_diff(
            orig, mut, fromfile=f"rtl/{'rr_arbiter.sv' if m['target'] == 'rr_arbiter' else 'sync_fifo.sv'}",
            tofile=f"mutants/{m['id']}.sv"))
        dpath = mutants_dir / f"{m['id']}.diff"
        dpath.write_text(diff_text, encoding="utf-8")
        m["diff_path"] = f"mutants/{dpath.name}"
        m["diff_sha256"] = hashlib.sha256(diff_text.encode()).hexdigest()

    work = Path(tempfile.mkdtemp(prefix="sva-fpv-"))
    try:
        # golden runs: BMC, cover-witness, induction attempt
        golden_runs = []
        for set_name, target, top, rel_wrap, witness_expected in WRAPPER_DEFS:
            wpath = repo / "research/explorations/sva-fpv" / rel_wrap
            lmap = wrapper_line_maps[set_name]
            bmc = run_sby(f"golden_{set_name}_bmc", wpath, rtl_map[target],
                          top, "bmc", BMC_DEPTH, line_to_id=lmap)
            cover = run_sby(f"golden_{set_name}_cover", wpath, rtl_map[target],
                            top, "cover", COVER_DEPTH, witness=True,
                            line_to_id=lmap, save_witness=True)
            prove = run_sby(f"golden_{set_name}_prove", wpath, rtl_map[target],
                            top, "prove", PROVE_DEPTH, line_to_id=lmap)
            golden_runs.append({
                "set": set_name, "target": target, "top": top,
                "bmc": bmc, "cover": cover, "induction_attempt": prove,
                "witness_covers_expected": witness_expected,
            })
        controls["golden_bmc_pass"] = {
            "pass": all(r["bmc"]["status"] == "pass" for r in golden_runs),
            "runs": [{"set": r["set"], "status": r["bmc"]["status"]} for r in golden_runs],
        }
        if not controls["golden_bmc_pass"]["pass"]:
            failures.append("control_failed:golden_bmc_pass")
        cover_ok = all(
            r["cover"]["status"] == "pass" and
            r["cover"]["covers_reached"] >= r["witness_covers_expected"]
            for r in golden_runs)
        controls["golden_cover_witness_nonvacuity"] = {
            "pass": bool(cover_ok),
            "runs": [{"set": r["set"], "status": r["cover"]["status"],
                      "covers_reached": r["cover"]["covers_reached"],
                      "expected": r["witness_covers_expected"]} for r in golden_runs],
        }
        if not cover_ok:
            failures.append("control_failed:golden_cover_witness_nonvacuity")

        # broken property controls: append assert(1'b0) to baseline wrappers
        broken_controls = []
        for set_name in ("rr_baseline", "fifo_baseline"):
            target = "rr_arbiter" if set_name.startswith("rr_") else "sync_fifo"
            top = "rr_baseline_top" if target == "rr_arbiter" else "fifo_baseline_top"
            rel_wrap = ("harness/rr_arbiter_baseline.sv" if target == "rr_arbiter"
                        else "harness/sync_fifo_baseline.sv")
            src = (repo / "research/explorations/sva-fpv" / rel_wrap).read_text()
            marker = "if (f_past_valid && rst_n) begin"
            assert marker in src
            broken = src.replace(marker, marker + "\n      assert(1'b0);", 1)
            bpath = work / f"broken_{set_name}.sv"
            bpath.write_text(broken)
            cat_b, lmap_b = parse_wrapper_assertions(bpath, set_name, target)
            res = run_sby(
                f"broken_property_{set_name}", bpath, rtl_map[target],
                top, "bmc", 4, line_to_id=lmap_b, save_cex=True,
                cex_meta={"kind": "broken_property_control",
                          "set": set_name, "target": target,
                          "note": "golden RTL + intentionally appended assert(1'b0)"})
            broken_controls.append({
                "set": set_name, "target": target,
                "expected": "cex/fail",
                "status": res["status"],
                "detected": bool(res["status"] == "cex" and res.get("cex_json")),
                "failed_assertion": res["failed_assertion"],
                "cex_json": res.get("cex_json"),
                "cex_vcd": res.get("cex_vcd"),
                "log": res["log"],
            })
        controls["broken_property_control_fails"] = {
            "pass": all(b["detected"] for b in broken_controls) and bool(broken_controls),
            "runs": broken_controls,
        }
        if not controls["broken_property_control_fails"]["pass"]:
            failures.append("control_failed:broken_property_control_fails")

        # broken constraint control: force reset permanently; cover witnesses must fail
        broken_constraint_controls = []
        rr_src = (repo / "research/explorations/sva-fpv/harness/rr_arbiter_baseline.sv").read_text()
        old_marker = "always @* begin"
        assert old_marker in rr_src
        bc_src = rr_src.replace(old_marker, old_marker + "\n    assume(!rst_n);", 1)
        bc_path = work / "broken_constraint_rr.sv"
        bc_path.write_text(bc_src)
        bc_cover = run_sby(
            "broken_constraint_rr_cover", bc_path, rtl_map["rr_arbiter"],
            "rr_baseline_top", "cover", 4, witness=True, save_witness=True)
        detected_constraint = not (
            bc_cover["status"] == "pass" and bc_cover["covers_reached"] >= 3)
        broken_constraint_controls.append({
            "set": "rr_baseline", "target": "rr_arbiter",
            "constraint": "assume(!rst_n) unconditionally (over-constrained reset)",
            "expected": "cover witness unreachable / non-pass",
            "status": bc_cover["status"],
            "covers_reached": bc_cover["covers_reached"],
            "witness_json": bc_cover.get("witness_json"),
            "detected_vacuity": bool(detected_constraint),
            "log": bc_cover["log"],
        })
        controls["broken_constraint_vacuity_detected"] = {
            "pass": bool(detected_constraint),
            "runs": broken_constraint_controls,
        }
        if not detected_constraint:
            failures.append("control_failed:broken_constraint_vacuity_detected")

        # mutant kill matrix
        mutant_runs = []
        kill_matrix = []
        for m in mutant_defs:
            mpath = work / f"{m['id']}.sv"
            mpath.write_text(m["text"])
            row = {"mutant": m["id"], "target": m["target"],
                   "description": m["description"]}
            for set_name, target, top, rel_wrap, _wc in WRAPPER_DEFS:
                if target != m["target"]:
                    continue
                wpath = repo / "research/explorations/sva-fpv" / rel_wrap
                lmap = wrapper_line_maps[set_name]
                r = run_sby(
                    f"mutant_{m['id']}_{set_name}", wpath, mpath,
                    top, "bmc", BMC_DEPTH, line_to_id=lmap, save_cex=True,
                    cex_meta={"kind": "mutant_kill", "mutant": m["id"],
                              "set": set_name, "target": target,
                              "description": m["description"],
                              "mutant_sha256": m["mutant_sha256"],
                              "diff_path": m["diff_path"]})
                killed = (r["status"] == "cex")
                run_rec = {
                    "mutant": m["id"], "target": m["target"],
                    "set": set_name, "status": r["status"],
                    "killed": killed,
                    "cex_available": bool(killed and r.get("cex_json")),
                    "killed_by_assertions": r.get("failed_assertion_ids", []),
                    "failed_step": r.get("failed_step"),
                    "failed_assertion": r["failed_assertion"],
                    "cex_json": r.get("cex_json"),
                    "cex_vcd": r.get("cex_vcd"),
                    "log": r["log"],
                }
                mutant_runs.append(run_rec)
                row[set_name] = r["status"]
                row[set_name + "_killed"] = killed
            kill_matrix.append(row)
        assertion_kill_counts = {}
        for set_name, target, top, rel_wrap, _wc in WRAPPER_DEFS:
            counts = {a["id"]: 0 for a in assertion_catalog if a["set"] == set_name}
            for r in mutant_runs:
                if r["set"] != set_name:
                    continue
                for aid in r.get("killed_by_assertions", []):
                    counts[aid] = counts.get(aid, 0) + 1
            assertion_kill_counts[set_name] = dict(sorted(counts.items()))
        # per-target/per-set kill stats
        kill_stats = {}
        for target in ("rr_arbiter", "sync_fifo"):
            tm = [m for m in mutant_defs if m["target"] == target]
            for set_name, tg, top, rel_wrap, _ in WRAPPER_DEFS:
                if tg != target:
                    continue
                runs = [r for r in mutant_runs
                        if r["target"] == target and r["set"] == set_name]
                killed = sum(1 for r in runs if r["killed"])
                status_counts = dict(sorted(Counter(r["status"] for r in runs).items()))
                non_success = {k: v for k, v in status_counts.items()
                               if k not in ("pass", "cex")}
                kill_stats[f"{target}:{set_name}"] = {
                    "mutants_total": len(tm), "killed": killed,
                    "kill_rate": round(killed / len(tm), 6) if tm else None,
                    "status_counts": status_counts,
                    "killed_mutants": sorted(r["mutant"] for r in runs if r["killed"]),
                    "survived_mutants": sorted(r["mutant"] for r in runs if not r["killed"]),
                    "non_success_status_counts": non_success,
                }
        # generated candidate adequacy: at least 75% kill on each target
        gen_ok = all(
            kill_stats[f"{target}:{set_suffix}"]["kill_rate"] is not None and
            kill_stats[f"{target}:{set_suffix}"]["kill_rate"] >= 0.75
            for target, set_suffix in (("rr_arbiter", "rr_generated"),
                                       ("sync_fifo", "fifo_generated")))
        controls["generated_candidates_kill_at_least_75pct"] = {
            "pass": bool(gen_ok),
            "detail": {k: v for k, v in kill_stats.items() if "generated" in k},
        }
        if not gen_ok:
            failures.append("control_failed:generated_candidates_kill_at_least_75pct")

        # ---------------- existing regressions ----------------
        regressions = {}
        reg_defs = [
            ("rtl_cosim", [sys.executable, str(repo / "scripts/rtl_cosim.py")]),
            ("crosscheck_rtl_arbiter",
             [sys.executable, str(repo / "scripts/crosscheck/rtl-arbiter.py")]),
            ("crosscheck_sync_fifo",
             [sys.executable, str(repo / "scripts/crosscheck/sync-fifo-rtl.py")]),
            ("crosscheck_prim_fifo_secure",
             [sys.executable, str(repo / "scripts/crosscheck/prim-fifo-secure.py")]),
            ("audit_stats_check",
             [sys.executable, str(repo / "scripts/audit_stats.py"), "--check"]),
            ("claims_check",
             [sys.executable, str(repo / "scripts/claims.py"), "check"]),
        ]
        for name, cmd in reg_defs:
            rc, out, err, to = run_cmd(cmd, repo, env, 180)
            (logs_dir / f"{name}.log").write_text(
                out + ("\n[stderr]\n" + err if err else ""), encoding="utf-8")
            ok = (rc == 0 and not to)
            regressions[name] = {
                "command": " ".join(
                    ("python3" if c == sys.executable else
                     (str(Path(c).relative_to(repo)) if str(c).startswith(str(repo)) else c))
                    for c in cmd),
                "exit_code": rc, "timeout": to, "pass": ok,
                "log": f"logs/{name}.log",
            }
            controls[f"regression_{name}"] = {"pass": ok, "exit_code": rc}
            if not ok:
                failures.append(f"control_failed:regression_{name}")
    finally:
        shutil.rmtree(work, ignore_errors=True)

    # ---------------- artifact collection / additional controls ----------------
    cex_files = sorted(str(p.relative_to(out_dir)) for p in cex_dir.rglob("*") if p.is_file())
    witness_files = sorted(str(p.relative_to(out_dir)) for p in witness_dir.rglob("*") if p.is_file())
    mutant_diffs = [{"mutant": m["id"], "path": m["diff_path"], "sha256": m["diff_sha256"]}
                    for m in mutant_defs]
    controls["assertion_catalog_complete"] = {
        "pass": bool(len(assertion_catalog) == 19 and all(
            len([a for a in assertion_catalog if a["set"] == ps["set"]]) == ps["assertions_count"]
            for ps in wrapper_info)),
        "assertion_count": len(assertion_catalog),
        "by_set": {ps["set"]: ps["assertions_count"] for ps in wrapper_info},
        "llm_used": False,
    }
    if not controls["assertion_catalog_complete"]["pass"]:
        failures.append("control_failed:assertion_catalog_complete")
    controls["mutants_4_to_6"] = {
        "pass": 4 <= len(mutant_defs) <= 6,
        "mutants_total": len(mutant_defs),
        "mutant_ids": [m["id"] for m in mutant_defs],
    }
    if not controls["mutants_4_to_6"]["pass"]:
        failures.append("control_failed:mutants_4_to_6")
    cex_docs = []
    cex_missing_fields = []
    for p in sorted(cex_dir.glob("*.json")):
        try:
            doc = json.loads(p.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            doc = {}
        cex_docs.append(doc)
        for key in ("wrapper_sha256", "dut_sha256", "failed_assertion_messages",
                    "failed_step", "reproduce_command", "log"):
            if key not in doc:
                cex_missing_fields.append(f"{p.name}:{key}")
    expected_cex_runs = (
        sum(1 for r in mutant_runs if r["killed"]) +
        sum(1 for b in broken_controls if b["detected"]))
    controls["cex_artifacts_saved_with_fields"] = {
        "pass": bool(len(cex_docs) == expected_cex_runs and not cex_missing_fields),
        "cex_jsons": len(cex_docs),
        "expected_from_killed_mutants_and_broken_props": expected_cex_runs,
        "missing_fields": cex_missing_fields,
        "cex_files": cex_files,
    }
    if not controls["cex_artifacts_saved_with_fields"]["pass"]:
        failures.append("control_failed:cex_artifacts_saved_with_fields")
    golden_witness_json = [r["cover"].get("witness_json") for r in golden_runs]
    controls["witness_artifacts_saved"] = {
        "pass": bool(
            all(w and (out_dir / w).is_file() for w in golden_witness_json) and
            all((out_dir / b["witness_json"]).is_file()
                for b in broken_constraint_controls if b.get("witness_json"))),
        "witness_files": witness_files,
    }
    if not controls["witness_artifacts_saved"]["pass"]:
        failures.append("control_failed:witness_artifacts_saved")

    failures = list(dict.fromkeys(failures))

    script_path = Path(__file__).resolve()
    results = {
        "meta": {
            "probe_id": "sva-fpv",
            "seed": SEED,
            "seed_hex": "0x0",
            "seed_usage": "none; deterministic formal runs, fixed placeholder seed 0",
            "subject": "SVA/FPV candidate assertion evaluation on rtl/rr_arbiter.sv and rtl/sync_fifo.sv: Verilator concurrent-SVA lint + Yosys/SBY immediate-assert wrappers + RTL mutation kill rates",
            "script_path": script_path.name,
            "script_sha256": sha256_file(script_path),
            "tool_versions": tool_versions,
            "tool_provenance": {
                "resolution_source": tool_source,
                "acquisition": "Preinstalled YosysHQ oss-cad-suite unpacked at volatile /tmp/opencode/ocs-second/oss-cad-suite (not committed). Resolved from --tools-bin, OSS_CAD_SUITE_BIN, PATH, or documented local fallback; versions checked: Yosys 0.71+164 (git sha1 9e75a4385), SBY v0.71-7-gb21f778, Verilator 5.055, bitwuzla 0.9.1. Re-provision with matching oss-cad-suite or pass --tools-bin.",
                "sby_command": "sby -f job.sby (mode bmc depth 8 / cover depth 8 with -DWITNESS / prove depth 8; engines smtbmc bitwuzla; read -formal wrapper.sv dut.sv; prep -top <top>)",
                "verilator_command": "verilator --lint-only -Wall --top-module <top> sva/<file>.sv",
                "yosys_negative_command": "yosys -q -p 'read_verilog -sv -formal sva/<file>.sv'",
            },
            "python": platform.python_version(),
            "platform": platform.platform(),
        },
        "config": {
            "seed": SEED,
            "bmc_depth": BMC_DEPTH,
            "cover_depth": COVER_DEPTH,
            "prove_depth": PROVE_DEPTH,
            "sby_timeout_seconds": SBY_TIMEOUT_S,
            "targets": {
                "rr_arbiter": "rtl/rr_arbiter.sv (N_REQ=4)",
                "sync_fifo": "rtl/sync_fifo.sv (DEPTH=4, DATA_W=8)",
            },
            "conversion_rules": "Concurrent SVA candidate strings are syntax-checked with Verilator; Yosys 0.71 cannot parse concurrent SVA, so the same properties are expressed as immediate assert(...) in wrappers using prev_* registers, monitor counters/queues, initial-reset assumption f_past_valid->assume(!rst_n), and persistent history monitors for $past-style temporal references. Cover statements (enabled with -DWITNESS) check non-vacuous reachability.",
            "property_sets": wrapper_info,
            "candidate_groups": {
                "baseline": {
                    "provenance": "hand-authored/template baseline properties derived from RTL spec, Lean theorem names, and memo examples",
                    "assertions": [a["id"] for a in assertion_catalog if a["group"] == "baseline"],
                },
                "generated": {
                    "provenance": "template-generated monitor/reference property set (pointer/occupancy/queue monitors and bounded fairness counters)",
                    "assertions": [a["id"] for a in assertion_catalog if a["group"] == "generated"],
                },
                "llm_used": False,
                "llm_note": "No LLM API available; no LLM candidates were generated and no pseudo-LLM results are reported.",
            },
            "induction_conditions": {
                "mode": "SBY mode prove, depth 8, smtbmc bitwuzla, basecase depth 8 + k-induction over the same wrapper",
                "extra_invariants": "none added beyond wrapper monitor registers and initial reset assumption",
                "observed": "only rr_baseline induction attempt passed; rr_generated, fifo_baseline, fifo_generated were inconclusive (recorded separately, never counted as pass)",
                "claim": "bounded BMC depth 8 is the primary evidence; no unbounded proof is claimed",
            },
            "bounded_scope": "BMC depth 8; cover-witness depth 8; induction attempt depth 8; fairness property is a bounded wait-counter invariant, not an unbounded starvation-free liveness theorem",
            "status_policy": "pass = SBY DONE(PASS); cex = counterexample/failure; timeout/inconclusive/unsupported/unknown are never pass or killed; mutant killed means status==cex on mutant run",
            "open_parameters": "BMC/cover depth 8; induction attempt depth 8 recorded separately (unbounded proof not required/claimed); mutants list below",
            "mutants": [{k: v for k, v in m.items() if k != "text"} for m in mutant_defs],
        },
        "detection_definitions": {
            "golden_pass": "all golden immediate-assertion wrappers return SBY BMC PASS at depth 8",
            "mutant_killed": "SBY returns a counterexample/failure (status cex) for the mutant under the given property set; timeout/inconclusive/unsupported are not killed",
            "kill_rate": "killed mutants / total mutants for that target and property set",
            "nonvacuity": "cover-witness run passes and reaches at least all declared cover statements; broken-property control must fail (CEX)",
            "sva_interop": "Verilator lint accepts concurrent SVA syntax (exit 0); Yosys 0.71 built-in read_verilog rejects concurrent SVA (recorded negative); Yosys formal verification uses immediate assertion wrappers",
        },
        "inputs": inputs,
        "sva_interop": sva_interop,
        "assertion_catalog": assertion_catalog,
        "assertion_kill_counts": assertion_kill_counts,
        "golden_runs": golden_runs,
        "broken_property_controls": broken_controls,
        "broken_constraint_controls": broken_constraint_controls,
        "mutants": [{k: v for k, v in m.items() if k != "text"} for m in mutant_defs],
        "mutant_diffs": mutant_diffs,
        "mutant_runs": mutant_runs,
        "kill_stats": kill_stats,
        "kill_matrix": kill_matrix,
        "cex_files": cex_files,
        "witness_files": witness_files,
        "regression_checks": regressions,
        "controls": controls,
        "failures": failures,
    }
    (out_dir / "results.json").write_text(
        json.dumps(results, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    # CSV kill matrix
    import csv
    if kill_matrix:
        cols = ["mutant", "target", "description", "rr_baseline",
                "rr_baseline_killed", "rr_generated", "rr_generated_killed",
                "fifo_baseline", "fifo_baseline_killed",
                "fifo_generated", "fifo_generated_killed"]
        with (out_dir / "kill_matrix.csv").open("w", newline="", encoding="utf-8") as fh:
            w = csv.DictWriter(fh, fieldnames=cols, extrasaction="ignore")
            w.writeheader()
            for row in kill_matrix:
                w.writerow(row)
    print(json.dumps({
        "out_dir": str(out_dir),
        "golden": [{"set": r["set"], "bmc": r["bmc"]["status"],
                    "cover": r["cover"]["status"],
                    "covers": r["cover"]["covers_reached"],
                    "prove": r["induction_attempt"]["status"]}
                   for r in golden_runs],
        "broken": [{"set": b["set"], "status": b["status"]} for b in broken_controls],
        "kill_stats": kill_stats,
        "controls": {k: v["pass"] for k, v in controls.items()},
        "failures": failures,
    }, indent=2))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())

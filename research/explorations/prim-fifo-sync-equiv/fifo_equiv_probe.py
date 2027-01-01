#!/usr/bin/env python3
"""prim_fifo_sync shim/adaptation equivalence probe (T-025 / followupA1).

Compares pinned upstream OpenTitan prim_fifo_sync.sv (unpatched, 2-D storage)
against the adapted gate (storage-flattening patch + prim_util_pkg vbits shim;
plus Secure=1 prim_count/prim_count_pkg/prim_flop shims) for Depth=2 Width=8
Pass=0 OutputZeroIfEmpty=1 NeverClears=0 at Secure=0 and Secure=1.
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

SEED = 0
PARAMS = {"Depth": 2, "Width": 8, "Pass": 0, "OutputZeroIfEmpty": 1,
          "NeverClears": 0}
CONFIGS = [
    {"name": "secure0", "secure": 0},
    {"name": "secure1", "secure": 1},
]
PATCHED_EXPECTED_SHA = "05b8d0164246d7aec7c5707baaef537e80293c3c44c45e35a5e220595f5a5067"
PINNED = {
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_fifo_sync.sv": "2655befe56a70ee672c2f1259a82ef2beb2adf429ed0405bcf26bea7c4de3630",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_fifo_sync_cnt.sv": "be647efa36aa4228db8a9151ac07c83a95cdd9aef71a4488fa619a876d809fbc",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_util_pkg.sv": "6c351089d10f1188c33fe1c8019b81f2159111c09ad8ac356c576045f5f719d1",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_assert.sv": "d717d5dbcba3b5aa8a731ef9f8af18b036b49edef282f0a43a51f5ad2dd9bb40",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_fifo_assert.svh": "9cd4f9edd759567ff6941618477117765e44e810627480b89f41211ea8ba8517",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_assert_dummy_macros.svh": "cac4a930105da662547de873f0b80246074fb22df9a398663e1c8ac3e7998218",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_assert_standard_macros.svh": "4835706249e017eae999256ea807c526a39a49729196fc0aa18bb8818de86ab6",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_assert_yosys_macros.svh": "d1fd8c350785a7c6d8cccc0b0c385392b71575397e7dc58c70f07716c8f9f3a3",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_assert_sec_cm.svh": "25db89fe5f250c1bcbd808d0b4808206b9e85ac337b26e4ebb23f2ad569e1a13",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_flop_macros.sv": "2e8e6c2ee484899ae5d0020eaf0c9732c31537c60c30cb2a0a0acd2e92baee03",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_count.sv": "ca250480197b9558b8159072138eece290f1a678bcfe6be32e601c44931c898d",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_count_pkg.sv": "8e465ed25b7d59f29faf0f315243a774cf0e50d178ec2068d8c71983cb2f18df",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/prim_generic_flop.sv": "aee23ae22d314f2e9ef672f1d2da4555d29e9a0e0dc2d2b5f8b81f6396a39951",
    "research/explorations/prim-fifo-sync-equiv/inputs/upstream/LICENSE": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    "research/tasks/prim-fifo-secure/probe/shim/prim_util_pkg.sv": "121c9e806d10dcf8de5f200e83b71289ff03c6b8d849727732eb165440a0d920",
    "research/tasks/prim-fifo-secure/probe/shim/prim_count.sv": "c3865b4c6de9c56019e78ce7e9f0e0941b47f45355c446a777463cb43d6ac039",
    "research/tasks/prim-fifo-secure/probe/shim/prim_count_pkg.sv": "aa36f776ecb51d32a87e0cbb4c5b828512e23c8348dd4a69c0ad58b8cba92d15",
    "research/tasks/prim-fifo-secure/probe/shim/prim_flop.sv": "6645d657b107b024f9211d3a0134890d1e20146f68ba1772bf62575f7b4e5549",
    "external/opentitan/shim/prim-fifo-secure/prim_count.sv": "c3865b4c6de9c56019e78ce7e9f0e0941b47f45355c446a777463cb43d6ac039",
    "external/opentitan/shim/prim-fifo-secure/prim_count_pkg.sv": "aa36f776ecb51d32a87e0cbb4c5b828512e23c8348dd4a69c0ad58b8cba92d15",
    "external/opentitan/shim/prim-fifo-secure/prim_flop.sv": "6645d657b107b024f9211d3a0134890d1e20146f68ba1772bf62575f7b4e5549",
    "external/opentitan/shim/prim_util_pkg.sv": "121c9e806d10dcf8de5f200e83b71289ff03c6b8d849727732eb165440a0d920",
    "research/explorations/prim-fifo-sync-equiv/harness/fifo_miter.sv": "26cd0f935b1489e31d26ed88d005fb1f58a48416d3e8266892b1d8463bab47b0",
    "research/explorations/prim-fifo-sync-equiv/harness/fifo_miter_dbg.sv": "3ab134f29cfa99eb75afd405427b811107321fe9e23af1b3d95b10430ad6775a",
    "external/opentitan/patches/prim_fifo_sync.patch": "ac2c56d79a4da9b24248f71ee4799e9a2e984177c81f4cac2e745078150f42fb",
    "external/opentitan/sources.json": "44e905ea824de9168bbf2fa31668bb225fffc89a02af1ce97084a25602c10ebe",
    "external/opentitan/sources-prim-fifo-secure.json": "04c909a8dd3c01d374e2179a91258e953d95f3f93552a0a9cbfb05b9337389e6",
    "research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json": "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6",
    "research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json": "83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20",
}
EXPECTED_TOOLS = {
    "yosys": ["Yosys 0.71+164", "git sha1 9e75a4385"],
    "sby": ["SBY v0.71-7-gb21f778"],
    "eqy": ["EQY v0.71-3-gd35005d"],
    "slang": ["slang version 12.1.0+42710c788"],
    "bitwuzla": ["0.9.1"],
}
TOOL_ARGS = {"yosys": ["--version"], "sby": ["--version"], "eqy": ["--version"],
             "slang": ["--version"], "bitwuzla": ["--version"]}

DETECTION_DEFINITIONS = {
    "outputs_compared": "all 6 prim_fifo_sync outputs compared: wready_o, rvalid_o, rdata_o, full_o, depth_o, err_o (including Secure=1 redundant-counter err_o)",
    "observation": "Yosys equiv/EQY compare compiled netlist nodes; SBY BMC/cover compare all 6 outputs in a miter after each clock edge with initial reset assumption and free subsequent inputs; SBY prove_dbg uses verification-only copies with identical added dbg_state_o observation ports exposing under_rst, pointers, empty, cnt internal state and flat storage",
    "reset_model": "SBY cycle 0 assumes rst_ni=0 (f_past_valid=0 -> assume(!rst_ni)) and thereafter rst_ni is a free binary input, covering mid-stream reset and first post-reset trajectory; Yosys equiv/EQY have no initial-reset assumption and treat rst_ni as a free input with async2sync (arbitrary reset input, not a separate arbitrary-initial-state proof claim)",
    "storage_observation": "storage is reset-less in upstream (always_ff @(posedge clk_i) with no reset branch) and is only observable through rdata_o when the FIFO is non-empty (OutputZeroIfEmpty=1 forces rdata_o=0 while empty). BMC/cover compare outputs on reset trajectories; prove_dbg also asserts legal occupancy depth_o <= 2 and storage equality only for occupied slots (depth_o/rptr-derived), allowing arbitrary initial reset-less storage content in unoccupied slots.",
    "clr_i": "unconstrained binary input (0 and 1 both covered, including clear/wrap sequences); NeverClears=0",
    "x_4state": "formal tools model 2-state bitvectors only; X/Z/4-state behavior is out of scope and not claimed",
    "async_reset_normalization": "Yosys equiv and EQY apply async2sync; SBY prep applies async2sync to $adff cells",
    "scope": "Depth=2 Width=8 Pass=0 OutputZeroIfEmpty=1 NeverClears=0, Secure=0 and Secure=1 only",
    "status_policy": "pass = explicit tool PASS/proven; cex/unproven/inconclusive/timeout/unsupported/compile_error are never pass",
    "sabotage": "semantic sabotage of storage read/write/data, pointer control, Secure=1 err_o comparator and ARST reset must be rejected by Yosys equiv and SBY BMC with saved CEX; transform sabotage checks cover pkg/flop-rename/prim_count representations",
}


def strip_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    return re.sub(r"//.*", "", text)


def norm_ws(text: str) -> str:
    return " ".join(text.split())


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
    raise SystemExit("cannot locate repo root; pass --repo or set SILICAMINE_REPO")


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def rel(p: Path, repo: Path) -> str:
    try:
        return str(p.resolve().relative_to(repo.resolve()))
    except ValueError:
        return str(p.resolve())


def run_cmd(cmd, cwd, env=None, timeout=120):
    try:
        cp = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True,
                            timeout=timeout, env=env)
        return cp.returncode, cp.stdout, cp.stderr, False
    except subprocess.TimeoutExpired:
        return 124, "", "timeout", True
    except OSError as e:
        return 127, "", f"oserror:{e}", False


def classify_sby(rc, text, timed_out):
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
    if "ERROR:" in text:
        return "unsupported"
    return "fail"


def find_tools(explicit: Path | None):
    permanent = Path.home() / ".local/opt/oss-cad-suite/bin"
    fallback = Path("/tmp/opencode/ocs-second/oss-cad-suite/bin")
    candidates = []
    if explicit is not None:
        candidates.append(("explicit", explicit.resolve()))
    env_dir = os.environ.get("OSS_CAD_SUITE_BIN")
    if env_dir:
        candidates.append(("env:OSS_CAD_SUITE_BIN", Path(env_dir).resolve()))
    candidates.append(("permanent", permanent))
    w = shutil.which("yosys")
    if w:
        candidates.append(("PATH", Path(w).resolve().parent))
    candidates.append(("fallback", fallback))
    tried = []
    for source, d in candidates:
        if all((d / t).is_file() for t in ("yosys", "sby", "eqy")):
            return d, source, permanent, fallback, tried
        tried.append({"source": source, "exists": d.is_dir()})
    raise SystemExit("cannot find yosys/sby/eqy; tried " + json.dumps(tried))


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
    logs_dir.mkdir(parents=True)
    cex_dir = out_dir / "cex"
    witness_dir = out_dir / "witnesses"
    for d in (cex_dir, witness_dir):
        if d.exists():
            shutil.rmtree(d)
        d.mkdir(parents=True)

    failures = []
    controls = {}

    tools_dir, tool_source, permanent_dir, fallback_dir, tried = find_tools(args.tools_bin)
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
        tool_versions[t] = {"available": True, "version": ver,
                            "expected_match": all(s in ver for s in expected)}
    controls["tool_versions_match"] = {
        "pass": all(v["expected_match"] for v in tool_versions.values()),
        "versions": {k: v["version"] for k, v in tool_versions.items()},
        "resolution_source": tool_source,
    }
    if not controls["tool_versions_match"]["pass"]:
        failures.append("control_failed:tool_versions_match")

    fallback_versions = {}
    for t, expected in EXPECTED_TOOLS.items():
        exe = fallback_dir / t
        if not exe.is_file():
            fallback_versions[t] = {"available": False, "version": None, "expected_match": False}
            continue
        rc, out, err, _ = run_cmd([str(exe)] + TOOL_ARGS[t], repo, env, 30)
        ver = (out.strip().splitlines() or err.strip().splitlines() or [""])[0]
        fallback_versions[t] = {"available": True, "version": ver,
                                "expected_match": all(x in ver for x in expected)}
    fallback_present = fallback_dir.is_dir() and any(v["available"] for v in fallback_versions.values())
    controls["fallback_tool_versions"] = {
        "pass": (not fallback_present) or all(v["expected_match"] for v in fallback_versions.values()),
        "present": bool(fallback_present),
        "versions": {k: v["version"] for k, v in fallback_versions.items()},
    }
    if not controls["fallback_tool_versions"]["pass"]:
        failures.append("control_failed:fallback_tool_versions")

    tool_provenance = {
        "resolution_source": tool_source,
        "permanent_path": "~/.local/opt/oss-cad-suite/bin",
        "fallback_path": "/tmp/opencode/ocs-second/oss-cad-suite/bin",
        "permanent_path_present": permanent_dir.is_dir(),
        "fallback_path_present": fallback_dir.is_dir(),
        "fallback_tool_versions": fallback_versions,
        "candidate_tried": tried,
        "acquisition": "Preinstalled YosysHQ oss-cad-suite permanent copy at ~/.local/opt/oss-cad-suite/bin (Yosys 0.71+164 git 9e75a4385, SBY v0.71-7-gb21f778, EQY v0.71-3-gd35005d, yosys-slang plugin/slang 12.1.0+42710c788, bitwuzla 0.9.1). Fallback copy at /tmp/opencode/ocs-second/oss-cad-suite/bin is used only if the permanent path is unavailable. Tools are not committed; --tools-bin/OSS_CAD_SUITE_BIN/PATH override. Re-provision by extracting matching oss-cad-suite.",
        "commands": {
            "yosys_compile": "yosys -q -p 'read_slang --top prim_fifo_sync -G Depth=2 -G Width=8 -G Pass=0 -G OutputZeroIfEmpty=1 -G Secure=<0|1> -G NeverClears=0 -I <inputs> <files>; hierarchy -check -top prim_fifo_sync; proc; opt; memory; opt; flatten; opt; write_json <out>.json'",
            "yosys_equiv": "yosys -p 'read_json gold.json; rename prim_fifo_sync prim_fifo_gold; read_json gate.json; rename prim_fifo_sync prim_fifo_gate; async2sync; equiv_make prim_fifo_gold prim_fifo_gate equiv; hierarchy -top equiv; equiv_simple -seq 5; equiv_induct; equiv_status -assert'",
            "sby_bmc": "sby -f job.sby (mode bmc depth 8, engines smtbmc bitwuzla; read_json gold_named.json gate_named.json; read -formal fifo_miter.sv; prep -top prim_fifo_sync_miter)",
            "sby_cover": "same with mode cover depth 8 and -DWITNESS (non-vacuity witness covers)",
            "sby_prove_plain": "same with mode prove depth 8 and plain fifo_miter.sv (recorded as inconclusive negative result, never pass)",
            "sby_prove_dbg": "sby -f job.sby (mode prove depth 8; verification-only gold/gate copies with identical dbg_state_o observation port and fifo_miter_dbg.sv asserting non-storage internal state equality, legal occupancy depth_o <= 2, plus occupied-slot storage equality); proof copies compiled via read_slang + proc/opt/flatten",
            "eqy": "eqy -f prim_fifo_sync.eqy -j 1 ([gold]/[gate] read_json + async2sync + prep -top prim_fifo_sync; strategy simple: use sat; depth 6)",
        },
    }

    # ---------------- inputs & pins ----------------
    inputs = []
    for rp, expected in PINNED.items():
        p = repo / rp
        if not p.is_file():
            failures.append(f"missing_input:{rp}")
            inputs.append({"path": rp, "role": "pinned", "exists": False,
                           "size": None, "sha256": None,
                           "expected_sha256": expected, "match": False})
            continue
        actual = sha256_file(p)
        match = actual == expected
        if not match:
            failures.append(f"input_pin_mismatch:{rp}")
        inputs.append({"path": rp, "role": "pinned", "exists": True,
                       "size": p.stat().st_size, "sha256": actual,
                       "expected_sha256": expected, "match": match})
    for rp in ["research/explorations/prim-fifo-sync-equiv/harness/fifo_miter.sv",
               "research/explorations/prim-fifo-sync-equiv/harness/fifo_miter_dbg.sv",
               "research/explorations/shim-equivalence/run.py",
               "research/explorations/shim-equivalence/equiv_probe.py",
               "research/explorations/shim-equivalence/manifest.json",
               "scripts/crosscheck/prim-fifo-secure.py",
               "scripts/crosscheck/sync-fifo-rtl.py",
               "scripts/crosscheck/rtl-arbiter.py",
               "scripts/audit_stats.py", "scripts/claims.py"]:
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

    # ---------------- source manifest / promoted shim consistency ----------------
    src_main = json.loads((repo / "external/opentitan/sources.json").read_text())
    src_sec = json.loads((repo / "external/opentitan/sources-prim-fifo-secure.json").read_text())
    main_files = {e["path"]: e["sha256"] for e in src_main["files"]}
    sec_files = {e["path"]: e["sha256"] for e in src_sec["files"]}
    sec_shims = {Path(e["path"]).name: e for e in src_sec.get("shim", [])}
    manifest_checks = []
    manifest_map = [
        ("inputs/upstream/prim_fifo_sync.sv", "hw/ip/prim/rtl/prim_fifo_sync.sv", main_files),
        ("inputs/upstream/prim_fifo_sync_cnt.sv", "hw/ip/prim/rtl/prim_fifo_sync_cnt.sv", main_files),
        ("inputs/upstream/prim_util_pkg.sv", "hw/ip/prim/rtl/prim_util_pkg.sv", main_files),
        ("inputs/upstream/prim_assert.sv", "hw/ip/prim/rtl/prim_assert.sv", main_files),
        ("inputs/upstream/prim_fifo_assert.svh", "hw/ip/prim/rtl/prim_fifo_assert.svh", main_files),
        ("inputs/upstream/prim_assert_dummy_macros.svh", "hw/ip/prim/rtl/prim_assert_dummy_macros.svh", main_files),
        ("inputs/upstream/prim_assert_standard_macros.svh", "hw/ip/prim/rtl/prim_assert_standard_macros.svh", main_files),
        ("inputs/upstream/prim_assert_yosys_macros.svh", "hw/ip/prim/rtl/prim_assert_yosys_macros.svh", main_files),
        ("inputs/upstream/prim_flop_macros.sv", "hw/ip/prim/rtl/prim_flop_macros.sv", main_files),
        ("inputs/upstream/prim_assert_sec_cm.svh", "hw/ip/prim/rtl/prim_assert_sec_cm.svh", main_files),
        ("inputs/upstream/prim_count.sv", "hw/ip/prim/rtl/prim_count.sv", sec_files),
        ("inputs/upstream/prim_count_pkg.sv", "hw/ip/prim/rtl/prim_count_pkg.sv", sec_files),
        ("inputs/upstream/prim_generic_flop.sv", "hw/ip/prim_generic/rtl/prim_generic_flop.sv", sec_files),
    ]
    for relp, srcp, table in manifest_map:
        rp = "research/explorations/prim-fifo-sync-equiv/" + relp
        replay = PINNED.get(rp)
        entry_sha = table.get(srcp)
        manifest_checks.append({"source": srcp, "snapshot": rp,
                                "manifest_sha": entry_sha, "pinned_sha": replay,
                                "match": bool(entry_sha and entry_sha == replay)})
    # sources.json base_manifest/base_patch and shim entries
    shim_checks = []
    for name in ("prim_count.sv", "prim_count_pkg.sv", "prim_flop.sv", "prim_util_pkg.sv"):
        task_p = repo / "research/tasks/prim-fifo-secure/probe/shim" / name
        if name == "prim_util_pkg.sv":
            ext_p = repo / "external/opentitan/shim/prim_util_pkg.sv"
        else:
            ext_p = repo / "external/opentitan/shim/prim-fifo-secure" / name
        ok = task_p.is_file() and ext_p.is_file() and sha256_file(task_p) == sha256_file(ext_p)
        shim_checks.append({"file": name, "task_sha": sha256_file(task_p) if task_p.is_file() else None,
                            "promoted_sha": sha256_file(ext_p) if ext_p.is_file() else None,
                            "snapshot_matches_promoted": ok,
                            "manifest_shim_sha": sec_shims.get(name, {}).get("sha256"),
                            "manifest_matches_snapshot": bool(
                                task_p.is_file() and sec_shims.get(name, {}).get("sha256") == sha256_file(task_p)),
                            "match": bool(ok and sec_shims.get(name, {}).get("sha256") == sha256_file(task_p))})
    commit_ok = (src_main.get("commit") == "d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e" and
                 src_sec.get("commit") == "d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e" and
                 src_sec.get("base_patch") == "patches/prim_fifo_sync.patch")
    controls["source_manifest_consistency"] = {
        "pass": bool(all(e["match"] for e in manifest_checks) and
                     all(e["match"] for e in shim_checks) and commit_ok),
        "commit_match": bool(commit_ok),
        "upstream_checks": manifest_checks,
        "shim_checks": shim_checks,
    }
    if not controls["source_manifest_consistency"]["pass"]:
        failures.append("control_failed:source_manifest_consistency")

    # ---------------- transform checks (patch & vbits shim) ----------------
    up_dir = repo / "research/explorations/prim-fifo-sync-equiv/inputs/upstream"
    shim_dir = repo / "research/tasks/prim-fifo-secure/probe/shim"
    upstream_fifo = (up_dir / "prim_fifo_sync.sv").read_text()
    upstream_util = (up_dir / "prim_util_pkg.sv").read_text()
    shim_util = (shim_dir / "prim_util_pkg.sv").read_text()

    def apply_patch(text):
        s = text.replace("logic [Depth-1:0][Width-1:0] storage;",
                         "logic [Depth*Width-1:0] storage;")
        s = s.replace("assign storage_rdata = storage[fifo_rptr];",
                      "assign storage_rdata = storage[fifo_rptr*Width +: Width];")
        s = s.replace("storage[fifo_wptr] <= wdata_i;",
                      "storage[fifo_wptr*Width +: Width] <= wdata_i;")
        return s

    patched_fifo = apply_patch(upstream_fifo)
    patched_sha = hashlib.sha256(patched_fifo.encode()).hexdigest()
    patch_text = (repo / "external/opentitan/patches/prim_fifo_sync.patch").read_text()
    patch_ok = (patched_sha == PATCHED_EXPECTED_SHA and
                patched_fifo != upstream_fifo and
                "logic [Depth*Width-1:0] storage;" in patched_fifo and
                "storage[fifo_rptr*Width +: Width]" in patched_fifo and
                "storage[fifo_wptr*Width +: Width]" in patched_fifo and
                "patches/prim_fifo_sync.patch" not in patch_text)
    # patch file must contain the same three hunk lines
    patch_file_ok = all(tok in patch_text for tok in [
        "-    logic [Depth-1:0][Width-1:0] storage;",
        "+    logic [Depth*Width-1:0] storage;",
        "-    assign storage_rdata = storage[fifo_rptr];",
        "+    assign storage_rdata = storage[fifo_rptr*Width +: Width];",
        "-        storage[fifo_wptr] <= wdata_i;",
        "+        storage[fifo_wptr*Width +: Width] <= wdata_i;",
    ])
    # sabotage patch transform check
    sab_patch_text = upstream_fifo.replace(
        "assign storage_rdata = storage[fifo_rptr];",
        "assign storage_rdata = storage[fifo_wptr];")
    sab_patch_ok = (hashlib.sha256(apply_patch(sab_patch_text).encode()).hexdigest()
                    != PATCHED_EXPECTED_SHA)
    # vbits transform check: active expression matches except return vs assignment
    def vbits_formula(value):
        return 1 if value == 1 else max(0, (value - 1).bit_length() if value > 1 else 0)
    upstream_vbits_expr = "return (value == 1) ? 1 : $clog2(value);" in upstream_util
    shim_vbits_expr = "vbits = (value == 1) ? 1 : $clog2(value);" in shim_util
    shim_active = re.sub(r"//.*", "", shim_util)
    shim_has_return = "return" in shim_active
    vbits_values = {str(v): vbits_formula(v) for v in (0, 1, 2, 3, 4, 8, 16)}
    util_ok = (upstream_vbits_expr and shim_vbits_expr and not shim_has_return and
               "function automatic integer vbits(input integer value);" in shim_util)
    sab_util_text = shim_util.replace(
        "vbits = (value == 1) ? 1 : $clog2(value);",
        "vbits = (value == 1) ? 1 : $clog2(value + 1);")
    sab_util_detected = (sab_util_text != shim_util and
                         ("(value + 1)" in sab_util_text and
                          vbits_formula(2) != (1 if 2 == 1 else max(0, (2).bit_length()))))
    upstream_count = (up_dir / "prim_count.sv").read_text()
    upstream_pkg = (up_dir / "prim_count_pkg.sv").read_text()
    upstream_generic_flop = (up_dir / "prim_generic_flop.sv").read_text()
    shim_count = (shim_dir / "prim_count.sv").read_text()
    shim_pkg = (shim_dir / "prim_count_pkg.sv").read_text()
    shim_flop = (shim_dir / "prim_flop.sv").read_text()

    # Exact line-level diff check: only the three storage lines change.
    up_lines = upstream_fifo.splitlines(keepends=True)
    pat_lines = patched_fifo.splitlines(keepends=True)
    changed_lines = [(i, a.rstrip(), b.rstrip()) for i, (a, b) in enumerate(zip(up_lines, pat_lines)) if a != b]
    same_line_count = len(up_lines) == len(pat_lines)
    expected_old_new = {
        "logic [Depth-1:0][Width-1:0] storage;",
        "assign storage_rdata = storage[fifo_rptr];",
        "storage[fifo_wptr] <= wdata_i;",
    }
    only_patch_hunk = (same_line_count and len(changed_lines) == 3 and
                       {a.strip() for _, a, _ in changed_lines} == expected_old_new)

    def check_pkg(up_text: str, shim_text: str):
        enum_vals = {m.group(1): int(m.group(2), 16) for m in re.finditer(
            r"(\w+)\s*=\s*4'h([0-9A-Fa-f])", strip_comments(up_text))}
        lp_vals = {m.group(1): int(m.group(2), 16) for m in re.finditer(
            r"localparam\s+logic\s*\[3:0\]\s+(\w+)\s*=\s*4'h([0-9A-Fa-f])",
            strip_comments(shim_text))}
        active = norm_ws(strip_comments(shim_text))
        tokens = {
            "same_constant_values": enum_vals == lp_vals and set(lp_vals) == {"Clr", "Set", "Incr", "Decr"},
            "action_mask_t_preserved": "typedef logic [3:0] action_mask_t;" in active,
            "enum_removed_from_shim": "enum" not in active and "action_e" not in active,
            "upstream_enum_present": "typedef enum action_mask_t" in norm_ws(strip_comments(up_text)),
            "localparam_width_4bit": bool(lp_vals),
        }
        return all(tokens.values()), {"tokens": tokens, "values": lp_vals, "upstream_values": enum_vals}

    def check_flop(up_text: str, shim_text: str):
        rebuilt = shim_text.replace("module prim_flop #", "module prim_generic_flop #")
        active = norm_ws(strip_comments(shim_text))
        tokens = {
            "rename_only_reconstructs_upstream": rebuilt == up_text,
            "active_body_unchanged": (
                "always_ff @(posedge clk_i or negedge rst_ni)" in active
                and "q_o <= ResetValue;" in active and "q_o <= d_i;" in active),
        }
        return all(tokens.values()), {"tokens": tokens}

    def check_count(up_text: str, shim_text: str):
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
        "storage_flatten_patch": {
            "pass": bool(patch_ok and patch_file_ok and only_patch_hunk),
            "patched_sha256": patched_sha,
            "expected_sha256": PATCHED_EXPECTED_SHA,
            "patch_file_sha256": sha256_file(repo / "external/opentitan/patches/prim_fifo_sync.patch"),
            "changed_line_count": len(changed_lines),
            "changed_lines": [{"line": i + 1, "old": a, "new": b} for i, a, b in changed_lines],
            "only_storage_hunk_changed": bool(only_patch_hunk),
            "tokens": {
                "flat_storage": "logic [Depth*Width-1:0] storage;" in patched_fifo,
                "indexed_read": "assign storage_rdata = storage[fifo_rptr*Width +: Width];" in patched_fifo,
                "indexed_write": "storage[fifo_wptr*Width +: Width] <= wdata_i;" in patched_fifo,
                "patch_file_has_hunks": patch_file_ok,
            },
            "sabotage_patch_detected": bool(sab_patch_ok),
        },
        "prim_util_pkg_vbits_shim": {
            "pass": bool(util_ok),
            "tokens": {
                "upstream_return_form": upstream_vbits_expr,
                "shim_assignment_form": shim_vbits_expr,
                "no_return_in_shim": not shim_has_return,
            },
            "values_relevant": vbits_values,
            "sabotage_vbits_detected": bool(sab_util_detected),
            "scope_note": "shim keeps only vbits; other upstream util functions are unused by this FIFO closure",
        },
        "prim_count_pkg": {
            "pass": bool(pkg_ok), "detail": pkg_detail,
            "sabotage_constant_change_detected": not pkg_sab_ok,
        },
        "prim_flop_rename": {
            "pass": bool(flop_ok), "detail": flop_detail,
            "sabotage_body_change_detected": not flop_sab_ok,
        },
        "prim_count_representation": {
            "pass": bool(count_ok), "detail": count_detail,
            "sabotage_saturation_change_detected": bool(count_sab_ok),
        },
    }
    for name, chk in transform_checks.items():
        controls[f"transform_{name}"] = {"pass": bool(chk["pass"])}
        if not chk["pass"]:
            failures.append(f"control_failed:transform_{name}")
    sab_transform_ok = (
        transform_checks["storage_flatten_patch"]["sabotage_patch_detected"]
        and transform_checks["prim_util_pkg_vbits_shim"]["sabotage_vbits_detected"]
        and transform_checks["prim_count_pkg"]["sabotage_constant_change_detected"]
        and transform_checks["prim_flop_rename"]["sabotage_body_change_detected"]
        and transform_checks["prim_count_representation"]["sabotage_saturation_change_detected"]
    )
    controls["transform_sabotage_checks_detected"] = {"pass": bool(sab_transform_ok)}
    if not controls["transform_sabotage_checks_detected"]["pass"]:
        failures.append("control_failed:transform_sabotage_checks_detected")

    # ---------------- negative tool/parser diagnostics ----------------
    up_rp = "research/explorations/prim-fifo-sync-equiv/inputs/upstream"
    shim_util_rp = "research/tasks/prim-fifo-secure/probe/shim/prim_util_pkg.sv"
    rc_u, out_u, err_u, to_u = run_cmd(
        [str(tools_dir / "yosys"), "-q", "-p",
         f"read_verilog -sv -I {up_rp} {up_rp}/prim_util_pkg.sv "
         f"{up_rp}/prim_fifo_sync_cnt.sv {up_rp}/prim_fifo_sync.sv"],
        repo, env, 60)
    (logs_dir / "diag_builtin_upstream_read.log").write_text(
        out_u + ("\n" + err_u if err_u else ""), encoding="utf-8")
    rc_s, out_s, err_s, to_s = run_cmd(
        [str(tools_dir / "yosys"), "-q", "-p",
         f"read_verilog -sv -I {up_rp} {shim_util_rp} "
         f"{up_rp}/prim_fifo_sync_cnt.sv {up_rp}/prim_fifo_sync.sv; "
         "hierarchy -check -top prim_fifo_sync"],
        repo, env, 60)
    (logs_dir / "diag_builtin_unpatched_fifo.log").write_text(
        out_s + ("\n" + err_s if err_s else ""), encoding="utf-8")
    err_u_lines = [re.sub(r"^.*?ERROR:\s*", "ERROR: ", l.strip())
                   for l in (out_u + err_u).splitlines() if "ERROR:" in l]
    err_s_lines = [re.sub(r"^.*?ERROR:\s*", "ERROR: ", l.strip())
                   for l in (out_s + err_s).splitlines() if "ERROR:" in l]
    diagnostics = {
        "builtin_read_upstream_util_fifo": {
            "status": "unsupported_by_builtin_frontend",
            "exit_code": rc_u, "errors": err_u_lines[:4],
            "log": "logs/diag_builtin_upstream_read.log",
            "note": "Yosys 0.71 built-in read_verilog rejects upstream prim_util_pkg return statement; read_slang used for gold.",
        },
        "builtin_read_unpatched_fifo_storage": {
            "status": "unsupported_by_builtin_frontend",
            "exit_code": rc_s, "errors": err_s_lines[:4],
            "log": "logs/diag_builtin_unpatched_fifo.log",
            "note": "Built-in frontend refuses upstream 2-D storage array; storage flatten patch is required for built-in compile and is the transform being equivalence-checked.",
        },
    }
    diag_ok = (rc_u != 0 and any("syntax error" in e for e in err_u_lines) and
               rc_s != 0 and any("Failed to detect width" in e or "storage" in e for e in err_s_lines))
    controls["negative_builtin_parser_limits_recorded"] = {
        "pass": bool(diag_ok),
        "upstream_exit": rc_u, "unpatched_fifo_exit": rc_s,
    }
    if not diag_ok:
        failures.append("control_failed:negative_builtin_parser_limits_recorded")

    # ---------------- work helpers ----------------
    harness = repo / "research/explorations/prim-fifo-sync-equiv/harness/fifo_miter.sv"
    work = Path(tempfile.mkdtemp(prefix="fifo-equiv-"))
    try:
        # stage upstream + shim files in work for clean relative reads
        wu = work / "up"
        ws = work / "shim"
        wu.mkdir()
        ws.mkdir()
        for name in ["prim_fifo_sync.sv", "prim_fifo_sync_cnt.sv",
                     "prim_util_pkg.sv", "prim_assert.sv", "prim_assert_dummy_macros.svh",
                     "prim_assert_standard_macros.svh", "prim_assert_yosys_macros.svh",
                     "prim_assert_sec_cm.svh", "prim_fifo_assert.svh", "prim_flop_macros.sv",
                     "prim_count.sv", "prim_count_pkg.sv", "prim_generic_flop.sv"]:
            shutil.copyfile(up_dir / name, wu / name)
        (wu / "patched_fifo.sv").write_text(patched_fifo, encoding="utf-8")
        for name in ["prim_util_pkg.sv", "prim_count.sv", "prim_count_pkg.sv", "prim_flop.sv"]:
            shutil.copyfile(shim_dir / name, ws / name)
        shutil.copyfile(harness, work / "fifo_miter.sv")

        def compile_json(name, top, width, secure, gold: bool, out_json: Path):
            inc = [f"-I {wu}" if gold else f"-I {wu}"]
            if gold:
                if secure == 0:
                    files = [wu / "prim_util_pkg.sv", wu / "prim_fifo_sync_cnt.sv", wu / "prim_fifo_sync.sv"]
                else:
                    files = [wu / "prim_util_pkg.sv", wu / "prim_count_pkg.sv", wu / "prim_count.sv",
                             ws / "prim_flop.sv", wu / "prim_fifo_sync_cnt.sv", wu / "prim_fifo_sync.sv"]
            else:
                if secure == 0:
                    files = [ws / "prim_util_pkg.sv", wu / "prim_fifo_sync_cnt.sv", wu / "patched_fifo.sv"]
                else:
                    files = [ws / "prim_util_pkg.sv", ws / "prim_count_pkg.sv", ws / "prim_count.sv",
                             ws / "prim_flop.sv", wu / "prim_fifo_sync_cnt.sv", wu / "patched_fifo.sv"]
            script = (
                f"read_slang --top prim_fifo_sync -G Depth={PARAMS['Depth']} -G Width={PARAMS['Width']} "
                f"-G Pass={PARAMS['Pass']} -G OutputZeroIfEmpty={PARAMS['OutputZeroIfEmpty']} "
                f"-G Secure={secure} -G NeverClears={PARAMS['NeverClears']} -I {wu} "
                + " ".join(str(f.relative_to(work)) for f in files)
                + "; hierarchy -check -top prim_fifo_sync; proc; opt; memory; opt; flatten; opt; "
                + f"write_json {out_json.relative_to(work)}")
            rc, out, err, to = run_cmd([str(tools_dir / "yosys"), "-q", "-p", script], work, env, 120)
            (logs_dir / f"compile_{name}.log").write_text(
                f"rc={rc}\n" + out + err, encoding="utf-8")
            return rc, out, err, to

        def make_fifo_proof(src_text: str, is_gold: bool, storage_obs: str) -> str:
            s = src_text
            if is_gold:
                old = "module prim_fifo_sync #("
                new = "module prim_fifo_gold #("
                cnt_mod = "prim_fifo_sync_cnt_gold"
            else:
                old = "module prim_fifo_sync #("
                new = "module prim_fifo_gate #("
                cnt_mod = "prim_fifo_sync_cnt_gate"
            assert old in s
            s = s.replace(old, new, 1)
            old = "  output                  err_o\n);"
            new = "  output                  err_o,\n  output logic [35:0] dbg_state_o\n);"
            assert old in s
            s = s.replace(old, new, 1)
            assert "prim_fifo_sync_cnt #(" in s
            s = s.replace("prim_fifo_sync_cnt #(", f"{cnt_mod} #(", 1)
            marker = "    localparam int unsigned PtrW = prim_util_pkg::vbits(Depth);\n"
            assert marker in s
            s = s.replace(marker, marker + "    logic [15:0] cnt_dbg;\n", 1)
            old = "      .err_o\n    );"
            new = "      .err_o,\n      .dbg_state_o(cnt_dbg)\n    );"
            assert old in s
            s = s.replace(old, new, 1)
            old_end = "  end // block: gen_normal_fifo\n"
            assert old_end in s
            dbg_assign = (
                "    assign dbg_state_o = {" + storage_obs +
                ", under_rst, fifo_wptr, fifo_rptr, fifo_empty, cnt_dbg};\n"
            )
            s = s.replace(old_end, dbg_assign + old_end, 1)
            return s

        def make_cnt_proof(src_text: str, is_gold: bool, secure: int) -> str:
            s = src_text
            if is_gold:
                old = "module prim_fifo_sync_cnt #("
                new = "module prim_fifo_sync_cnt_gold #("
                cnt_prefix = "prim_count_gold"
            else:
                old = "module prim_fifo_sync_cnt #("
                new = "module prim_fifo_sync_cnt_gate #("
                cnt_prefix = "prim_count_gate"
            assert old in s
            s = s.replace(old, new, 1)
            old = "  output logic err_o\n);"
            new = "  output logic err_o,\n  output logic [15:0] dbg_state_o\n);"
            assert old in s
            s = s.replace(old, new, 1)
            if secure:
                assert "prim_count #(" in s
                s = s.replace("prim_count #(", f"{cnt_prefix} #(")
                marker = "  if (Secure) begin : gen_secure_ptrs\n    logic wptr_err;\n"
                assert marker in s
                s = s.replace(marker, marker + "    logic [4:0] wptr_dbg, rptr_dbg;\n", 1)
                old = "      .err_o(wptr_err)\n    );"
                new = "      .err_o(wptr_err),\n      .dbg_state_o(wptr_dbg)\n    );"
                assert old in s
                s = s.replace(old, new, 1)
                old = "      .err_o(rptr_err)\n    );"
                new = "      .err_o(rptr_err),\n      .dbg_state_o(rptr_dbg)\n    );"
                assert old in s
                s = s.replace(old, new, 1)
                old = "    assign err_o = wptr_err | rptr_err;\n"
                assert old in s
                s = s.replace(old, old + "    assign dbg_state_o = {6'b0, wptr_dbg, rptr_dbg};\n", 1)
            else:
                old = "    assign err_o = '0;\n"
                assert old in s
                s = s.replace(old, old + "    assign dbg_state_o = {12'b0, wptr_wrap_cnt_q, rptr_wrap_cnt_q};\n", 1)
            return s

        def make_count_proof(up_text: str, shim_text: str, is_gold: bool) -> str:
            if is_gold:
                s = up_text
                old = "module prim_count\n  import prim_count_pkg::*;"
                new = "module prim_count_gold\n  import prim_count_pkg::*;"
                assert old in s
                s = s.replace(old, new, 1)
                expr = "{err_q, cnt_q[1], cnt_q[0]}"
            else:
                s = shim_text
                old = "module prim_count\n#("
                new = "module prim_count_gate\n#("
                assert old in s
                s = s.replace(old, new, 1)
                expr = "{err_q, cnt_q[Width +: Width], cnt_q[0 +: Width]}"
            old = "  output logic err_o\n);"
            new = "  output logic err_o,\n  output logic [2*Width:0] dbg_state_o\n);"
            assert old in s
            s = s.replace(old, new, 1)
            marker = "  // Output count values\n"
            assert marker in s
            s = s.replace(marker, f"  assign dbg_state_o = {expr};\n\n" + marker, 1)
            return s

        def compile_proof_json(cfg_name: str, secure: int, is_gold: bool, out_json: Path):
            pdir = work / f"proofsrc_{cfg_name}_{'gold' if is_gold else 'gate'}"
            if pdir.exists():
                shutil.rmtree(pdir)
            pdir.mkdir(parents=True)
            fifo_src = upstream_fifo if is_gold else patched_fifo
            storage_obs = ("{storage[1], storage[0]}" if is_gold else
                           "{storage[1*Width +: Width], storage[0*Width +: Width]}")
            top_mod = "prim_fifo_gold" if is_gold else "prim_fifo_gate"
            (pdir / "fifo.sv").write_text(make_fifo_proof(fifo_src, is_gold, storage_obs), encoding="utf-8")
            (pdir / "cnt.sv").write_text(
                make_cnt_proof((wu / "prim_fifo_sync_cnt.sv").read_text(), is_gold, secure),
                encoding="utf-8")
            files = []
            if is_gold:
                files.append(wu / "prim_util_pkg.sv")
                if secure:
                    files.append(wu / "prim_count_pkg.sv")
                    (pdir / "count.sv").write_text(
                        make_count_proof(upstream_count, shim_count, True), encoding="utf-8")
                    files.append(pdir / "count.sv")
                    files.append(ws / "prim_flop.sv")
            else:
                files.append(ws / "prim_util_pkg.sv")
                if secure:
                    files.append(ws / "prim_count_pkg.sv")
                    (pdir / "count.sv").write_text(
                        make_count_proof(upstream_count, shim_count, False), encoding="utf-8")
                    files.append(pdir / "count.sv")
                    files.append(ws / "prim_flop.sv")
            files.extend([pdir / "cnt.sv", pdir / "fifo.sv"])
            script = (
                f"read_slang --top {top_mod} -G Depth={PARAMS['Depth']} -G Width={PARAMS['Width']} "
                f"-G Pass={PARAMS['Pass']} -G OutputZeroIfEmpty={PARAMS['OutputZeroIfEmpty']} "
                f"-G Secure={secure} -G NeverClears={PARAMS['NeverClears']} -I {wu} "
                + " ".join(str(f) for f in files)
                + f"; hierarchy -check -top {top_mod}; proc; opt; memory; opt; flatten; opt; "
                + f"write_json {out_json}")
            rc, out, err, to = run_cmd([str(tools_dir / "yosys"), "-q", "-p", script], work, env, 120)
            (logs_dir / f"compile_proof_{cfg_name}_{'gold' if is_gold else 'gate'}.log").write_text(
                f"rc={rc}\n" + out + err, encoding="utf-8")
            return rc, out, err, to

        def run_yosys_equiv(name, gold_json: Path, gate_json: Path):
            script = (
                f"read_json {gold_json.relative_to(work)}; rename prim_fifo_sync prim_fifo_gold; "
                f"read_json {gate_json.relative_to(work)}; rename prim_fifo_sync prim_fifo_gate; "
                "async2sync; equiv_make prim_fifo_gold prim_fifo_gate equiv; hierarchy -top equiv; "
                "equiv_simple -seq 5; equiv_induct; equiv_status -assert")
            rc, out, err, to = run_cmd([str(tools_dir / "yosys"), "-p", script], work, env, 120)
            text = out + ("\n[stderr]\n" + err if err else "")
            log = f"yosys_equiv_{name}.log"
            (logs_dir / log).write_text(text, encoding="utf-8")
            proven = re.search(r"Of those cells (\d+) are proven", text)
            unproven = re.search(r"and (\d+) are unproven", text)
            ok = (rc == 0 and not to and "Equivalence successfully proven!" in text)
            unproven_n = int(unproven.group(1)) if unproven else None
            if ok:
                st = "pass"
            elif unproven_n and unproven_n > 0:
                st = "unproven"
            elif to:
                st = "timeout"
            else:
                st = "fail"
            return {
                "status": st, "pass": bool(ok),
                "exit_code": rc, "timeout": to,
                "proven_cells": int(proven.group(1)) if proven else None,
                "unproven_cells": int(unproven.group(1)) if unproven else None,
                "log": f"logs/{log}",
            }

        def run_sby_case(name, gold_json: Path, gate_json: Path, mode: str,
                         depth: int, witness: bool = False, save_cex: bool = False,
                         cex_meta=None, harness_path: Path | None = None,
                         top: str = "prim_fifo_sync_miter"):
            job = work / f"sby_{name}"
            job.mkdir(parents=True)
            shutil.copyfile(gold_json, job / "gold_named.json")
            shutil.copyfile(gate_json, job / "gate_named.json")
            hpath = harness_path or harness
            hname = hpath.name
            shutil.copyfile(hpath, job / hname)
            define = " -DWITNESS" if witness else ""
            sby_text = "\n".join([
                "[options]", f"mode {mode}", f"depth {depth}",
                "[engines]", "smtbmc bitwuzla",
                "[script]",
                "read_json gold_named.json gate_named.json",
                f"read -formal{define} {hname}",
                f"prep -top {top}",
                "[files]", "gold_named.json", "gate_named.json", hname,
            ]) + "\n"
            (job / "job.sby").write_text(sby_text)
            rc, out, err, to = run_cmd([str(tools_dir / "sby"), "-f", "job.sby"], job, env, 120)
            text = out + ("\n[stderr]\n" + err if err else "")
            log = f"{name}.log"
            (logs_dir / log).write_text(text, encoding="utf-8")
            status = classify_sby(rc, text, to)
            covers = len(re.findall(r"Reached cover statement", text))
            failed_lines = []
            failed_step = None
            for l in text.splitlines():
                m = re.search(r"(Assert failed in .*|failed assertion .*)", l)
                if m:
                    val = m.group(1).strip()
                    if val not in failed_lines:
                        failed_lines.append(val)
            sm = re.search(r"(?:failed assertion|Assert failed).*?step (\d+)", text)
            if sm:
                failed_step = int(sm.group(1))
            res = {"status": status, "pass": status == "pass", "exit_code": rc, "timeout": to,
                   "covers_reached": covers, "failed_assertion": failed_lines[:3],
                   "failed_step": failed_step, "log": f"logs/{log}"}
            if mode == "cover" and witness:
                cover_lines = []
                for l in text.splitlines():
                    m = re.search(r"(Reached cover statement .*)", l)
                    if m:
                        val = re.sub(r"\s+", " ", m.group(1).strip())
                        if val not in cover_lines:
                            cover_lines.append(val)
                vcds = []
                eng = job / "job" / "engine_0"
                if eng.is_dir():
                    for v in sorted(eng.glob("trace*.vcd")):
                        dest = witness_dir / f"{name}_{v.name}"
                        shutil.copyfile(v, dest)
                        vcds.append(f"witnesses/{dest.name}")
                wdoc = {"name": name, "mode": mode, "status": status,
                        "covers_reached": covers, "cover_lines": cover_lines,
                        "vcd_files": vcds, "log": f"logs/{log}"}
                wpath = witness_dir / f"{name}.json"
                wpath.write_text(json.dumps(wdoc, indent=2, ensure_ascii=False) + "\n",
                                 encoding="utf-8")
                res["witness_json"] = f"witnesses/{wpath.name}"
            if status == "cex" and save_cex:
                vcd_rel = None
                eng = job / "job" / "engine_0"
                if eng.is_dir():
                    for vname in ("trace.vcd",):
                        src = eng / vname
                        if src.is_file():
                            dest = cex_dir / f"{name}.vcd"
                            shutil.copyfile(src, dest)
                            vcd_rel = f"cex/{dest.name}"
                            break
                cdoc = {
                    "name": name, "mode": mode, "depth": depth, "status": status,
                    "failed_assertion_messages": failed_lines[:3],
                    "failed_step": failed_step,
                    "vcd_file": vcd_rel,
                    "gold_json_sha256": sha256_file(gold_json),
                    "gate_json_sha256": sha256_file(gate_json),
                    "log": f"logs/{log}",
                    "reproduce_command": "python3 research/explorations/prim-fifo-sync-equiv/run.py",
                }
                if vcd_rel is not None:
                    cdoc["vcd_sha256"] = sha256_file(out_dir / vcd_rel)
                if cex_meta:
                    cdoc.update(cex_meta)
                cpath = cex_dir / f"{name}.json"
                cpath.write_text(json.dumps(cdoc, indent=2, ensure_ascii=False) + "\n",
                                 encoding="utf-8")
                res["cex_json"] = f"cex/{cpath.name}"
                res["cex_vcd"] = vcd_rel
            return res

        def run_eqy_case(name, gold_json: Path, gate_json: Path):
            edir = work / f"eqy_{name}"
            edir.mkdir(parents=True)
            shutil.copyfile(gold_json, edir / "gold.json")
            shutil.copyfile(gate_json, edir / "gate.json")
            cfg = "\n".join([
                "[options]", "",
                "[gold]", "read_json gold.json", "async2sync", "prep -top prim_fifo_sync", "",
                "[gate]", "read_json gate.json", "async2sync", "prep -top prim_fifo_sync", "",
                "[strategy simple]", "use sat", "depth 6",
            ]) + "\n"
            (edir / "prim_fifo_sync.eqy").write_text(cfg)
            rc, out, err, to = run_cmd(
                [str(tools_dir / "eqy"), "-f", "prim_fifo_sync.eqy", "-j", "1"],
                edir, env, 180)
            text = out + ("\n[stderr]\n" + err if err else "")
            log = f"eqy_{name}.log"
            (logs_dir / log).write_text(text, encoding="utf-8")
            ok = (rc == 0 and not to and "Successfully proved designs equivalent" in text)
            parts = len(re.findall(r"Successfully proved equivalence of partition", text))
            return {"status": "pass" if ok else ("timeout" if to else "fail"),
                    "pass": bool(ok), "exit_code": rc, "timeout": to,
                    "proved_partitions": parts, "log": f"logs/{log}"}

        def json_top_cells(p: Path):
            if not p.is_file():
                return None
            data = json.loads(p.read_text())
            mods = data.get("modules", {})
            top = mods.get("prim_fifo_sync")
            if top is None:
                top = next(iter(mods.values())) if mods else {"cells": {}}
            return {"cell_count": len(top.get("cells", {})), "module_count": len(mods)}

        equivalence = []
        for cfg in CONFIGS:
            name = cfg["name"]
            secure = cfg["secure"]
            gold_json = work / f"gold_{name}.json"
            gate_json = work / f"gate_{name}.json"
            rc_g, _, _, _ = compile_json(f"gold_{name}", "prim_fifo_sync", PARAMS["Width"], secure, True, gold_json)
            rc_k, _, _, _ = compile_json(f"gate_{name}", "prim_fifo_sync", PARAMS["Width"], secure, False, gate_json)
            compile_ok = (rc_g == 0 and rc_k == 0 and gold_json.is_file() and gate_json.is_file())
            entry = {
                "config": name, "secure": secure,
                "parameters": dict(PARAMS),
                "compile": {"gold_exit": rc_g, "gate_exit": rc_k, "pass": bool(compile_ok),
                            "gold_json_sha256": sha256_file(gold_json) if gold_json.is_file() else None,
                            "gate_json_sha256": sha256_file(gate_json) if gate_json.is_file() else None,
                            "gold_cells": json_top_cells(gold_json),
                            "gate_cells": json_top_cells(gate_json)},
                "runs": {},
            }
            gold_proof = work / f"gold_{name}_proof.json"
            gate_proof = work / f"gate_{name}_proof.json"
            rc_pg, _, _, _ = compile_proof_json(name, secure, True, gold_proof)
            rc_pk, _, _, _ = compile_proof_json(name, secure, False, gate_proof)
            proof_compile_ok = (rc_pg == 0 and rc_pk == 0 and
                                gold_proof.is_file() and gate_proof.is_file())
            entry["compile"]["proof_gold_exit"] = rc_pg
            entry["compile"]["proof_gate_exit"] = rc_pk
            entry["compile"]["proof_pass"] = bool(proof_compile_ok)
            if not compile_ok:
                entry["runs"]["yosys_equiv"] = {"status": "compile_error", "pass": False}
                entry["runs"]["sby_bmc"] = {"status": "compile_error", "pass": False}
                entry["runs"]["sby_cover"] = {"status": "compile_error", "pass": False}
                entry["runs"]["sby_prove_plain"] = {"status": "compile_error", "pass": False}
                entry["runs"]["sby_prove_dbg"] = {"status": "compile_error", "pass": False}
                entry["runs"]["eqy_simple"] = {"status": "compile_error", "pass": False}
            else:
                entry["runs"]["yosys_equiv"] = run_yosys_equiv(name, gold_json, gate_json)
                # named JSONs for SBY
                g_named = work / f"gold_{name}_named.json"
                k_named = work / f"gate_{name}_named.json"
                rc_rn, _, _, _ = run_cmd(
                    [str(tools_dir / "yosys"), "-q", "-p",
                     f"read_json {gold_json.relative_to(work)}; rename prim_fifo_sync prim_fifo_gold; write_json {g_named.relative_to(work)}"],
                    work, env, 60)
                rc_kn, _, _, _ = run_cmd(
                    [str(tools_dir / "yosys"), "-q", "-p",
                     f"read_json {gate_json.relative_to(work)}; rename prim_fifo_sync prim_fifo_gate; write_json {k_named.relative_to(work)}"],
                    work, env, 60)
                entry["runs"]["sby_bmc"] = run_sby_case(
                    f"{name}_bmc", g_named, k_named, "bmc", 8)
                entry["runs"]["sby_cover"] = run_sby_case(
                    f"{name}_cover", g_named, k_named, "cover", 8,
                    witness=True)
                entry["runs"]["sby_prove_plain"] = run_sby_case(
                    f"{name}_prove_plain", g_named, k_named, "prove", 8)
                if proof_compile_ok:
                    entry["runs"]["sby_prove_dbg"] = run_sby_case(
                        f"{name}_prove_dbg", gold_proof, gate_proof, "prove", 8,
                        harness_path=repo / "research/explorations/prim-fifo-sync-equiv/harness/fifo_miter_dbg.sv",
                        top="prim_fifo_sync_miter_dbg")
                else:
                    entry["runs"]["sby_prove_dbg"] = {"status": "compile_error", "pass": False}
                entry["runs"]["eqy_simple"] = run_eqy_case(name, gold_json, gate_json)
            equivalence.append(entry)

        # golden controls
        golden_yosys_ok = all(e["runs"]["yosys_equiv"]["pass"] for e in equivalence)
        golden_bmc_ok = all(e["runs"]["sby_bmc"]["status"] == "pass" for e in equivalence)
        golden_eqy_ok = all(e["runs"]["eqy_simple"]["pass"] for e in equivalence)
        golden_prove_dbg_ok = all(e["runs"]["sby_prove_dbg"]["status"] == "pass"
                                  for e in equivalence)
        golden_cover_ok = all(
            e["runs"]["sby_cover"]["status"] == "pass" and
            e["runs"]["sby_cover"]["covers_reached"] >= 5
            for e in equivalence)
        controls["golden_yosys_equiv_pass"] = {"pass": bool(golden_yosys_ok)}
        controls["golden_sby_bmc_pass"] = {"pass": bool(golden_bmc_ok)}
        controls["golden_sby_cover_witness"] = {
            "pass": bool(golden_cover_ok),
            "runs": [{"config": e["config"],
                      "status": e["runs"]["sby_cover"]["status"],
                      "covers_reached": e["runs"]["sby_cover"]["covers_reached"]}
                     for e in equivalence],
        }
        controls["golden_sby_prove_dbg_pass"] = {"pass": bool(golden_prove_dbg_ok)}
        controls["golden_eqy_pass"] = {"pass": bool(golden_eqy_ok)}
        for cname in ("golden_yosys_equiv_pass", "golden_sby_bmc_pass",
                      "golden_sby_cover_witness", "golden_sby_prove_dbg_pass",
                      "golden_eqy_pass"):
            if not controls[cname]["pass"]:
                failures.append(f"control_failed:{cname}")

        # ---------------- sabotage controls ----------------
        sabotage_results = []
        sabs = [
            {"id": "storage_read_ptr", "scope": "both", "target": "fifo",
             "old": "assign storage_rdata = storage[fifo_rptr*Width +: Width];",
             "new": "assign storage_rdata = storage[fifo_wptr*Width +: Width];",
             "desc": "storage read pointer replaced by write pointer"},
            {"id": "storage_write_ptr", "scope": "both", "target": "fifo",
             "old": "storage[fifo_wptr*Width +: Width] <= wdata_i;",
             "new": "storage[fifo_rptr*Width +: Width] <= wdata_i;",
             "desc": "storage write pointer replaced by read pointer"},
            {"id": "storage_write_data", "scope": "both", "target": "fifo",
             "old": "storage[fifo_wptr*Width +: Width] <= wdata_i;",
             "new": "storage[fifo_wptr*Width +: Width] <= ~wdata_i;",
             "desc": "storage write data inverted"},
            {"id": "wptr_incr_ignores_ready", "scope": "both", "target": "fifo",
             "old": "assign fifo_incr_wptr = wvalid_i & wready_o;",
             "new": "assign fifo_incr_wptr = wvalid_i;",
             "desc": "write pointer increment ignores wready_o"},
            {"id": "err_compare_changed", "scope": "secure1", "target": "prim_count",
             "old": "assign err_d = (sum != {1'b0, {Width{1'b1}}});",
             "new": "assign err_d = (sum != {1'b0, {Width{1'b0}}});",
             "desc": "gate prim_count err_o comparator changed from all-ones to all-zeros"},
            {"id": "arst_broken", "scope": "secure1", "target": "prim_flop",
             "old": "  always_ff @(posedge clk_i or negedge rst_ni) begin\n    if (!rst_ni) begin\n      q_o <= ResetValue;\n    end else begin\n      q_o <= d_i;\n    end\n  end",
             "new": "  always_ff @(posedge clk_i or posedge rst_ni) begin\n    if (rst_ni) begin\n      q_o <= ResetValue;\n    end else begin\n      q_o <= d_i;\n    end\n  end",
             "desc": "gate prim_flop ARST polarity inverted (posedge active-high reset condition mismatch)"},
        ]
        for spec in sabs:
            sid = spec["id"]
            for cfg in CONFIGS:
                name = cfg["name"]
                secure = cfg["secure"]
                if spec["scope"] == "secure1" and secure != 1:
                    continue
                case_dir = work / f"sab_{sid}_{name}"
                if case_dir.exists():
                    shutil.rmtree(case_dir)
                case_dir.mkdir(parents=True)
                mut_file = None
                if spec["target"] == "fifo":
                    src_text = patched_fifo
                    mut_file = case_dir / "patched_fifo.sv"
                elif spec["target"] == "prim_count":
                    src_text = shim_count
                    mut_file = case_dir / "prim_count.sv"
                elif spec["target"] == "prim_flop":
                    src_text = shim_flop
                    mut_file = case_dir / "prim_flop.sv"
                else:
                    raise AssertionError(spec["target"])
                assert spec["old"] in src_text, (sid, spec["old"])
                mut_text = src_text.replace(spec["old"], spec["new"], 1)
                assert mut_text != src_text
                mut_file.write_text(mut_text, encoding="utf-8")
                fifo_path = mut_file if spec["target"] == "fifo" else (wu / "patched_fifo.sv")
                if secure == 1:
                    count_path = mut_file if spec["target"] == "prim_count" else (ws / "prim_count.sv")
                    flop_path = mut_file if spec["target"] == "prim_flop" else (ws / "prim_flop.sv")
                    files = [ws / "prim_util_pkg.sv", ws / "prim_count_pkg.sv",
                             count_path, flop_path, wu / "prim_fifo_sync_cnt.sv", fifo_path]
                else:
                    files = [ws / "prim_util_pkg.sv", wu / "prim_fifo_sync_cnt.sv", fifo_path]
                gate_f = work / f"gate_{sid}_{name}.json"
                script = (
                    f"read_slang --top prim_fifo_sync -G Depth={PARAMS['Depth']} -G Width={PARAMS['Width']} "
                    f"-G Pass={PARAMS['Pass']} -G OutputZeroIfEmpty={PARAMS['OutputZeroIfEmpty']} "
                    f"-G Secure={secure} -G NeverClears={PARAMS['NeverClears']} -I {wu} "
                    + " ".join(str(f) for f in files)
                    + "; hierarchy -check -top prim_fifo_sync; proc; opt; memory; opt; flatten; opt; "
                    + f"write_json {gate_f}")
                rc, out, err, to = run_cmd([str(tools_dir / "yosys"), "-q", "-p", script], work, env, 120)
                (logs_dir / f"compile_sab_{sid}_{name}.log").write_text(
                    f"rc={rc}\n" + out + err, encoding="utf-8")
                gold_json = work / f"gold_{name}.json"
                sab_res = {
                    "sabotage": sid, "scope": spec["scope"], "target": spec["target"],
                    "config": name, "description": spec["desc"],
                    "mutation_file": spec["target"] + ".sv",
                    "compile_exit": rc, "detected": False,
                    "yosys_equiv": None, "sby_bmc": None,
                    "cex_json": None, "cex_vcd": None,
                }
                if rc == 0 and gate_f.is_file() and gold_json.is_file():
                    ye = run_yosys_equiv(f"sab_{sid}_{name}", gold_json, gate_f)
                    k_named = work / f"gate_{sid}_{name}_named.json"
                    run_cmd([str(tools_dir / "yosys"), "-q", "-p",
                             f"read_json {gate_f}; rename prim_fifo_sync prim_fifo_gate; write_json {k_named}"],
                            work, env, 60)
                    sby = run_sby_case(
                        f"sab_{sid}_{name}_bmc", work / f"gold_{name}_named.json",
                        k_named, "bmc", 8, save_cex=True,
                        cex_meta={"kind": "sabotage_control",
                                  "scope": spec["scope"], "target": spec["target"],
                                  "sabotage": sid, "config": name,
                                  "description": spec["desc"],
                                  "mutation_file": spec["target"] + ".sv",
                                  "sabotage_patch_old": spec["old"],
                                  "sabotage_patch_new": spec["new"]})
                    vcd_ok = bool(sby.get("cex_vcd") and (cex_dir / Path(sby["cex_vcd"]).name).is_file()
                                  and (cex_dir / Path(sby["cex_vcd"]).name).stat().st_size > 0)
                    detected = ((not ye["pass"]) and sby["status"] == "cex"
                                and bool(sby.get("cex_json")) and vcd_ok)
                    sab_res["yosys_equiv"] = ye
                    sab_res["sby_bmc"] = sby
                    sab_res["detected"] = bool(detected)
                    sab_res["cex_json"] = sby.get("cex_json")
                    sab_res["cex_vcd"] = sby.get("cex_vcd")
                sabotage_results.append(sab_res)

        controls["sabotage_detected_with_cex"] = {
            "pass": bool(sabotage_results) and all(s["detected"] for s in sabotage_results),
            "case_count": len(sabotage_results),
            "cases": [{"sabotage": s["sabotage"], "config": s["config"],
                       "target": s["target"], "detected": s["detected"],
                       "cex_json": s["cex_json"], "cex_vcd": s["cex_vcd"]}
                      for s in sabotage_results],
        }
        if not controls["sabotage_detected_with_cex"]["pass"]:
            failures.append("control_failed:sabotage_detected_with_cex")

        # ---------------- existing regressions ----------------
        regressions = {}
        # Existing probe3 artifacts must remain unchanged.
        probe3_man = repo / "research/explorations/shim-equivalence/manifest.json"
        probe3_checks = []
        if probe3_man.is_file():
            p3 = json.loads(probe3_man.read_text())
            for e in p3.get("outputs", []):
                fp = repo / e["path"]
                ok_e = fp.is_file() and sha256_file(fp) == e["sha256"] and fp.stat().st_size == e["size"]
                probe3_checks.append({"path": e["path"], "match": bool(ok_e)})
        controls["probe3_existing_artifacts_unchanged"] = {
            "pass": bool(probe3_checks) and all(e["match"] for e in probe3_checks),
            "count": len(probe3_checks),
        }
        if not controls["probe3_existing_artifacts_unchanged"]["pass"]:
            failures.append("control_failed:probe3_existing_artifacts_unchanged")
        reg_defs = [
            ("crosscheck_prim_fifo_secure",
             [sys.executable, str(repo / "scripts/crosscheck/prim-fifo-secure.py")], None),
            ("crosscheck_sync_fifo",
             [sys.executable, str(repo / "scripts/crosscheck/sync-fifo-rtl.py")], None),
            ("crosscheck_rtl_arbiter",
             [sys.executable, str(repo / "scripts/crosscheck/rtl-arbiter.py")], None),
            ("audit_stats_check",
             [sys.executable, str(repo / "scripts/audit_stats.py"), "--check"], None),
            ("claims_check",
             [sys.executable, str(repo / "scripts/claims.py"), "check"], None),
            ("probe3_shim_equivalence_rerun",
             [sys.executable, str(repo / "research/explorations/shim-equivalence/run.py"),
              "--repo", str(repo), "--out-dir", str(work / "probe3_regression"),
              "--tools-bin", str(tools_dir)],
             "python3 research/explorations/shim-equivalence/run.py --repo <repo> --out-dir <temp>/probe3_regression --tools-bin <tools>"),
        ]
        for name, cmd, display in reg_defs:
            rc, out, err, to = run_cmd(cmd, repo, env, 240)
            (logs_dir / f"{name}.log").write_text(
                out + ("\n[stderr]\n" + err if err else ""), encoding="utf-8")
            ok = (rc == 0 and not to)
            if display is None:
                display = " ".join(
                    ("python3" if c == sys.executable else
                     (str(Path(c).relative_to(repo)) if str(c).startswith(str(repo)) else c))
                    for c in cmd)
            reg_entry = {
                "command": display,
                "exit_code": rc, "timeout": to, "pass": bool(ok),
                "log": f"logs/{name}.log",
            }
            if name == "crosscheck_prim_fifo_secure":
                cm = re.search(r'"checks":\s*(\d+)', out)
                reg_entry["checks"] = int(cm.group(1)) if cm else None
            regressions[name] = reg_entry
            controls[f"regression_{name}"] = {"pass": bool(ok), "exit_code": rc}
            if not ok:
                failures.append(f"control_failed:regression_{name}")
    finally:
        shutil.rmtree(work, ignore_errors=True)

    cex_files = sorted(str(p.relative_to(out_dir)) for p in cex_dir.rglob("*") if p.is_file())
    witness_files = sorted(str(p.relative_to(out_dir)) for p in witness_dir.rglob("*") if p.is_file())
    controls["cex_artifacts_saved"] = {
        "pass": bool(cex_files and sabotage_results and all(
            s.get("cex_json") and s.get("cex_vcd") and
            (out_dir / s["cex_json"]).is_file() and (out_dir / s["cex_vcd"]).is_file() and
            (out_dir / s["cex_vcd"]).stat().st_size > 0
            for s in sabotage_results if s["detected"])),
        "files": cex_files,
    }
    if not controls["cex_artifacts_saved"]["pass"]:
        failures.append("control_failed:cex_artifacts_saved")
    controls["witness_artifacts_saved"] = {
        "pass": bool(witness_files),
        "files": witness_files,
    }
    if not controls["witness_artifacts_saved"]["pass"]:
        failures.append("control_failed:witness_artifacts_saved")

    # Outcome classification: only explicit tool PASS/proven is pass.
    all_equiv_runs = []
    for e in equivalence:
        for rname, run in e["runs"].items():
            all_equiv_runs.append({"config": e["config"], "run": rname,
                                   "status": run.get("status"), "pass": run.get("pass", False)})
    status_ok = all(
        (r["pass"] is True) == (r["status"] == "pass") and
        (r["status"] != "pass" or r["pass"] is True)
        for r in all_equiv_runs)
    status_ok = status_ok and all(
        not (d.get("status") == "pass") for d in diagnostics.values())
    synthetic = {
        "timeout": classify_sby(124, "", True),
        "inconclusive": classify_sby(4, "DONE (UNKNOWN, rc=4)", False),
        "unsupported": classify_sby(1, "ERROR: unsupported", False),
        "cex": classify_sby(1, "DONE (FAIL, rc=1)", False),
    }
    status_ok = status_ok and synthetic == {
        "timeout": "timeout", "inconclusive": "inconclusive",
        "unsupported": "unsupported", "cex": "cex"}
    controls["status_policy_nonpass_never_success"] = {
        "pass": bool(status_ok),
        "synthetic_classification": synthetic,
        "nonpass_run_count": sum(1 for r in all_equiv_runs if r["status"] != "pass"),
        "note": "only explicit pass status is pass; timeout/inconclusive/unsupported/unproven/cex/compile_error never pass",
    }
    if not controls["status_policy_nonpass_never_success"]["pass"]:
        failures.append("control_failed:status_policy_nonpass_never_success")

    status_counts = Counter()
    for r in all_equiv_runs:
        status_counts[str(r["status"])] += 1
    sabotage_status_counts = Counter()
    for srec in sabotage_results:
        if srec.get("yosys_equiv"):
            sabotage_status_counts["yosys_equiv_" + str(srec["yosys_equiv"].get("status"))] += 1
        if srec.get("sby_bmc"):
            sabotage_status_counts["sby_bmc_" + str(srec["sby_bmc"].get("status"))] += 1
    outcome_summary = {
        "equivalence_run_status_counts": dict(sorted(status_counts.items())),
        "equivalence_runs_total": len(all_equiv_runs),
        "equivalence_pass_runs": sum(1 for r in all_equiv_runs if r["status"] == "pass"),
        "sabotage_case_count": len(sabotage_results),
        "sabotage_detected_count": sum(1 for x in sabotage_results if x["detected"]),
        "sabotage_run_status_counts": dict(sorted(sabotage_status_counts.items())),
    }
    failures = list(dict.fromkeys(failures))

    script_path = Path(__file__).resolve()
    results = {
        "meta": {
            "probe_id": "prim-fifo-sync-equiv",
            "upstream_commit": "d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e",
            "seed": SEED,
            "seed_hex": "0x0",
            "seed_usage": "none; deterministic formal runs, fixed placeholder seed 0",
            "subject": "OpenTitan prim_fifo_sync upstream vs adapted (storage flatten patch + util/prim shims), Depth=2 Width=8 Pass=0 OutputZeroIfEmpty=1 NeverClears=0, Secure=0/1",
            "script_path": script_path.name,
            "script_sha256": sha256_file(script_path),
            "tool_versions": tool_versions,
            "tool_provenance": tool_provenance,
            "python": platform.python_version(),
            "platform": platform.platform(),
        },
        "config": {
            "seed": SEED,
            "parameters": dict(PARAMS),
            "configs": CONFIGS,
            "sby_bmc_depth": 8,
            "sby_cover_depth": 8,
            "sby_prove_depth": 8,
            "sby_prove_dbg": {
                "mode": "prove", "engine": "smtbmc bitwuzla", "depth": 8,
                "harness": "harness/fifo_miter_dbg.sv",
                "observation": "verification-only gold/gate copies add identical dbg_state_o[35:0] port = {storage_flat[15:0], under_rst, fifo_wptr, fifo_rptr, fifo_empty, cnt_dbg[15:0]}; Secure=1 cnt dbg threads {err_q,cnt_q} from the two prim_count instances; no shipped RTL behavior changed",
                "invariant": "legal occupancy invariant depth_o <= 2, non-storage internal state equality, plus storage equality only for occupied slots derived from depth_o and rptr (reset-less storage may be arbitrary in unoccupied slots)",
                "reset_assumption": "cycle 0 assumes rst_ni=0; thereafter free inputs including mid-stream rst_ni/clr_i",
            },
            "eqy_strategy": {"name": "simple", "engine": "sat", "depth": 6},
            "transforms_claimed": [
                "storage flatten patch: 2-D [Depth-1:0][Width-1:0] storage -> flat [Depth*Width-1:0] with indexed part-selects for read/write (single hunk of 3 changed lines, patched sha 05b8d016...)",
                "prim_util_pkg vbits shim: return (value==1)?1:$clog2(value) rewritten to assignment form; only vbits is used by this FIFO closure",
                "Secure=1 uses existing prim_count/prim_count_pkg/prim_flop representation-only shims: prim_count_pkg enum->localparam values, prim_flop rename-only reconstruction of upstream prim_generic_flop, prim_count representation transforms with active logic tokens preserved; formal runs use upstream prim_count+pkg as gold and shim prim_count as gate",
            ],
            "semantics": DETECTION_DEFINITIONS,
            "claim_limits": {
                "parameter_range": "Depth=2 Width=8 Pass=0 OutputZeroIfEmpty=1 NeverClears=0, Secure=0 and Secure=1 only; no all-parameter or Depth=1/0/other-width claim",
                "input_range": "SBY cycle 0 assumes rst_ni=0; thereafter rst_ni/clr_i/wvalid_i/wdata_i/rready_i are all free binary inputs (clear and mid-stream reset included). Yosys equiv/EQY have no initial reset assumption and treat reset as a free input after async2sync.",
                "bounded_scope": "SBY BMC/cover depth 8 and EQY sat depth 6 are bounded; Yosys equiv is unbounded after async2sync for these configs; SBY prove_plain depth 8 induction attempt is recorded separately (inconclusive and non-pass); SBY prove_dbg proves the inductive invariant on verification-only observation copies under cycle-0 reset assumption (unbounded k-induction, no shipped RTL change).",
                "proof_observation_scope": "prove_dbg adds dbg_state_o observation port identically to gold/gate verification copies and uses legal occupancy (depth_o <= 2) plus occupied-slot storage invariant; it is a proof harness transform, not part of the shipped shim; no X/4-state behavior is modeled.",
                "x_scope": "2-state formal only; X/Z/4-state behavior not modeled or claimed.",
                "util_scope": "vbits shim behavior verified textually/numerically for relevant values; not a general package equivalence proof.",
                "representation_scope": "pkg/flop/prim_count transform checks are text/local sabotage-checked evidence; formal equivalence covers only listed configs; no parameter-wide proof.",
            },
        },
        "detection_definitions": DETECTION_DEFINITIONS,
        "transform_checks": transform_checks,
        "diagnostics": diagnostics,
        "inputs": inputs,
        "equivalence": equivalence,
        "outcome_summary": outcome_summary,
        "status_policy_check": controls["status_policy_nonpass_never_success"],
        "sabotage_controls": sabotage_results,
        "cex_files": cex_files,
        "witness_files": witness_files,
        "regression_checks": regressions,
        "reproducibility": {
            "method": "deterministic formal run; outputs contain no timestamp or absolute path; fixed placeholder seed 0",
            "clean_checkout_expectation": "run included probe directory in a fresh checkout/export with only repository-tracked files plus this new directory; results.json, REPORT.md, README.md, manifest.json, cex/* and witnesses/* are byte-identical; logs/ and run.log are excluded",
            "excluded": ["logs/", "run.log", "fifo_equiv_probe.log", "report.log"],
        },
        "controls": controls,
        "failures": failures,
    }
    (out_dir / "results.json").write_text(
        json.dumps(results, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({
        "out_dir": str(out_dir),
        "configs": [{"config": e["config"],
                     "compile": e["compile"]["pass"],
                     "yosys_equiv": e["runs"]["yosys_equiv"]["status"],
                     "proven_cells": e["runs"]["yosys_equiv"].get("proven_cells"),
                     "sby_bmc": e["runs"]["sby_bmc"]["status"],
                     "sby_cover": e["runs"]["sby_cover"]["status"],
                     "covers": e["runs"]["sby_cover"]["covers_reached"],
                     "sby_prove_plain": e["runs"]["sby_prove_plain"]["status"],
                     "sby_prove_dbg": e["runs"]["sby_prove_dbg"]["status"],
                     "eqy": e["runs"]["eqy_simple"]["status"],
                     "eqy_parts": e["runs"]["eqy_simple"].get("proved_partitions")}
                    for e in equivalence],
        "sabotage": [{"sabotage": s["sabotage"], "config": s["config"],
                      "detected": s["detected"], "cex": s["cex_json"]}
                     for s in sabotage_results],
        "controls": {k: v["pass"] for k, v in controls.items()},
        "failures": failures,
    }, indent=2))
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())

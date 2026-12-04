#!/usr/bin/env python3
"""Reproducible A/B timing/memory record for issue #52 (F2 decision node).

Runs the SAME four representative regression statements in two arms -- `simp + decide` and
`model_reduce + cone_eq` -- three times each, under `/usr/bin/time -v`, on the
same host and the same compiled oleans.  Raw measurements are appended to
`research/tasks/model-reduce-bench/data/timing-raw.jsonl`; a short report with
per-group minima, the user-time ratio and the F2 verdict is written to
`research/tasks/model-reduce-bench/notes/benchmark.md`.

Both arms use the same kernel terminal (kernel `decide +revert`); the only difference
is the presence of `model_reduce` before the terminal.  This avoids the
terminal-switch confound noted in the contract.  No performance claim is
made: if the ratio is <= 1.10 or inside run-to-run noise, F2 fires and the
contribution is reported as implementation cleanup.
"""

from __future__ import annotations

import datetime as dt
import hashlib
import json
import os
import platform
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
TASK = ROOT / "research" / "tasks" / "model-reduce-bench"
DATA = TASK / "data" / "timing-raw.jsonl"
REPORT = TASK / "notes" / "benchmark.md"
ARMS = {
    "simp+decide": TASK / "bench" / "simp_arm.lean",
    "model_reduce+cone_eq": TASK / "bench" / "model_arm.lean",
}
IMAGES = "n4_edp0_dw32,n4_edp1_dw8,n8_edp0_dw32"
REPEATS = 3


def parse_time_v(text: str) -> dict:
    def grab(pat: str, conv) -> float:
        m = re.search(pat, text, re.MULTILINE)
        return conv(m.group(1)) if m else 0.0

    def wall(s: str) -> float:
        parts = s.strip().split(":")
        try:
            if len(parts) == 3:
                return int(parts[0]) * 3600 + int(parts[1]) * 60 + float(parts[2])
            return int(parts[0]) * 60 + float(parts[1])
        except ValueError:
            return 0.0

    return {
        "wall_s": grab(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*([0-9:.]+)", wall),
        "user_time_s": grab(r"User time \(seconds\):\s*([0-9.]+)", float),
        "sys_time_s": grab(r"System time \(seconds\):\s*([0-9.]+)", float),
        "max_rss_kb": grab(r"Maximum resident set size \(kbytes\):\s*(\d+)", int),
    }


def olean_sha() -> str:
    p = ROOT / ".lake/build/lib/lean/SilicaMine/Spec/YosysPrimArbiterPpcLarge.olean"
    return hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else "missing"


def machine() -> str:
    cpu = "unknown"
    try:
        for line in Path("/proc/cpuinfo").read_text().splitlines():
            if line.startswith("model name"):
                cpu = line.split(":", 1)[1].strip()
                break
    except OSError:
        pass
    return f"{platform.node()} | {cpu}"


def main() -> int:
    env = os.environ.copy()
    elan = str(Path.home() / ".elan/bin")
    env["PATH"] = elan + ":" + env.get("PATH", "")
    sha = olean_sha()
    host = machine()
    records: list[dict] = []
    for arm, script in ARMS.items():
        for run in range(1, REPEATS + 1):
            cmd = ["/usr/bin/time", "-v", "lake", "env", "lean", str(script.relative_to(ROOT))]
            t0 = time.monotonic()
            proc = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True, timeout=1800)
            measured = parse_time_v(proc.stdout + proc.stderr)
            rec = {
                "task_id": "model-reduce-bench",
                "image": IMAGES,
                "theorem": "4 representative regression laws (3 EDP=1 + 1 N=8)",
                "arm": arm,
                "run": run,
                "command": " ".join(cmd),
                "wall_s": round(measured["wall_s"], 3),
                "user_time_s": measured["user_time_s"],
                "sys_time_s": measured["sys_time_s"],
                "max_rss_kb": measured["max_rss_kb"],
                "exit_code": proc.returncode,
                "olean_sha256": sha,
                "machine": host,
                "date": dt.datetime.now().astimezone().isoformat(timespec="seconds"),
                "notes": "same kernel terminal (decide +revert) in both arms; no terminal switch",
            }
            records.append(rec)
            print(f"{arm} run {run}: user={rec['user_time_s']}s "
                  f"rss={rec['max_rss_kb']}KB exit={rec['exit_code']}", flush=True)
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with DATA.open("a", encoding="utf-8") as fh:
        for rec in records:
            fh.write(json.dumps(rec) + "\n")

    def minimum(arm: str, field: str) -> float:
        vals = [r[field] for r in records if r["arm"] == arm and r["exit_code"] == 0]
        return min(vals) if vals else 0.0

    u_simp = minimum("simp+decide", "user_time_s")
    u_model = minimum("model_reduce+cone_eq", "user_time_s")
    r_simp = minimum("simp+decide", "max_rss_kb")
    r_model = minimum("model_reduce+cone_eq", "max_rss_kb")
    ratio = (u_simp / u_model) if u_model else 0.0
    noise = max(r["user_time_s"] for r in records if r["arm"] == "simp+decide") - u_simp
    fired = ratio <= 1.10 or ratio <= 1 + noise / max(u_model, 1e-9)
    verdict = ("F2 FIRED: no clear gain; contribution downgraded to "
               "'implementation cleanup / 実装上の整理'" if fired else
               "F2 not fired: measured gain recorded, still no general speed claim")
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    REPORT.write_text(
        "# A/B benchmark and F2 decision (model-reduce-bench, issue #52)\n\n"
        "Same four kernel-checked theorem statements, same oleans, same host, "
        "three runs per arm, `/usr/bin/time -v`; both arms use the same kernel "
        "terminal (`decide +revert`), so the comparison isolates `model_reduce`. "
        "Raw data: `data/timing-raw.jsonl`.\n\n"
        "| Arm | min user time (s) | min max RSS (KB) |\n"
        "| --- | ---: | ---: |\n"
        f"| simp+decide | {u_simp} | {r_simp} |\n"
        f"| model_reduce+cone_eq | {u_model} | {r_model} |\n\n"
        f"F2 ratio (simp / model_reduce) = **{ratio:.3f}**; "
        f"run-to-run spread in the simp arm = {noise:.3f} s.\n\n"
        f"**F2 verdict**: {verdict}. Mathlib import dominates each run; "
        "this measurement is evidence only and is not a performance claim.\n",
        encoding="utf-8")
    print(f"ratio={ratio:.3f} f2_fired={fired}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

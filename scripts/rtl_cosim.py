#!/usr/bin/env python3
"""Self-checking RTL co-simulation runner for the reference SystemVerilog in rtl/.

Each case compiles one RTL file together with its testbench using Icarus
Verilog (``iverilog -g2012``) and runs the resulting simulation with ``vvp``.
A case passes only when

  * compilation succeeds,
  * the simulation exits with status 0,
  * at least one ``PASS ...`` line was printed, and
  * no ``FAIL ...`` line was printed.

This is simulation evidence about the RTL, not a refinement proof: see
``docs/rtl_cosim.md`` for the exact scope of the claim.

Standard library only.  Artifacts (compiled ``.vvp`` files and logs) are
written to a scratch directory outside the repository's ``rtl/`` tree, by
default under ``/tmp/opencode``.

Usage
-----
    python3 scripts/rtl_cosim.py                 # run every case
    python3 scripts/rtl_cosim.py --case rca      # run one case
    python3 scripts/rtl_cosim.py --json          # machine-readable summary
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent

TOOL_ENV = "IVERILOG_HOME"
FALLBACK_TOOL_DIR = Path.home() / ".local" / "iverilog" / "bin"
DEFAULT_SCRATCH = Path("/tmp/opencode")
TIMEOUT_S = 180.0

MARKER_RE = re.compile(r"^\s*(PASS|FAIL)\b")


def split_markers(lines: list[str]) -> tuple[list[str], list[str]]:
    """Split simulation output into PASS and FAIL marker lines."""
    passes: list[str] = []
    fails: list[str] = []
    for line in lines:
        match = MARKER_RE.match(line)
        if match is None:
            continue
        if match.group(1) == "PASS":
            passes.append(line.strip())
        else:
            fails.append(line.strip())
    return passes, fails


@dataclass(frozen=True)
class Case:
    name: str
    rtl: str
    tb: str
    description: str


CASES: tuple[Case, ...] = (
    Case(
        name="rca",
        rtl="rtl/rca.sv",
        tb="rtl/tb/tb_rca.sv",
        description="ripple-carry adder: sums, carry-out, carry-in, wraparound",
    ),
    Case(
        name="prefix_adder",
        rtl="rtl/prefix_adder.sv",
        tb="rtl/tb/tb_prefix_adder.sv",
        description="Kogge-Stone prefix adder: same vectors as rca at W=8, W=16",
    ),
    Case(
        name="multiplier",
        rtl="rtl/multiplier.sv",
        tb="rtl/tb/tb_multiplier.sv",
        description="array multiplier: exact 2W-bit unsigned products at W=4, W=8",
    ),
    Case(
        name="skid_buffer",
        rtl="rtl/skid_buffer.sv",
        tb="rtl/tb/tb_skid_buffer.sv",
        description="two-entry skid buffer: zero-bubble stream, stall, reset",
    ),
    Case(
        name="sync_fifo",
        rtl="rtl/sync_fifo.sv",
        tb="rtl/tb/tb_sync_fifo.sv",
        description="depth-4 FIFO: fill, overflow rejection, drain order, overlap",
    ),
    Case(
        name="rr_arbiter",
        rtl="rtl/rr_arbiter.sv",
        tb="rtl/tb/tb_rr_arbiter.sv",
        description="round-robin arbiter: work conservation, two-request rotation",
    ),
    Case(
        name="axi4_lite",
        rtl="rtl/axi4_lite_slave.sv",
        tb="rtl/tb/tb_axi4_lite_slave.sv",
        description="AXI4-Lite slave: write response at u+c+1 for skews 0,1,2, "
                    "backpressure stability, no-constant-latency witness, write-then-read",
    ),
)


# --------------------------------------------------------------------------
# Tool discovery
# --------------------------------------------------------------------------


def _ivl_base(bin_dir: Path) -> Path | None:
    """Return the Icarus ``ivl`` support directory for a relocated install.

    Upstream installs put the compiler passes under ``<prefix>/lib/<triple>/ivl``
    but the ``iverilog`` driver also accepts ``<prefix>/<triple>/ivl``.  Some
    packaged builds (including the ``~/.local/iverilog`` tree used here) keep
    them under ``lib/`` and then need ``-B`` to find them.
    """
    prefix = bin_dir.parent
    candidates: list[Path] = []
    lib = prefix / "lib"
    if lib.is_dir():
        try:
            candidates.extend(sorted(p for p in lib.iterdir() if p.is_dir()))
        except OSError:
            pass
    candidates.append(prefix)
    for cand in candidates:
        ivl = cand / "ivl"
        if ivl.is_dir() and (ivl / "ivl").exists():
            return ivl
    return None


def _bases_for(exe: Path) -> Path | None:
    """Best-effort Icarus support directory for an ``iverilog`` executable."""
    for candidate in (exe.parent, exe.resolve().parent):
        base = _ivl_base(candidate)
        if base is not None:
            return base
    return None


def find_tools() -> tuple[dict[str, Path], dict[str, Path | None]]:
    """Locate iverilog and vvp on PATH, then $IVERILOG_HOME, then the local tree."""
    tools: dict[str, Path] = {}
    bases: dict[str, Path | None] = {"iverilog": None, "vvp": None}
    env_home = os.environ.get(TOOL_ENV)
    extra_dirs: list[Path] = []
    if env_home:
        extra_dirs.append(Path(env_home).expanduser() / "bin")
    extra_dirs.append(FALLBACK_TOOL_DIR)

    for tool in ("iverilog", "vvp"):
        found = shutil.which(tool)
        exe: Path | None = Path(found) if found is not None else None
        if exe is None:
            for directory in extra_dirs:
                cand = directory / tool
                if cand.is_file() and os.access(cand, os.X_OK):
                    exe = cand
                    break
        if exe is None:
            searched = ", ".join(str(d) for d in extra_dirs)
            sys.stderr.write(
                f"rtl_cosim: error: '{tool}' not found on PATH and not in {searched}.\n"
                f"rtl_cosim: install Icarus Verilog 12 and put '{tool}' on PATH, or set\n"
                f"rtl_cosim: {TOOL_ENV} to an Icarus prefix, or extract it under\n"
                f"rtl_cosim: {FALLBACK_TOOL_DIR.parent}.\n"
            )
            raise SystemExit(2)
        tools[tool] = exe
    bases["iverilog"] = _bases_for(tools["iverilog"])
    return tools, bases


def tool_version(tool: Path, args: tuple[str, ...] = ("-V",)) -> str:
    try:
        proc = subprocess.run(
            [str(tool), *args],
            capture_output=True,
            text=True,
            errors="replace",
            timeout=30,
            check=False,
        )
    except (OSError, subprocess.SubprocessError) as exc:  # pragma: no cover
        return f"<unavailable: {exc}>"
    text = (proc.stdout or "") + (proc.stderr or "")
    for line in text.splitlines():
        if "version" in line.lower():
            return line.strip()
    return text.strip().splitlines()[0] if text.strip() else "<no version output>"


# --------------------------------------------------------------------------
# Scratch directory
# --------------------------------------------------------------------------


def make_scratch(explicit: str | None) -> Path:
    """Create a writable scratch dir outside rtl/."""
    if explicit:
        path = Path(explicit).expanduser().resolve()
        path.mkdir(parents=True, exist_ok=True)
        return path
    override = os.environ.get("SILICAMINE_COSIM_SCRATCH")
    if override:
        path = Path(override).expanduser().resolve()
        path.mkdir(parents=True, exist_ok=True)
        return path
    if DEFAULT_SCRATCH.is_dir() and os.access(DEFAULT_SCRATCH, os.W_OK):
        try:
            return Path(tempfile.mkdtemp(prefix="silica-rtl-cosim-", dir=DEFAULT_SCRATCH))
        except OSError:
            pass
    return Path(tempfile.mkdtemp(prefix="silica-rtl-cosim-"))


# --------------------------------------------------------------------------
# Case execution
# --------------------------------------------------------------------------


def run_case(
    case: Case,
    tools: dict[str, Path],
    bases: dict[str, Path | None],
    scratch: Path,
    timeout: float,
) -> dict:
    iverilog = tools["iverilog"]
    vvp = tools["vvp"]
    rtl_path = REPO_ROOT / case.rtl
    tb_path = REPO_ROOT / case.tb
    sim_path = scratch / f"{case.name}.vvp"
    log_path = scratch / f"{case.name}.log"

    result: dict = {
        "name": case.name,
        "description": case.description,
        "rtl": case.rtl,
        "testbench": case.tb,
        "sim_binary": str(sim_path),
        "status": "FAIL",
        "compiled": False,
        "compile_rc": None,
        "run_rc": None,
        "pass_lines": 0,
        "fail_lines": 0,
        "compile_time_s": 0.0,
        "run_time_s": 0.0,
        "wall_time_s": 0.0,
        "message": "",
        "output": [],
    }

    def _display(p: Path) -> str:
        try:
            return str(p.relative_to(REPO_ROOT))
        except ValueError:
            return str(p)

    missing = [_display(p) for p in (rtl_path, tb_path) if not p.is_file()]
    if missing:
        result["message"] = "missing source file(s): " + ", ".join(missing)
        return result

    compile_cmd: list[str] = [str(iverilog)]
    if bases.get("iverilog"):
        compile_cmd += ["-B", str(bases["iverilog"])]
    compile_cmd += ["-g2012", "-o", str(sim_path), str(rtl_path), str(tb_path)]
    result["compile_cmd"] = " ".join(shlex.quote(c) for c in compile_cmd)
    result["run_cmd"] = f"{shlex.quote(str(vvp))} {shlex.quote(str(sim_path))}"

    # Never let a stale binary from an earlier run masquerade as a compile.
    try:
        sim_path.unlink()
    except FileNotFoundError:
        pass
    except OSError:
        pass

    started = time.monotonic()

    # ---- compile -------------------------------------------------------
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            compile_cmd,
            capture_output=True,
            text=True,
            errors="replace",
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        result["compile_time_s"] = round(time.monotonic() - t0, 3)
        result["wall_time_s"] = round(time.monotonic() - started, 3)
        result["message"] = f"compilation timed out after {timeout:.0f}s"
        return result
    except OSError as exc:
        result["compile_time_s"] = round(time.monotonic() - t0, 3)
        result["wall_time_s"] = round(time.monotonic() - started, 3)
        result["message"] = f"failed to execute iverilog: {exc}"
        return result
    result["compile_time_s"] = round(time.monotonic() - t0, 3)
    result["compile_rc"] = proc.returncode
    compile_out = ((proc.stdout or "") + (proc.stderr or "")).strip()
    result["compile_output"] = compile_out

    if proc.returncode != 0 or not sim_path.is_file():
        result["wall_time_s"] = round(time.monotonic() - started, 3)
        result["message"] = f"compilation failed (exit {proc.returncode})"
        result["output"] = compile_out.splitlines()
        return result
    result["compiled"] = True

    # ---- simulate ------------------------------------------------------
    t0 = time.monotonic()
    try:
        sim = subprocess.run(
            [str(vvp), str(sim_path)],
            capture_output=True,
            text=True,
            errors="replace",
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        result["run_time_s"] = round(time.monotonic() - t0, 3)
        result["wall_time_s"] = round(time.monotonic() - started, 3)
        result["message"] = f"simulation timed out after {timeout:.0f}s"
        return result
    except OSError as exc:
        result["run_time_s"] = round(time.monotonic() - t0, 3)
        result["wall_time_s"] = round(time.monotonic() - started, 3)
        result["message"] = f"failed to execute vvp: {exc}"
        return result
    result["run_time_s"] = round(time.monotonic() - t0, 3)
    result["wall_time_s"] = round(time.monotonic() - started, 3)
    result["run_rc"] = sim.returncode

    combined = ((sim.stdout or "") + (sim.stderr or "")).splitlines()
    passes, fails = split_markers(combined)
    result["pass_lines"] = len(passes)
    result["fail_lines"] = len(fails)
    result["output"] = combined

    try:
        log_path.write_text("\n".join(combined) + "\n", encoding="utf-8")
    except OSError:  # pragma: no cover - logging is best effort
        pass

    if sim.returncode != 0:
        result["message"] = (
            f"simulation exited with {sim.returncode} "
            f"({len(fails)} FAIL line(s))"
        )
        return result
    if fails:
        result["message"] = f"{len(fails)} FAIL line(s), first: {fails[0]}"
        return result
    if not passes:
        result["message"] = "simulation printed no PASS lines (nothing was checked)"
        return result

    result["status"] = "PASS"
    result["message"] = f"{len(passes)} PASS line(s), no FAIL"
    return result


# --------------------------------------------------------------------------
# Reporting
# --------------------------------------------------------------------------


def print_human(summary: dict) -> None:
    tool = summary["tool"]
    print(f"RTL co-simulation  (repo: {summary['repo_root']})")
    print(f"  iverilog : {tool['iverilog']}  [{tool['iverilog_version']}]")
    print(f"  vvp      : {tool['vvp']}  [{tool['vvp_version']}]")
    print(f"  scratch  : {summary['scratch']}")
    print()

    for case in summary["cases"]:
        print(f"=== {case['name']}: {case['status']} ({case['message']})")
        print(f"    rtl={case['rtl']} tb={case['testbench']}")
        print(f"    {case.get('description', '')}")
        print(
            f"    compile_rc={case['compile_rc']} run_rc={case['run_rc']} "
            f"pass={case['pass_lines']} fail={case['fail_lines']} "
            f"wall={case['wall_time_s']:.2f}s"
        )
        for line in case.get("output", []):
            print(f"    | {line}")
        print()

    print(
        f"summary: {summary['passed']}/{summary['total']} cases PASS, "
        f"{summary['failed']} FAIL"
    )
    print(f"overall: {'PASS' if summary['ok'] else 'FAIL'}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Compile and run the self-checking RTL testbenches in rtl/tb/."
    )
    parser.add_argument(
        "--case",
        action="append",
        metavar="NAME",
        help="only run this case (repeatable, comma lists accepted); "
        f"available: {', '.join(c.name for c in CASES)}",
    )
    parser.add_argument(
        "--json", action="store_true", help="print a JSON summary instead of text"
    )
    parser.add_argument(
        "--scratch",
        metavar="DIR",
        help="scratch directory for .vvp files and logs (default: a new dir under /tmp/opencode)",
    )
    parser.add_argument(
        "--timeout",
        type=float,
        default=TIMEOUT_S,
        metavar="SECONDS",
        help=f"per-step timeout (default {TIMEOUT_S:.0f})",
    )
    parser.add_argument(
        "--list", action="store_true", help="list the case names and exit"
    )
    args = parser.parse_args(argv)

    if args.list:
        for case in CASES:
            print(f"{case.name:14s} {case.rtl:24s} {case.tb:28s} {case.description}")
        return 0

    selected_names: list[str] = []
    for item in args.case or []:
        selected_names.extend(part.strip() for part in item.split(",") if part.strip())
    if selected_names:
        known = {case.name for case in CASES}
        unknown = [n for n in selected_names if n not in known]
        if unknown:
            sys.stderr.write(
                f"rtl_cosim: error: unknown case(s) {', '.join(unknown)}; "
                f"available: {', '.join(sorted(known))}\n"
            )
            return 2
        selected = [case for case in CASES if case.name in selected_names]
    else:
        selected = list(CASES)

    tools, bases = find_tools()
    scratch = make_scratch(args.scratch)

    cases_out = [
        run_case(case, tools, bases, scratch, args.timeout) for case in selected
    ]
    passed = sum(1 for c in cases_out if c["status"] == "PASS")

    summary = {
        "repo_root": str(REPO_ROOT),
        "scratch": str(scratch),
        "tool": {
            "iverilog": str(tools["iverilog"]),
            "vvp": str(tools["vvp"]),
            "iverilog_version": tool_version(tools["iverilog"]),
            "vvp_version": tool_version(tools["vvp"]),
            "ivl_base": str(bases.get("iverilog")) if bases.get("iverilog") else None,
        },
        "cases": cases_out,
        "total": len(cases_out),
        "passed": passed,
        "failed": len(cases_out) - passed,
        "ok": passed == len(cases_out) and bool(cases_out),
    }
    summary["tool"]["command"] = "iverilog -g2012"

    if args.json:
        json.dump(summary, sys.stdout, indent=2)
        sys.stdout.write("\n")
    else:
        print_human(summary)

    return 0 if summary["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

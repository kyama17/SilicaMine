#!/usr/bin/env python3
"""SilicaMineBench: quantitative-error specifications + mutant adequacy.

This harness generalizes ``scripts/audit_runner.py`` (Phase 4 / Gate G4) from a
single hand-written task directory to a corpus of compact JSON specifications.

For every spec it:

  1. verifies that the declared theorem exists in
     ``research/memory/lemma_index.json`` and that its module matches;
  2. renders each vacuity witness into ``bench/results/<spec>/`` as a Lean file
     that imports the spec's module, then runs ``lake env lean`` on it.  A
     vacuity witness passes when Lean exits 0;
  3. renders each semantic mutant the same way.  A mutant is "killed" when Lean
     rejects it (exit code != 0).  A surviving mutant means the specification is
     too weak to separate the real datapath from the broken one;
  4. prints a table, writes ``bench/results/summary.json`` and exits non-zero
     unless every vacuity witness compiles and every mutant is killed.

The script only uses the Python standard library and resolves all paths from
``__file__``, so it can be invoked from any working directory.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from datetime import datetime
from pathlib import Path
from typing import Any

BENCH_DIR = Path(__file__).resolve().parent
ROOT = BENCH_DIR.parent
SPECS_DIR = BENCH_DIR / "specs"
RESULTS_DIR = BENCH_DIR / "results"
LEMMA_INDEX = ROOT / "research" / "memory" / "lemma_index.json"

DEFAULT_TIMEOUT_S = 600.0
REQUIRED_SPEC_KEYS = ("id", "module", "theorem", "nl_spec", "vacuity", "mutants")


# ---------------------------------------------------------------------------
# Process helpers
# ---------------------------------------------------------------------------

def lean_env() -> dict[str, str]:
    """Environment with the elan toolchain directory prepended to PATH."""
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    parts = env.get("PATH", "").split(os.pathsep) if env.get("PATH") else []
    if elan_bin not in parts:
        env["PATH"] = os.pathsep.join([elan_bin, *parts])
    return env


def lake_command() -> list[str]:
    """Resolve ``lake`` (PATH may be minimal in non-interactive shells)."""
    found = shutil.which("lake", path=lean_env().get("PATH"))
    if found:
        return [found]
    return [str(Path.home() / ".elan" / "bin" / "lake")]


def run_lean(path: Path, timeout_s: float) -> dict[str, Any]:
    """Run ``lake env lean <path>`` from the repository root."""
    cmd = lake_command() + ["env", "lean", str(path)]
    started = time.monotonic()
    timed_out = False
    out = ""
    rc: int | None = None
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(ROOT),
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
        rc = proc.returncode
        out = (proc.stdout or "") + (proc.stderr or "")
    except subprocess.TimeoutExpired as exc:
        timed_out = True
        for chunk in (exc.stdout, exc.stderr):
            if isinstance(chunk, bytes):
                out += chunk.decode("utf-8", "replace")
            elif isinstance(chunk, str):
                out += chunk
    return {
        "exit_code": rc,
        "wall_s": round(time.monotonic() - started, 2),
        "timed_out": timed_out,
        "output": out.strip(),
        "command": " ".join(cmd),
    }


def output_tail(text: str, max_lines: int = 12, max_chars: int = 1600) -> str:
    """Keep a bounded, human-readable tail of Lean's output."""
    if not text:
        return ""
    tail = "\n".join(text.splitlines()[-max_lines:])
    return tail if len(tail) <= max_chars else tail[-max_chars:]


def first_error_line(text: str) -> str:
    for line in text.splitlines():
        if "error" in line.lower():
            return line.strip()[:400]
    for line in text.splitlines():
        if line.strip():
            return line.strip()[:400]
    return ""


# ---------------------------------------------------------------------------
# Spec loading and static checks
# ---------------------------------------------------------------------------

def slugify(value: str) -> str:
    return re.sub(r"[^A-Za-z0-9._-]+", "_", value).strip("_") or "spec"


def discover_specs(selected: list[str]) -> tuple[list[Path], list[str]]:
    """Return (spec paths, errors) for ``--spec`` filters or the whole corpus."""
    if not SPECS_DIR.is_dir():
        return [], [f"missing spec directory: {SPECS_DIR}"]
    available = sorted(SPECS_DIR.glob("*.json"))
    if not selected:
        if not available:
            return [], [f"no specs found under {SPECS_DIR}"]
        return available, []

    by_id: dict[str, Path] = {}
    for path in available:
        by_id[path.stem] = path
        try:
            declared = json.loads(path.read_text(encoding="utf-8")).get("id")
        except (json.JSONDecodeError, OSError, AttributeError):
            declared = None
        if isinstance(declared, str) and declared.strip():
            by_id.setdefault(declared, path)

    known = ", ".join(sorted(by_id)) or "<none>"
    paths: list[Path] = []
    errors: list[str] = []
    for wanted in selected:
        path = by_id.get(wanted)
        if path is None:
            errors.append(f"unknown spec '{wanted}' (available: {known})")
        elif path not in paths:
            paths.append(path)
    return paths, errors


def resolve_ref(spec_path: Path, ref: str) -> Path | None:
    """Resolve a source fragment path against the repo and the spec dir."""
    candidate = Path(ref).expanduser()
    if candidate.is_absolute():
        options = [candidate]
    else:
        options = [
            ROOT / candidate,
            spec_path.parent / candidate,
            spec_path.parent / spec_path.stem / candidate,
        ]
    for option in options:
        if option.is_file():
            return option.resolve()
    return None


def lint_spec(spec: Any, spec_path: Path) -> list[str]:
    errors: list[str] = []
    if not isinstance(spec, dict):
        return [f"{spec_path.name}: spec must be a JSON object"]

    for key in REQUIRED_SPEC_KEYS:
        if key not in spec:
            errors.append(f"missing key: {key}")

    nl_spec = spec.get("nl_spec")
    if not isinstance(nl_spec, str) or len(nl_spec.strip()) < 30:
        errors.append("nl_spec must be a string of at least 30 characters")

    for key in ("id", "module", "theorem"):
        value = spec.get(key)
        if not isinstance(value, str) or not value.strip():
            errors.append(f"{key} must be a non-empty string")

    vacuity = spec.get("vacuity")
    if not isinstance(vacuity, list) or not vacuity:
        errors.append("vacuity must be a non-empty list")
    else:
        for i, case in enumerate(vacuity):
            if not isinstance(case, dict):
                errors.append(f"vacuity[{i}] must be an object")
                continue
            has_body = isinstance(case.get("snippet"), str) or isinstance(case.get("source"), str)
            if not has_body:
                errors.append(f"vacuity[{i}] needs a string 'snippet' or 'source'")
            if "snippet" in case and not isinstance(case["snippet"], str):
                errors.append(f"vacuity[{i}].snippet must be a string")
            if "source" in case and not isinstance(case["source"], str):
                errors.append(f"vacuity[{i}].source must be a string path")

    mutants = spec.get("mutants")
    if not isinstance(mutants, list) or not mutants:
        errors.append("mutants must be a non-empty list")
    else:
        seen: set[str] = set()
        for i, mutant in enumerate(mutants):
            if not isinstance(mutant, dict):
                errors.append(f"mutants[{i}] must be an object")
                continue
            mid = mutant.get("id")
            if not isinstance(mid, str) or not mid.strip():
                errors.append(f"mutants[{i}] needs a non-empty 'id'")
            elif mid in seen:
                errors.append(f"duplicate mutant id '{mid}'")
            else:
                seen.add(mid)
            has_code = "source" in mutant or "fragment" in mutant
            if not has_code:
                if "claim" not in mutant:
                    errors.append(f"mutant '{mid}' needs 'source', 'fragment' or 'claim'")
                elif "tactic" not in mutant:
                    errors.append(f"mutant '{mid}' has 'claim' but no 'tactic'")
            if "fragment" in mutant and not isinstance(mutant["fragment"], str):
                errors.append(f"mutant '{mid}'.fragment must be a string")
            if "tactic" in mutant and "claim" not in mutant:
                errors.append(f"mutant '{mid}' has 'tactic' but no 'claim'")
            if "source" in mutant and not isinstance(mutant["source"], str):
                errors.append(f"mutant '{mid}'.source must be a string path")
    return errors


def check_theorem(spec: dict, entries: list[dict]) -> dict[str, Any]:
    """Verify the target theorem exists in the lemma index, with its module."""
    name = spec.get("theorem", "")
    candidates = [e for e in entries if isinstance(e, dict) and e.get("name") == name]
    theorems = [e for e in candidates if e.get("kind") == "theorem"]
    pool = theorems or candidates
    if not pool:
        return {
            "ok": False,
            "found": False,
            "reason": f"theorem '{name}' not found in {LEMMA_INDEX.relative_to(ROOT)}",
        }
    entry = pool[0]
    index_module = entry.get("module")
    module_ok = index_module == spec.get("module")
    kind_ok = entry.get("kind") == "theorem"
    if not kind_ok:
        reason = (
            f"index entry '{name}' has kind '{entry.get('kind')}', expected 'theorem'"
        )
    elif not module_ok:
        reason = (
            f"module mismatch: spec declares '{spec.get('module')}', "
            f"index says '{index_module}'"
        )
    else:
        reason = ""
    return {
        "ok": kind_ok and module_ok,
        "found": True,
        "kind": entry.get("kind"),
        "index_module": index_module,
        "file": entry.get("file"),
        "line": entry.get("line"),
        "signature": entry.get("signature", ""),
        "reason": reason,
    }


# ---------------------------------------------------------------------------
# Lean file rendering
# ---------------------------------------------------------------------------

def render_case(spec: dict, kind: str, case_name: str, body: str) -> str:
    return (
        f"-- SilicaMineBench {kind} case: spec={spec['id']} case={case_name}\n"
        f"-- Generated by bench/run_bench.py; regenerate instead of editing.\n"
        f"import {spec['module']}\n\n"
        f"{body.rstrip()}\n"
    )


def read_ref(spec_path: Path, ref: str) -> tuple[str | None, str | None]:
    resolved = resolve_ref(spec_path, ref)
    if resolved is None:
        return None, f"source fragment not found: {ref}"
    try:
        return resolved.read_text(encoding="utf-8"), None
    except OSError as exc:
        return None, f"cannot read {resolved}: {exc}"


def vacuity_body(spec_path: Path, case: dict) -> tuple[str | None, str | None]:
    if isinstance(case.get("snippet"), str):
        return case["snippet"], None
    return read_ref(spec_path, case["source"])


def mutant_body(mutant: dict, spec_path: Path) -> tuple[str | None, str | None]:
    if isinstance(mutant.get("fragment"), str):
        return mutant["fragment"], None
    if "source" in mutant:
        return read_ref(spec_path, mutant["source"])

    claim = mutant.get("claim")
    tactic = mutant.get("tactic")
    if not isinstance(claim, str) or not isinstance(tactic, str):
        return None, "mutant needs 'source', 'fragment', or a string 'claim' with 'tactic'"

    name = "mutant_" + re.sub(r"[^A-Za-z0-9_]", "_", mutant["id"])
    prelude = mutant.get("prelude", "")
    tactic_block = "\n".join(
        ("  " + line if line.strip() else "") for line in tactic.strip().splitlines()
    )
    parts = []
    if isinstance(prelude, str) and prelude.strip():
        parts.append(prelude.strip())
    parts.append(f"theorem {name} : {claim.strip()} := by\n{tactic_block}")
    return "\n\n".join(parts) + "\n", None


# ---------------------------------------------------------------------------
# Execution
# ---------------------------------------------------------------------------

def run_case(
    spec: dict,
    spec_path: Path,
    kind: str,
    case_name: str,
    body: str,
    timeout_s: float,
) -> tuple[dict[str, Any], Path]:
    spec_dir = RESULTS_DIR / slugify(spec["id"])
    spec_dir.mkdir(parents=True, exist_ok=True)
    stem = slugify(case_name)
    if kind == "vacuity":
        stem = stem if stem.startswith("vacuity") else f"vacuity_{stem}"
    else:
        stem = stem if stem.startswith("mutant") else f"mutant_{stem}"
    out_path = spec_dir / f"{stem}.lean"
    out_path.write_text(render_case(spec, kind, case_name, body), encoding="utf-8")
    run = run_lean(out_path, timeout_s)
    result = {
        "file": str(out_path.relative_to(ROOT)),
        "exit_code": run["exit_code"],
        "wall_s": run["wall_s"],
        "timed_out": run["timed_out"],
        "command": run["command"],
        "output_tail": output_tail(run["output"]),
    }
    if kind == "vacuity":
        result["pass"] = (not run["timed_out"]) and run["exit_code"] == 0
    else:
        result["killed"] = (not run["timed_out"]) and run["exit_code"] not in (0, None)
        result["first_error"] = first_error_line(run["output"])
        if run["timed_out"]:
            result["note"] = f"timed out after {timeout_s:g}s; not counted as killed"
    return result, out_path


def run_spec(spec_path: Path, spec: dict, entries: list[dict], timeout_s: float) -> dict[str, Any]:
    vacuity_results: list[dict[str, Any]] = []
    mutant_results: list[dict[str, Any]] = []

    for index, case in enumerate(spec.get("vacuity", [])):
        name = str(case.get("name") or f"case_{index}")
        body, err = vacuity_body(spec_path, case)
        if err or body is None:
            vacuity_results.append(
                {"name": name, "pass": False, "error": err or "empty vacuity witness"}
            )
            continue
        result, _ = run_case(spec, spec_path, "vacuity", name, body, timeout_s)
        result["name"] = name
        vacuity_results.append(result)

    for mutant in spec.get("mutants", []):
        mid = str(mutant.get("id", "unnamed"))
        claim = str(mutant.get("claim", "")).strip()
        body, err = mutant_body(mutant, spec_path)
        if err or body is None:
            mutant_results.append(
                {
                    "id": mid,
                    "claim": claim,
                    "killed": False,
                    "error": err or "empty mutant body",
                }
            )
            continue
        result, _ = run_case(spec, spec_path, "mutant", mid, body, timeout_s)
        result["id"] = mid
        result["claim"] = claim
        mutant_results.append(result)

    vacuity_ok = bool(vacuity_results) and all(r.get("pass") for r in vacuity_results)
    killed = sum(1 for r in mutant_results if r.get("killed"))
    mutants_total = len(mutant_results)
    mutants_ok = mutants_total > 0 and killed == mutants_total

    index_check = check_theorem(spec, entries)
    wall_s = round(
        sum(float(r.get("wall_s") or 0.0) for r in vacuity_results + mutant_results), 2
    )

    return {
        "id": spec.get("id", spec_path.stem),
        "module": spec.get("module"),
        "theorem": spec.get("theorem"),
        "nl_spec": spec.get("nl_spec"),
        "spec_file": str(spec_path.relative_to(ROOT)),
        "theorem_index": index_check,
        "vacuity": vacuity_results,
        "mutants": mutant_results,
        "vacuity_ok": vacuity_ok,
        "mutants_killed": killed,
        "mutants_total": mutants_total,
        "mutants_ok": mutants_ok,
        "wall_s": wall_s,
        "pass": vacuity_ok and mutants_ok and index_check["ok"],
    }


def cleanup_case_files(report: dict[str, Any]) -> None:
    """Remove generated Lean files unless --keep was given."""
    for group in ("vacuity", "mutants"):
        for case in report.get(group, []):
            rel = case.get("file")
            if not rel:
                continue
            path = ROOT / rel
            try:
                path.unlink()
            except FileNotFoundError:
                continue
            case["retained"] = False
            try:
                path.parent.rmdir()
            except OSError:
                pass
    for group in ("vacuity", "mutants"):
        for case in report.get(group, []):
            case.setdefault("retained", False)


# ---------------------------------------------------------------------------
# Reporting
# ---------------------------------------------------------------------------

def print_table(reports: list[dict[str, Any]]) -> None:
    rows = []
    for report in reports:
        index_state = "ok" if report["theorem_index"]["ok"] else "BAD"
        rows.append(
            (
                str(report["id"]),
                "OK" if report["vacuity_ok"] else "FAIL",
                f"{report['mutants_killed']}/{report['mutants_total']}",
                index_state,
                f"{report['wall_s']:.2f}s",
                "PASS" if report["pass"] else "FAIL",
            )
        )
    headers = ("spec", "vacuity", "mutants", "index", "wall", "result")
    widths = [max(len(headers[i]), *(len(row[i]) for row in rows)) for i in range(len(headers))]

    def line(values: tuple[str, ...]) -> str:
        return "  ".join(value.ljust(widths[i]) for i, value in enumerate(values)).rstrip()

    print(line(headers))
    print("  ".join("-" * width for width in widths))
    for row in rows:
        print(line(row))


def print_details(reports: list[dict[str, Any]]) -> None:
    for report in reports:
        if report["pass"]:
            continue
        print(f"\n[{report['id']}] failures:", file=sys.stderr)
        for error in report.get("lint_errors", []):
            print(f"  lint: {error}", file=sys.stderr)
        reason = report["theorem_index"].get("reason")
        if reason:
            print(f"  theorem index: {reason}", file=sys.stderr)
        for case in report["vacuity"]:
            if not case.get("pass"):
                print(
                    f"  vacuity '{case.get('name')}' exit={case.get('exit_code')}"
                    f" error={case.get('error', '')}",
                    file=sys.stderr,
                )
                if case.get("output_tail"):
                    print("    " + case["output_tail"].replace("\n", "\n    "), file=sys.stderr)
        for case in report.get("mutants", []):
            if not case.get("killed"):
                print(
                    f"  mutant '{case.get('id')}' SURVIVED exit={case.get('exit_code')}"
                    f" error={case.get('error', '')}",
                    file=sys.stderr,
                )
                if case.get("output_tail"):
                    print("    " + case["output_tail"].replace("\n", "\n    "), file=sys.stderr)


def print_verbose(reports: list[dict[str, Any]]) -> None:
    for report in reports:
        print(f"\n{report['id']}  ({report['module']} :: {report['theorem']})")
        print(f"  index: {report['theorem_index'].get('signature', '')}")
        for case in report["vacuity"]:
            state = "PASS" if case.get("pass") else "FAIL"
            print(f"  vacuity {case.get('name')}: {state} in {case.get('wall_s', 0)}s")
        for case in report.get("mutants", []):
            state = "killed" if case.get("killed") else "SURVIVED"
            print(f"  mutant {case.get('id')}: {state} in {case.get('wall_s', 0)}s")


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run SilicaMineBench vacuity and mutation-adequacy checks."
    )
    parser.add_argument(
        "--spec",
        action="append",
        default=[],
        metavar="ID",
        help="run only this spec id (repeatable); default: all bench/specs/*.json",
    )
    parser.add_argument("--json", action="store_true", help="print only the summary object")
    parser.add_argument("--keep", action="store_true", help="keep generated Lean files")
    parser.add_argument("--verbose", action="store_true", help="print per-case detail")
    parser.add_argument(
        "--timeout",
        type=float,
        default=DEFAULT_TIMEOUT_S,
        metavar="SECONDS",
        help=f"per-file Lean timeout (default {DEFAULT_TIMEOUT_S:g})",
    )
    args = parser.parse_args(argv)

    spec_paths, discovery_errors = discover_specs(args.spec)

    entries: list[dict] = []
    index_errors: list[str] = []
    if not LEMMA_INDEX.is_file():
        index_errors.append(f"missing lemma index: {LEMMA_INDEX}")
    else:
        try:
            data = json.loads(LEMMA_INDEX.read_text(encoding="utf-8"))
            entries = data.get("entries", []) if isinstance(data, dict) else data
            if not isinstance(entries, list):
                index_errors.append("lemma index 'entries' is not a list")
                entries = []
        except (json.JSONDecodeError, OSError) as exc:
            index_errors.append(f"cannot read lemma index: {exc}")

    lean_version = ""
    try:
        proc = subprocess.run(
            lake_command() + ["env", "lean", "--version"],
            cwd=str(ROOT),
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=60,
        )
        lean_version = (proc.stdout or proc.stderr or "").strip().splitlines()[0]
    except (OSError, subprocess.SubprocessError, IndexError):
        lean_version = "unknown"

    reports: list[dict[str, Any]] = []
    for spec_path in spec_paths:
        try:
            spec = json.loads(spec_path.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, OSError) as exc:
            reports.append(
                {
                    "id": spec_path.stem,
                    "module": None,
                    "theorem": None,
                    "nl_spec": None,
                    "spec_file": str(spec_path.relative_to(ROOT)),
                    "theorem_index": {"ok": False, "found": False, "reason": f"invalid spec: {exc}"},
                    "vacuity": [],
                    "mutants": [],
                    "vacuity_ok": False,
                    "mutants_killed": 0,
                    "mutants_total": 0,
                    "mutants_ok": False,
                    "wall_s": 0.0,
                    "pass": False,
                    "lint_errors": [f"invalid spec: {exc}"],
                }
            )
            continue

        lint_errors = lint_spec(spec, spec_path) + list(index_errors)
        if lint_errors:
            reports.append(
                {
                    "id": spec.get("id", spec_path.stem) if isinstance(spec, dict) else spec_path.stem,
                    "module": spec.get("module") if isinstance(spec, dict) else None,
                    "theorem": spec.get("theorem") if isinstance(spec, dict) else None,
                    "nl_spec": spec.get("nl_spec") if isinstance(spec, dict) else None,
                    "spec_file": str(spec_path.relative_to(ROOT)),
                    "theorem_index": check_theorem(spec, entries) if isinstance(spec, dict) else {
                        "ok": False,
                        "found": False,
                        "reason": "invalid spec",
                    },
                    "vacuity": [],
                    "mutants": [],
                    "vacuity_ok": False,
                    "mutants_killed": 0,
                    "mutants_total": 0,
                    "mutants_ok": False,
                    "wall_s": 0.0,
                    "pass": False,
                    "lint_errors": lint_errors,
                }
            )
            continue

        report = run_spec(spec_path, spec, entries, args.timeout)
        report["lint_errors"] = []
        if args.keep:
            for group in ("vacuity", "mutants"):
                for case in report[group]:
                    case["retained"] = True
        else:
            cleanup_case_files(report)
        reports.append(report)

    empty_specs = not reports
    if empty_specs:
        for error in discovery_errors:
            print(f"error: {error}", file=sys.stderr)

    total_vacuity_ok = sum(1 for r in reports if r["vacuity_ok"])
    total_killed = sum(r["mutants_killed"] for r in reports)
    total_mutants = sum(r["mutants_total"] for r in reports)
    all_pass = bool(reports) and not discovery_errors and all(r["pass"] for r in reports)

    summary = {
        "generated_at": datetime.now().astimezone().isoformat(timespec="seconds"),
        "root": str(ROOT),
        "lean": lean_version,
        "timeout_s": args.timeout,
        "discovery_errors": discovery_errors,
        "specs": reports,
        "totals": {
            "specs": len(reports),
            "specs_passed": sum(1 for r in reports if r["pass"]),
            "vacuity_ok": total_vacuity_ok,
            "mutants_killed": total_killed,
            "mutants_total": total_mutants,
        },
        "pass": all_pass,
    }

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    summary_path = RESULTS_DIR / "summary.json"
    summary_path.write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    if args.json:
        print(json.dumps(summary, indent=2, ensure_ascii=False))
    else:
        print("SilicaMineBench: quantitative-error specification / mutant adequacy")
        print(f"root: {ROOT}")
        print(f"lean: {lean_version}")
        print()
        if reports:
            print_table(reports)
        else:
            print("(no specs selected)")
        if args.verbose:
            print_verbose(reports)
        print()
        print(
            f"specs: {summary['totals']['specs_passed']}/{summary['totals']['specs']} PASS  "
            f"vacuity: {total_vacuity_ok}/{len(reports)}  "
            f"mutants: {total_killed}/{total_mutants} killed"
        )
        print(f"summary: {summary_path.relative_to(ROOT)}")
        if not all_pass:
            print_details(reports)
            print("FAIL: SilicaMineBench gate did not pass.", file=sys.stderr)

    return 0 if all_pass else 1


if __name__ == "__main__":
    sys.exit(main())

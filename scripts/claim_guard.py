#!/usr/bin/env python3
"""Wording guard: flag over-claims and unsupported statements.

This is a *warning* tool by default; `--strict` turns warnings into a non-zero
exit.  It is deliberately narrow: it looks for the phrases that have actually
caused wrong paper claims in this repository (RTL over-claims, "no sorry" without
the audit, placeholders) and for unescaped `\\lean{...}` identifiers.

Usage:
    python3 scripts/claim_guard.py scan
    python3 scripts/claim_guard.py scan papers docs README.md --strict
    python3 scripts/claim_guard.py pr 12
"""

from __future__ import annotations

import argparse
import fnmatch
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

RULES = [
    {
        "id": "RTL_OVERCLAIM",
        # Only phrasings that assert something about the *RTL itself* need a
        # nearby TCB qualifier.  "machine-checked RTL link" is the name of the
        # artifact (a model-to-model link), so it is not flagged on its own;
        # the dangerous forms are "verified against the RTL", "proves the RTL",
        # "RTL equivalence" and "machine-checked refinement of the RTL".
        "pattern": r"(?i)(verified against the RTL|proves the RTL|RTL equivalence|"
                   r"machine-checked refinement of the RTL|verified the RTL)",
        "require_near": r"(?i)(skid|rtlSkid|TCB|trusted|manual table|reference RTL)",
        "exclude": r"(?i)(next step|future|plan|obligation|not (a )?machine-checked|manual table|reference RTL)",
        "window": 2,
        "globs": ["papers/*/main.tex", "papers/*/README.md", "docs/*.md", "README.md"],
        "message": "RTL claim without a nearby skid/TCB/manual-table qualifier",
    },
    {
        "id": "NO_SORRY_CLAIM",
        "pattern": r"(?i)(no sorry|sorry-free|free of proof holes)",
        "require_near": r"(?i)(verify\.sh|print axioms|axiom audit|vacuity|audit)",
        "exclude": r"(?i)(audit reference|claim_guard|claims ledger|without an audit)",
        "window": 3,
        "globs": ["papers/*/main.tex", "papers/*/README.md", "docs/*.md", "README.md"],
        "message": "'no sorry' claim without a nearby audit reference",
    },
    {
        "id": "PLACEHOLDER",
        "pattern": r"\b(TODO|FIXME|XXX|PLACEHOLDER)\b",
        "require_near": None,
        "window": 0,
        "globs": ["papers/*/main.tex", "papers/*/README.md", "docs/*.md",
                  "research/tasks/*/G0_novelty.md", "README.md"],
        "message": "placeholder marker left in a claim-bearing document",
    },
    {
        "id": "UNESCAPED_LEAN",
        "pattern": r"\\lean\{[^}]*[^\\]_[^}]*\}",
        "require_near": None,
        "window": 0,
        "globs": ["papers/*/main.tex", "papers/*/README.md", "docs/*.md"],
        "message": "unescaped '_' in \\lean{...} (LaTeX will fail)",
    },
]


def matches_globs(path: Path, globs: list[str]) -> bool:
    rel = str(path.relative_to(ROOT))
    return any(fnmatch.fnmatch(rel, g) for g in globs)


def scan_text(name: str, text: str, rules: list[dict]) -> list[dict]:
    lines = text.splitlines()
    findings: list[dict] = []
    for rule in rules:
        for idx, line in enumerate(lines):
            if not re.search(rule["pattern"], line):
                continue
            ok = True
            if rule["require_near"]:
                lo = max(0, idx - rule["window"])
                hi = min(len(lines), idx + rule["window"] + 1)
                window_text = "\n".join(lines[lo:hi])
                ok = re.search(rule["require_near"], window_text) is not None
            if ok:
                continue
            if rule.get("exclude") and re.search(rule["exclude"], line):
                continue
            findings.append({
                    "file": name,
                    "line": idx + 1,
                    "rule": rule["id"],
                    "message": rule["message"],
                    "text": line.strip()[:160],
                })
    return findings


GENERATED = {"index.html", "mine_dashboard.html", "mine_map.md"}


def iter_files(paths: list[str]) -> list[Path]:
    files: list[Path] = []
    for raw in paths:
        p = (ROOT / raw).resolve()
        if p.is_file():
            files.append(p)
        elif p.is_dir():
            for ext in ("*.md", "*.tex", "*.lean"):
                files.extend(sorted(p.rglob(ext)))
    return [f for f in files
            if ".lake" not in f.parts and "external" not in f.parts
            and not (f.name in GENERATED and "docs" in f.parts)]


def cmd_scan(args: argparse.Namespace) -> None:
    default = ["papers", "docs", "README.md", "research/tasks"]
    paths = args.paths or default
    files = iter_files(paths)
    findings: list[dict] = []
    for f in files:
        rules = [r for r in RULES if matches_globs(f, r["globs"])]
        if not rules:
            continue
        try:
            text = f.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        findings.extend(scan_text(str(f.relative_to(ROOT)), text, rules))
    if args.json:
        print(json.dumps(findings, ensure_ascii=False, indent=2))
    else:
        for x in findings:
            print(f"{x['file']}:{x['line']}: {x['rule']}: {x['message']}")
            print(f"    {x['text']}")
        print(f"claim_guard: {len(findings)} finding(s), {len(files)} file(s) scanned")
    if args.strict and findings:
        raise SystemExit(1)


def cmd_pr(args: argparse.Namespace) -> None:
    try:
        out = subprocess.check_output(
            ["gh", "pr", "view", str(args.number), "--json", "title,body"],
            cwd=ROOT, text=True, stderr=subprocess.DEVNULL,
        )
        data = json.loads(out)
    except (subprocess.CalledProcessError, FileNotFoundError, json.JSONDecodeError) as exc:
        raise SystemExit(f"cannot read PR #{args.number}: {exc}")
    text = (data.get("title", "") + "\n\n" + (data.get("body") or ""))
    findings = scan_text(f"PR#{args.number}", text, RULES)
    try:
        diff = subprocess.check_output(
            ["gh", "pr", "diff", str(args.number)], cwd=ROOT, text=True,
            stderr=subprocess.DEVNULL,
        )
    except (subprocess.CalledProcessError, FileNotFoundError):
        diff = ""
    added = "\n".join(l[1:] for l in diff.splitlines() if l.startswith("+") and not l.startswith("+++"))
    findings.extend(scan_text(f"PR#{args.number}:diff", added, RULES))
    if args.json:
        print(json.dumps(findings, ensure_ascii=False, indent=2))
    else:
        for x in findings:
            print(f"{x['file']}:{x['line']}: {x['rule']}: {x['message']}")
            print(f"    {x['text']}")
        print(f"claim_guard: {len(findings)} finding(s) in PR #{args.number}")
    if args.strict and findings:
        raise SystemExit(1)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)

    p = sub.add_parser("scan")
    p.add_argument("paths", nargs="*")
    p.add_argument("--strict", action="store_true")
    p.add_argument("--json", action="store_true")
    p.set_defaults(func=cmd_scan)

    p = sub.add_parser("pr")
    p.add_argument("number", type=int)
    p.add_argument("--strict", action="store_true")
    p.add_argument("--json", action="store_true")
    p.set_defaults(func=cmd_pr)

    args = parser.parse_args(argv)
    args.func(args)
    return 0


if __name__ == "__main__":
    sys.exit(main())

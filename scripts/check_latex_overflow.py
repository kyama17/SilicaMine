#!/usr/bin/env python3
"""Fail on new LaTeX overfull-hbox warnings in paper PDF builds.

Usage:
    python3 scripts/check_latex_overflow.py papers/silicon-boundary-x/main.log
    python3 scripts/check_latex_overflow.py --max 0 papers/foo/main.log

The per-paper allowance lives in papers/latex_overflow_baseline.json so that
legacy papers can be cleaned up incrementally.  Papers missing from the
baseline have an allowance of zero; any new overfull line fails the check.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BASELINE = ROOT / "papers" / "latex_overflow_baseline.json"
OVERFULL = re.compile(r"Overfull \\hbox \([^)]*\) (?:detected at line|in paragraph at lines) [^\n]*")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("logs", nargs="+", help="LaTeX main.log file(s)")
    ap.add_argument("--baseline", type=Path, default=BASELINE)
    ap.add_argument("--max", type=int, default=None,
                    help="Override the per-paper allowance (0 = strict)")
    args = ap.parse_args(argv)

    baseline = {}
    if args.baseline.exists():
        baseline = json.loads(args.baseline.read_text(encoding="utf-8"))

    failed = False
    for raw in args.logs:
        log = Path(raw)
        if not log.exists():
            print(f"{log}: missing log file", file=sys.stderr)
            failed = True
            continue
        paper = log.parent.name
        text = log.read_text(encoding="utf-8", errors="replace")
        hits = sorted(set(OVERFULL.findall(text)))
        allowed = args.max if args.max is not None else int(baseline.get(paper, 0))
        status = "OK" if len(hits) <= allowed else "FAIL"
        print(f"{paper}: {len(hits)} overfull hbox warning(s) (budget {allowed}) [{status}]")
        for hit in hits:
            print(f"  {hit}")
        if len(hits) > allowed:
            failed = True
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())

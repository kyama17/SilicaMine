#!/usr/bin/env python3
"""Check the counts quoted in the papers against the index.

`papers/check_papers.py` verifies each paper's *own* totals (the `EXPECTED`
dict).  It does not catch a paper that quotes a stale **corpus** total, or a
stale per-block number: after a few merges, sentences such as "the artifact
holds 600 theorems across 44 modules" silently become false.

This script collects every `N theorems` / `N declarations` / `N modules` in
each paper and requires the number to be one of:

* the paper's own total (from `EXPECTED`),
* a per-module count from `EXPECTED` (a sentence about one block),
* the current corpus total from `lemma_index.json`.

Anything else is reported with its line number.  `N mutants` is not checked:
those counts are per-task audit numbers and legitimately vary between tables.

Usage:
    python3 scripts/check_counts.py            # check every paper
    python3 scripts/check_counts.py --strict   # exit 1 on any finding
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
INDEX = ROOT / "research/memory/lemma_index.json"
CHECKER = ROOT / "papers/check_papers.py"
PAPERS = ROOT / "papers"

UNIT = {"theorems": "theorems", "declarations": "declarations", "modules": "modules"}


def expected() -> dict[str, dict[str, int]]:
    src = CHECKER.read_text(encoding="utf-8")
    m = re.search(r"EXPECTED: dict\[str, dict\[str, int\]\] = (\{.*?\n\})", src, re.S)
    if not m:
        raise SystemExit("cannot find EXPECTED in papers/check_papers.py")
    return eval(m.group(1))


def corpus() -> dict[str, int]:
    idx = json.loads(INDEX.read_text(encoding="utf-8"))
    return {
        "theorems": idx["theorem_count"],
        "declarations": idx["total_entries"],
        "modules": len(idx["file_hashes"]),
    }


def module_declarations() -> set[int]:
    """Declaration counts of single modules, for sentences about one block."""
    idx = json.loads(INDEX.read_text(encoding="utf-8"))
    per: dict[str, int] = {}
    for e in idx["entries"]:
        per[e["module"]] = per.get(e["module"], 0) + 1
    return set(per.values())


def declarations_of(papers: dict[str, dict[str, int]]) -> dict[str, int]:
    """Declarations per paper, counted from the index by module ownership."""
    idx = json.loads(INDEX.read_text(encoding="utf-8"))
    out = {p: 0 for p in papers}
    for e in idx["entries"]:
        for p, mods in papers.items():
            if e["module"] in mods:
                out[p] += 1
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--strict", action="store_true", help="exit 1 on any finding")
    args = ap.parse_args(argv)

    papers = expected()
    dec = declarations_of(papers)
    total = corpus()
    findings: list[str] = []

    for paper, mods in sorted(papers.items()):
        path = PAPERS / paper / "main.tex"
        if not path.exists():
            continue
        own = {
            "theorems": sum(mods.values()),
            "declarations": dec[paper],
            "modules": len(mods),
        }
        allowed = {
            "theorems": {own["theorems"], total["theorems"]} | set(mods.values()),
            "declarations": ({own["declarations"], total["declarations"]}
                             | module_declarations()),
            # a sentence may talk about a subset of the paper's own modules
            "modules": set(range(0, own["modules"] + 1)) | {total["modules"]},
        }
        for lineno, text in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            for n, unit in re.findall(r"(\d+)\s+(theorems|declarations|modules)", text):
                if int(n) not in allowed[unit]:
                    findings.append(
                        f"{paper}/main.tex:{lineno}: {n} {unit} "
                        f"(allowed: {sorted(allowed[unit])}) :: {text.strip()[:110]}"
                    )

    if findings:
        for f in findings:
            print(f)
        print(f"check_counts: {len(findings)} stale count(s); corpus is "
              f"{total['theorems']}/{total['declarations']}/{total['modules']}")
    else:
        print(f"check_counts: PASS (corpus {total['theorems']}/{total['declarations']}/"
              f"{total['modules']})")
    if args.strict and findings:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

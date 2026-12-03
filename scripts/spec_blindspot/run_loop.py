#!/usr/bin/env python3
"""CLI for the whole curiosity loop (stages 1-5 of the diagram).

The loop is deliberately offline and deterministic: mutation operators are a
checked-in catalogue, the differential trace space is exhaustive, the ranking
uses exact rationals, and theorem candidates come from pinned templates.  An
external LLM may be asked for *additional* candidates through the prompt files,
but no API call is made here and no model output is trusted without the Lean
kernel.

Usage:
    python3 scripts/spec_blindspot/run_loop.py --out research/tasks/curiosity-blindspot/data
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import filter as survival
import mutate
import score
import synthesize

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json"
DEFAULT_OUT = ROOT / "research/tasks/curiosity-blindspot/data"


def run(out: Path, scratch: Path) -> dict:
    out.mkdir(parents=True, exist_ok=True)
    manifest = mutate.generate(SOURCE, scratch / "mutants")
    (out / "mutants.json").write_text(json.dumps(manifest, indent=2) + "\n")
    filtered = survival.evaluate(SOURCE, manifest)
    (out / "filtered.json").write_text(json.dumps(filtered, indent=2) + "\n")
    ranked = score.rank(filtered, out / "past_mutants.json")
    (out / "ranked.json").write_text(json.dumps(ranked, indent=2) + "\n")
    survivors = [r for r in ranked if r.get("blindspot")]
    (out / "survivors.json").write_text(json.dumps(survivors, indent=2) + "\n")
    candidates = synthesize.synthesize(ranked)
    (out / "synthesized.json").write_text(json.dumps(candidates, indent=2) + "\n")
    synthesize.prompts(out, candidates)
    return {"manifest": len(manifest), "baseline_ok": filtered["baseline_satisfies_spec"],
            "cases_per_mutant": filtered["cases_per_mutant"],
            "survivors": len(survivors), "top": [r["id"] for r in survivors[:5]],
            "candidates": [c["name"] for c in candidates]}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--scratch", type=Path, default=Path("/tmp/opencode/spec-blindspot"))
    a = ap.parse_args()
    summary = run(a.out, a.scratch)
    print(json.dumps(summary, ensure_ascii=False))
    return 0 if summary["baseline_ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

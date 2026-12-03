#!/usr/bin/env python3
"""Stage 5 of the loop: candidate theorem synthesis.

Templates are pinned, not learned: each maps a survivor's changed channel to
one abstract-protocol theorem that the original netlist satisfies and the
survivor violates.  The theorem is only a *candidate* until Lean checks it;
`spec_score` ranks candidates by kill gain / complexity.  With `--prompts`
the same witness is exported as an LLM prompt for optional additional
candidates; no model output is consumed or trusted by this script.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from score import spec_score

TEMPLATES: dict[str, dict[str, Any]] = {
    "full": {
        "name": "primFifo_full_o_iff_count_eq_two",
        "statement": "gFull s = true ↔ (toRtl s).count = 2",
        "definition": "def gFull (s : GState) : Bool := s.wptr == s.rptr + 2",
        "channels": ("full",), "complexity": 18, "non_triviality": "1",
    },
    "depth": {
        "name": "primFifo_depth_o_eq_count",
        "statement": "gDepth s = (toRtl s).count",
        "definition": "def gDepth (s : GState) : Nat := (toRtl s).count",
        "channels": ("depth",), "complexity": 11, "non_triviality": "1/2",
    },
    "next_under": {
        "name": "primFifo_underRst_clears_after_reset",
        "statement": "(gStep s true i).underRst = false",
        "definition": "",
        "channels": ("next_under",), "complexity": 8, "non_triviality": "1/4",
    },
}


def synthesize(ranked: list[dict[str, Any]]) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    for key, t in TEMPLATES.items():
        killers = [r for r in ranked if r.get("blindspot") and
                   any(c in r["channels"] for c in t["channels"])]
        if not killers:
            continue
        from fractions import Fraction
        gain = sum(1 for _ in killers)
        nt = Fraction(t["non_triviality"])
        c = float(spec_score(gain, nt, t["complexity"]))
        out.append({"name": t["name"], "statement": t["statement"],
                    "definition": t["definition"], "kills": [r["id"] for r in killers],
                    "kill_gain": gain, "non_triviality": str(nt),
                    "complexity": t["complexity"], "c_spec": c,
                    "witness": killers[0]["reachable_witness"]})
    out.sort(key=lambda r: -r["c_spec"])
    return out


def prompts(out_dir: Path, candidates: list[dict[str, Any]]) -> None:
    p = out_dir / "prompts"
    p.mkdir(parents=True, exist_ok=True)
    for cand in candidates:
        (p / f"{cand['name']}.md").write_text(
            "# Candidate theorem\n\n"
            f"Name: `{cand['name']}`\n\n"
            f"Statement: `{cand['statement']}`\n\n"
            f"Distinguishing trace: `{cand['witness']}`\n\n"
            "Propose alternative abstract-protocol theorems that hold for the "
            "original netlist and fail on the mutant. Use only port names and "
            "abstract state; never hard-code a cycle number or an internal net "
            "name. Every proposal is checked by the Lean kernel.\n")


def main() -> int:
    import argparse
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--ranked", required=True, type=Path)
    ap.add_argument("--out", required=True, type=Path)
    ap.add_argument("--prompts", action="store_true")
    a = ap.parse_args()
    candidates = synthesize(json.loads(a.ranked.read_text()))
    a.out.parent.mkdir(parents=True, exist_ok=True)
    a.out.write_text(json.dumps(candidates, indent=2) + "\n")
    if a.prompts:
        prompts(a.out.parent, candidates)
    for c in candidates:
        print(f"{c['c_spec']:.4f} {c['name']:42} kills={','.join(c['kills'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

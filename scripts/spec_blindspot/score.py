#!/usr/bin/env python3
"""Stage 4 of the loop: two-stage curiosity scoring.

`mutant_score` implements the exploration score; `spec_score` implements the
admission score for a synthesized theorem.  Both use exact rational arithmetic
so the ranking is reproducible across platforms.  The weights are pinned here
(and copied into the cross-check), not tuned on the survivors.
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path
from typing import Any

W_SURPRISE, W_IMPACT, W_NOVELTY = Fraction(4, 10), Fraction(35, 100), Fraction(1, 4)
PORT_WEIGHTS = {
    "rdata": 8, "rvalid": 7, "wready": 7,
    "next_wptr": 8, "next_rptr": 8, "next_under": 6, "next_mem": 6,
    "full": 5, "depth": 4, "err": 2,
}
ALPHA = Fraction(7, 10)


def mutant_score(rec: dict[str, Any], past: list[set[str]]) -> dict[str, Fraction]:
    """C_mut = I_surv * I_neq * (w1*Surprise + w2*Impact + w3*Novelty)."""
    surprise = 1 - Fraction(rec["neq"], rec["cases"])
    channels = set(rec["channels"])
    impact = (sum(Fraction(PORT_WEIGHTS.get(k, 1), 10) for k in channels)
              / Fraction(max(1, len(channels))))
    # Novelty = 1/(1 + smallest Jaccard distance to an already-mined set).
    if past:
        dist = min(1 - Fraction(len(channels & p), len(channels | p)) for p in past)
    else:
        dist = Fraction(1)
    novelty = 1 / (1 + dist)
    if rec.get("known"):
        novelty /= 2  # documented non-claim: not a new discovery
    gate = Fraction(int(bool(rec.get("survives")) and bool(rec.get("neq"))))
    total = gate * (W_SURPRISE * surprise + W_IMPACT * impact + W_NOVELTY * novelty)
    return {"surprise": surprise, "impact": impact, "novelty": novelty,
            "score": total}


def spec_score(kill_gain: int, non_triviality: Fraction, complexity: int,
               proved: bool = True) -> float:
    """C_spec = I_proved * KillGain * NonTriviality / Complexity^alpha.

    The fractional exponent is evaluated in binary64 with a pinned alpha; the
    cross-check recomputes the same expression and compares as strings.
    """
    if not proved or complexity <= 0:
        return 0.0
    return float(kill_gain * non_triviality) / (complexity ** float(ALPHA))


def rank(report: dict[str, Any], past_path: Path | None = None) -> list[dict[str, Any]]:
    past: list[set[str]] = []
    if past_path and past_path.exists():
        past = [set(r["channels"]) for r in json.loads(past_path.read_text())]
    out = []
    for rec in report["records"]:
        if not rec.get("valid"):
            continue
        s = mutant_score(rec, past)
        out.append({**rec, **{k: str(v) for k, v in s.items()},
                    "_score": float(s["score"])})
    out.sort(key=lambda r: (-r["_score"], r["id"]))
    return out


def main() -> int:
    import argparse
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--filter", required=True, type=Path)
    ap.add_argument("--past", type=Path)
    ap.add_argument("--out", required=True, type=Path)
    a = ap.parse_args()
    ranked = rank(json.loads(a.filter.read_text()), a.past)
    a.out.parent.mkdir(parents=True, exist_ok=True)
    a.out.write_text(json.dumps(ranked, indent=2) + "\n")
    for r in ranked[:10]:
        print(f"{r['score']:>8} {r['id']:20} blind={r['blindspot']!s:5} "
              f"channels={','.join(r['channels'])}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

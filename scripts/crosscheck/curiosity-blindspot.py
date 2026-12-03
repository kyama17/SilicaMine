#!/usr/bin/env python3
"""G4 cross-check for `curiosity-blindspot`: independent score arithmetic.

It does not import the loop's scorer.  It re-derives every published score
from the recorded mutant statistics with `fractions.Fraction`, checks that
the ranking is exactly the score order, and checks the loop's hard gates
(baseline satisfies the spec; a blind spot differs on reachable states while
no exposed theorem is violated; a `known` blind spot changes only raw ports).
Only stdlib is used; the final stdout line is the usual Checker JSON.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "research/tasks/curiosity-blindspot/data"
W = (Fraction(4, 10), Fraction(35, 100), Fraction(1, 4))
PORT_W = {"rdata": 8, "rvalid": 7, "wready": 7, "next_wptr": 8,
          "next_rptr": 8, "next_under": 6, "next_mem": 6,
          "full": 5, "depth": 4, "err": 2}
RAW = {"full", "depth", "err"}


def recompute(r: dict, past: list[set[str]]) -> tuple[Fraction, str]:
    surprise = 1 - Fraction(r["neq"], r["cases"])
    ch = set(r["channels"])
    impact = sum(Fraction(PORT_W.get(k, 1), 10) for k in ch) / Fraction(max(1, len(ch)))
    novelty = (1 / (1 + min(1 - Fraction(len(ch & p), len(ch | p)) for p in past))
               if past else Fraction(1, 2))
    if r.get("known"):
        novelty /= 2
    gate = 1 if (r.get("survives") and r.get("neq")) else 0
    return gate * (W[0] * surprise + W[1] * impact + W[2] * novelty), str(surprise)


def main() -> int:
    c = Checker("curiosity-blindspot")
    filtered = json.loads((DATA / "filtered.json").read_text())
    ranked = json.loads((DATA / "ranked.json").read_text())
    past_p = DATA / "past_mutants.json"
    past = [set(r["channels"]) for r in json.loads(past_p.read_text())] if past_p.exists() else []
    c.check(filtered["baseline_satisfies_spec"], "baseline satisfies the frozen spec")
    c.equal(len(filtered["records"]), 17, "17 deterministic netlist mutants")
    c.equal(filtered["cases_per_mutant"], 2304, "2304 concrete cases per mutant")

    by_id = {r["id"]: r for r in filtered["records"]}
    c.equal(set(by_id), set(r["id"] for r in ranked), "ranking covers every valid mutant")
    for r in ranked:
        want, surprise = recompute(by_id[r["id"]], past)
        c.equal(r["score"], str(want), f"score {r['id']}")
        c.equal(r["surprise"], surprise, f"surprise {r['id']}")
        if r.get("blindspot"):
            c.check(r["neq"] > 0 and r["reachable_neq"] > 0 and r["spec_mismatches"] == 0,
                    f"blind spot witness {r['id']}")
        if r.get("known"):
            c.check(set(r["channels"]) <= RAW, f"known non-claim {r['id']}")
    order = sorted(ranked, key=lambda r: (-float(Fraction(r["score"])), r["id"]))
    c.check([r["id"] for r in order] == [r["id"] for r in ranked], "ranking order")
    c.check(any(r.get("blindspot") for r in ranked),
            "at least one functional blind spot")
    ports = json.loads((DATA / "ports.json").read_text())
    c.check(ports["pass"], "cone validation passes")
    c.equal(ports["gFull_matches"], 128, "gFull matches full_o on all 128 assignments")
    c.equal(ports["gDepth_domain"], 96, "gDepth domain excludes w = r+3")
    c.equal(ports["gDepth_matches"], 96, "gDepth matches depth_o on 96 assignments")
    c.equal(ports["out_of_domain"], 32, "32 out-of-domain assignments")
    return c.finish()


if __name__ == "__main__":
    raise SystemExit(main())

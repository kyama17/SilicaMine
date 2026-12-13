#!/usr/bin/env python3
"""G4 cross-check for `curiosity-blindspot`: independent score arithmetic.

It does not import the loop's scorer.  It re-derives every published score
from the recorded mutant statistics with `fractions.Fraction`, checks that
the ranking is exactly the score order, and checks the loop's hard gates
(baseline satisfies the spec; a blind spot differs on reachable states while
no exposed theorem is violated; a `known` blind spot changes only raw ports).
Only stdlib is used; the final stdout line is the usual Checker JSON.

Frozen-input pins (report-only): the three recorded upstream statistics JSONs
and the real ``mutants.json`` are pinned by SHA-256.  ``past_mutants.json`` does
NOT exist on disk (the optional read is a no-op, ``past = []``), so no hash is
claimed for it.  Pin mismatch is classified ``Another copy``: it exposes a
shared misreading of which definition was copied into these statistics.  This
script re-derives upstream statistics; it does not re-run the netlist mutants.
The classification never enters any gate.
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

# Read-only SHA-256 anchors (contract.json frozen_hashes / supporting_frozen_hashes).
PIN_SHA = {
    "filtered.json": "c752f6df10864f66e482260e8038b74630a3d6cfba630b2bcca3b09a8dc5d648",
    "ranked.json": "52f3daf3143ca1c2833498be6adb627b0c1822b35a6919512002d29ad9976d84",
    "ports.json": "a35e675a574b2f3ab14e5bb2d70c5cfedd1c6a002be4854c98f5c9eb6b10e83e",
    "mutants.json": "fd9a7a8e76644403a812788366c437d4212cecf0a73843170462ef5dd6177304",
}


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
    c = Checker("curiosity-blindspot", discrepancy_classes=["Another copy"])
    # Pin the real frozen inputs; past_mutants.json is absent by design (no-op).
    for name in ("filtered.json", "ranked.json", "ports.json", "mutants.json"):
        c.verify_pin(DATA / name, sha256=PIN_SHA[name], module=None)
    print("NOTE: upstream-statistics recomputation; netlist mutants are not "
          "re-executed; past_mutants.json absent (past=[]); pins are report-only.",
          file=sys.stderr)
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

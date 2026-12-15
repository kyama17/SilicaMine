#!/usr/bin/env python3
"""Offline unit tests for scripts/seeds.py (no network, no GitHub writes)."""

from __future__ import annotations

import unittest
from pathlib import Path

import seeds


class SeedTests(unittest.TestCase):
    def test_config_and_schema_parse(self):
        cfg = seeds.load_json(seeds.CONFIG_PATH)
        schema = seeds.load_json(seeds.SCHEMA_PATH)
        self.assertGreaterEqual(len(cfg["taxonomy"]), 5)
        self.assertGreaterEqual(len(cfg["winning_motifs"]), 1)
        self.assertEqual(schema["type"], "object")
        self.assertIn("state_separation", schema["required"])

    def test_ledger_negative_frontier(self):
        rows = seeds.parse_ledger()
        self.assertTrue(rows)
        tagged = [r for r in rows if r["reject_tags"]]
        self.assertTrue(tagged, "expected KILL/DUPLICATE rows with tags")
        self.assertIn("prior-art-saturated", seeds.TAGS)

    def test_radar_assumption_fallback_is_labelled(self):
        radar = seeds.parse_radar()
        self.assertTrue(radar["assumptions"])
        self.assertIn(radar["source"], ("paper_radar", "config-fallback"))

    def test_build_is_valid_and_dry(self):
        before = seeds.SEEDS_PATH.read_text() if seeds.SEEDS_PATH.exists() else None
        result = seeds.build_seeds(8, write=False)
        after = seeds.SEEDS_PATH.read_text() if seeds.SEEDS_PATH.exists() else None
        self.assertFalse(result["written"])
        self.assertEqual(before, after, "dry build must not touch seeds.jsonl")
        self.assertGreaterEqual(result["total"], len(seeds.read_jsonl(seeds.SEEDS_PATH)))
        for raw in seeds.read_jsonl(seeds.SEEDS_PATH):
            self.assertEqual(seeds.validate_seed(raw), [])
            self.assertGreaterEqual(len(raw["state_separation"]), 2)

    def test_validation_rejects_collapse(self):
        from copy import deepcopy
        row = deepcopy(seeds.read_jsonl(seeds.SEEDS_PATH)[0])
        row["state_separation"] = ["only one"]
        self.assertIn("state_separation<2", seeds.validate_seed(row))
        row = deepcopy(seeds.read_jsonl(seeds.SEEDS_PATH)[0])
        row["status"] = "bogus"
        self.assertIn("bad status:bogus", seeds.validate_seed(row))
        row = deepcopy(seeds.read_jsonl(seeds.SEEDS_PATH)[0])
        row["lean_probe"] = "example : True := by sorry"
        self.assertIn("lean_probe contains sorry/admit/axiom", seeds.validate_seed(row))

    def test_board_count_shape(self):
        board = seeds.board_active_count()
        self.assertIn("total", board)
        self.assertIn("stage:3-mining", board["counts"])

    def test_mode_decisions_shape(self):
        import argparse
        out = seeds.mode(argparse.Namespace(emit=False))
        self.assertTrue(out["dry_run"])
        for d in out["decisions"]:
            self.assertIn(d["mode"],
                          {"EXPLORATION", "MODEL_EXPANSION_RFC", "PAPER_CONVERGENCE"})
        by_cluster = {d["cluster"]: d for d in out["decisions"]}
        cluster = by_cluster["silicon-boundary-x"]
        self.assertGreaterEqual(cluster["merged_theorems"], 5)
        self.assertEqual(cluster["mode"], "PAPER_CONVERGENCE")

    def test_refill_dry_does_not_write(self):
        import argparse
        before = seeds.SEEDS_PATH.read_text() if seeds.SEEDS_PATH.exists() else None
        out = seeds.refill(argparse.Namespace(emit=False, budget_min=1))
        after = seeds.SEEDS_PATH.read_text() if seeds.SEEDS_PATH.exists() else None
        self.assertEqual(before, after)
        self.assertIn(out["action"], ("NO_REFILL", "REFILL_DONE", "TIMEOUT_PARKED"))


if __name__ == "__main__":
    unittest.main(verbosity=2)

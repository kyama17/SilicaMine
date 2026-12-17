#!/usr/bin/env python3
"""Offline unit tests for scripts/seeds.py (no network, no GitHub writes)."""

from __future__ import annotations

import argparse
import copy
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import seeds


def _active_cfg() -> dict:
    """Config with configured saturation flags removed (streak tests only)."""
    cfg = copy.deepcopy(seeds.load_json(seeds.CONFIG_PATH))
    cfg["thresholds"]["consecutive_kill_threshold"] = 3
    for motif in cfg.get("winning_motifs", []):
        for key in ("status", "explore", "saturated"):
            motif.pop(key, None)
    for cluster in cfg.get("clusters", []):
        for key in ("status", "explore", "saturated"):
            cluster.pop(key, None)
    return cfg


def _kill(task_id: str, patterns: list[str] | None = None) -> dict:
    return {
        "at": f"2026-12-17T00:00:00+00:00",
        "task_id": task_id,
        "verdict": "KILL",
        "avoid_patterns": patterns or ["one-step-re-skin", "prior-art-saturated"],
    }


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
        self.assertTrue(result["saturated"])
        self.assertEqual(result["created"], 0,
                         "saturated motif must not emit new re-skin seeds")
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
        out = seeds.mode(argparse.Namespace(emit=False))
        self.assertTrue(out["dry_run"])
        for d in out["decisions"]:
            self.assertIn(d["mode"], {
                "EXPLORATION", "MODEL_EXPANSION_RFC", "PAPER_CONVERGENCE",
                "MOTIF_SATURATED",
            })
        by_cluster = {d["cluster"]: d for d in out["decisions"]}
        cluster = by_cluster["silicon-boundary-x"]
        self.assertGreaterEqual(cluster["merged_theorems"], 5)
        self.assertEqual(cluster["mode"], "MOTIF_SATURATED")
        self.assertTrue(cluster["saturated"])
        self.assertIn("Motif 飽和アラート / 新 RFC 要求", cluster["alert_title"])
        self.assertIn("status:needs-human", cluster["draft"])

    def test_refill_dry_does_not_write(self):
        before = seeds.SEEDS_PATH.read_text() if seeds.SEEDS_PATH.exists() else None
        out = seeds.refill(argparse.Namespace(emit=False, budget_min=1))
        after = seeds.SEEDS_PATH.read_text() if seeds.SEEDS_PATH.exists() else None
        self.assertEqual(before, after)
        self.assertEqual(out["action"], "MOTIF_SATURATED")
        self.assertTrue(out["dry_run"])
        self.assertTrue(out["saturation"]["saturated"])

    def test_current_config_detects_legacy_consecutive_kills(self):
        report = seeds.saturation_report()
        cluster = report["clusters"]["silicon-boundary-x"]
        motif = report["motifs"]["physical-boundary-x-refinement"]
        self.assertTrue(cluster["saturated"])
        self.assertTrue(motif["saturated"])
        self.assertEqual(cluster["consecutive_kills"], 4)
        self.assertGreaterEqual(cluster["threshold"], 3)
        self.assertIn("config:status=saturated", cluster["reasons"])
        self.assertIn("config:explore=false", cluster["reasons"])

    def test_consecutive_kill_threshold_and_patterns(self):
        cfg = _active_cfg()
        rows = [_kill("#103"), _kill("#104")]
        report = seeds.saturation_report(cfg, rows)
        cluster = report["clusters"]["silicon-boundary-x"]
        self.assertFalse(cluster["saturated"])
        self.assertEqual(cluster["consecutive_kills"], 2)
        self.assertEqual(cluster["recent_kills"][-1]["task_id"], "#104")

        rows.append(_kill("#105", ["prior-art-saturated"]))
        report = seeds.saturation_report(cfg, rows)
        cluster = report["clusters"]["silicon-boundary-x"]
        self.assertTrue(cluster["saturated"])
        self.assertEqual(cluster["consecutive_kills"], 3)
        self.assertEqual(report["threshold"], 3)
        self.assertEqual(report["patterns"],
                         ["one-step-re-skin", "prior-art-saturated"])
        self.assertTrue(report["alerts"])

    def test_non_kill_and_non_saturation_kill_reset_streak(self):
        cfg = _active_cfg()
        rows = [_kill("#103"), _kill("#104"), _kill("#105")]
        self.assertTrue(seeds.saturation_report(cfg, rows)
                        ["clusters"]["silicon-boundary-x"]["saturated"])
        rows.append({
            "at": "2026-12-17T01:00:00+00:00", "task_id": "#100",
            "verdict": "MERGED", "avoid_patterns": ["one-step-re-skin"],
        })
        cluster = seeds.saturation_report(cfg, rows)["clusters"]["silicon-boundary-x"]
        self.assertFalse(cluster["saturated"])
        self.assertEqual(cluster["consecutive_kills"], 0)
        self.assertEqual(cluster["recent_kills"], [])

        rows += [_kill("#103"), _kill("#104"),
                 _kill("#105", ["simp-collapse"])]
        cluster = seeds.saturation_report(cfg, rows)["clusters"]["silicon-boundary-x"]
        self.assertFalse(cluster["saturated"])
        self.assertEqual(cluster["consecutive_kills"], 0)

        # Explicit cluster/motif attribution also works without issue ids.
        explicit = [{
            "at": "2026-12-17T00:00:00+00:00", "task_id": "external",
            "cluster_id": "silicon-boundary-x",
            "motif_id": "physical-boundary-x-refinement",
            "verdict": "KILL", "avoid_patterns": ["one-step-re-skin"],
        }] * 3
        report = seeds.saturation_report(cfg, explicit)
        self.assertTrue(report["clusters"]["silicon-boundary-x"]["saturated"])
        self.assertTrue(report["motifs"]["physical-boundary-x-refinement"]["saturated"])

    def test_saturated_config_blocks_emit_of_surviving_seed(self):
        with tempfile.TemporaryDirectory(dir=seeds.ROOT) as td:
            path = Path(td) / "seeds.jsonl"
            row = copy.deepcopy(seeds.read_jsonl(seeds.SEEDS_PATH)[0])
            row["status"] = "surviving"
            row["motif_id"] = "physical-boundary-x-refinement"
            seeds.write_jsonl(path, [row])
            with mock.patch.object(seeds, "SEEDS_PATH", path):
                out = seeds.emit_issues(2, dry_run=True)
            self.assertEqual(out["emitted"], [])
            self.assertEqual(out["skipped_existing"][0]["seed_id"], row["id"])
            self.assertIn("saturated", out["skipped_existing"][0]["reason"])

    def test_saturation_alert_dry_run_has_no_writes_or_network(self):
        with tempfile.TemporaryDirectory(dir=seeds.ROOT) as td:
            draft_dir = Path(td) / "drafts"
            with mock.patch.object(seeds, "DRAFT_DIR", draft_dir), \
                 mock.patch.object(seeds, "_find_gate_issue",
                                   side_effect=AssertionError("no github read")), \
                 mock.patch("workflow.api",
                            side_effect=AssertionError("no github write")):
                out = seeds.mode(argparse.Namespace(emit=False))
            self.assertFalse(draft_dir.exists(), "dry-run must not write draft")
        cluster = {d["cluster"]: d for d in out["decisions"]}["silicon-boundary-x"]
        self.assertEqual(cluster["mode"], "MOTIF_SATURATED")
        self.assertNotIn("issue", cluster)
        self.assertNotIn("existing_gate", cluster)
        self.assertIn("新 RFC 要求", cluster["draft"])

    def test_saturation_alert_emit_is_idempotent(self):
        created: list[dict] = []
        post_count = {"n": 0}

        def fake_find(title: str):
            for item in created:
                if item["title"] == title:
                    return item
            return None

        def fake_api(method: str, path: str, payload: dict | None = None):
            if method == "POST":
                post_count["n"] += 1
                item = {
                    "title": payload["title"],
                    "html_url": "https://github.com/example/issues/999",
                    "state": "open",
                    "labels": [{"name": x} for x in payload.get("labels", [])],
                }
                created.append({**item, "body": payload.get("body", ""),
                                "payload": payload})
                return item
            raise AssertionError(f"unexpected GET {path}")

        with tempfile.TemporaryDirectory(dir=seeds.ROOT) as td, \
             mock.patch.object(seeds, "DRAFT_DIR", Path(td) / "drafts"), \
             mock.patch.object(seeds, "_find_gate_issue", side_effect=fake_find), \
             mock.patch("workflow.api", side_effect=fake_api), \
             mock.patch("workflow.need_write", return_value=True), \
             mock.patch("workflow.repo", return_value="example/repo"):
            first = seeds.mode(argparse.Namespace(emit=True))
            second = seeds.mode(argparse.Namespace(emit=True))

        self.assertEqual(post_count["n"], 1, "alert issue must be created once")
        first_cluster = {d["cluster"]: d for d in first["decisions"]}["silicon-boundary-x"]
        second_cluster = {d["cluster"]: d for d in second["decisions"]}["silicon-boundary-x"]
        self.assertNotIn("existing_gate", first_cluster)
        self.assertTrue(second_cluster["existing_gate"])
        self.assertEqual(first_cluster["issue"], second_cluster["issue"])
        self.assertIn("Motif 飽和アラート / 新 RFC 要求", created[0]["title"])
        labels = created[0]["payload"]["labels"]
        self.assertIn("status:needs-human", labels)


if __name__ == "__main__":
    unittest.main(verbosity=2)

#!/usr/bin/env python3
"""Shared helper for the Independent Verifier cross-checks.

Each `scripts/crosscheck/<task_id>.py` is a standalone, contract-derived,
second implementation of a task's numeric claim.  See `README.md` in this
directory for the authoring rules.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path


class Checker:
    """Assertion accumulator; prints one JSON line at the end."""

    def __init__(self, task_id: str) -> None:
        self.task_id = task_id
        self.checks = 0
        self.failures: list[str] = []

    def check(self, ok: bool, label: str) -> bool:
        self.checks += 1
        if not ok:
            self.failures.append(label)
            print(f"FAIL {label}")
        return ok

    def equal(self, got, want, label: str) -> bool:
        return self.check(got == want, f"{label}: got {got!r}, want {want!r}")

    def le(self, lhs, rhs, label: str) -> bool:
        return self.check(lhs <= rhs, f"{label}: {lhs!r} <= {rhs!r} failed")

    def lt(self, lhs, rhs, label: str) -> bool:
        return self.check(lhs < rhs, f"{label}: {lhs!r} < {rhs!r} failed")

    def finish(self) -> int:
        report = {
            "task_id": self.task_id,
            "checks": self.checks,
            "failures": self.failures,
            "pass": not self.failures,
        }
        if self.failures:
            print(f"crosscheck {self.task_id}: {len(self.failures)} failure(s) "
                  f"out of {self.checks} checks")
        else:
            print(f"crosscheck {self.task_id}: PASS ({self.checks} checks)")
        print(json.dumps(report, ensure_ascii=False))
        return 0 if report["pass"] else 1


def script_dir() -> Path:
    return Path(__file__).resolve().parent


def add_script_dir() -> None:
    d = str(script_dir())
    if d not in sys.path:
        sys.path.insert(0, d)

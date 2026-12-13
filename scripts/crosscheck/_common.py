#!/usr/bin/env python3
"""Shared helper for the Independent Verifier cross-checks.

Each `scripts/crosscheck/<task_id>.py` is a standalone, contract-derived,
second implementation of a task's numeric claim.  See `README.md` in this
directory for the authoring rules.
"""

from __future__ import annotations

import hashlib
import json
import sys
from collections import Counter
from pathlib import Path


class Checker:
    """Assertion accumulator; prints one JSON line at the end."""

    def __init__(self, task_id: str, discrepancy_classes: list[str] | None = None) -> None:
        self.task_id = task_id
        self.checks = 0
        self.failures: list[str] = []
        # Additive, report-only classification of which Diffo-style shared
        # misreading a pin targets.  Never consumed by any gate; default [].
        self.discrepancy_classes = list(discrepancy_classes or [])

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

    def verify_pin(self, path, sha256: str | None = None,
                   census: dict | None = None, module: str | None = None) -> bool:
        """Check a read-only input artifact's SHA-256 and (optionally) cell census.

        Additive and report-only: mismatches are accumulated through ``check``
        so they flow into the existing ``pass`` / ``failures`` report without
        changing any gate computation.  ``module`` selects a JSON module when
        the artifact holds more than one; without it the single module is used.
        ``census`` is a mapping of cell type -> count (as in ``opentitan-fifo.py``'s
        ``CELL_CENSUS``).
        """
        p = Path(path)
        raw = p.read_bytes()  # a missing/unreadable pin raises, i.e. cannot pass silently
        ok = True
        if sha256 is not None:
            got = hashlib.sha256(raw).hexdigest()
            ok = self.check(
                got == sha256,
                f"pin sha256 {p.name}: got {got}, want {sha256}",
            ) and ok
        if census is not None:
            modules = json.loads(raw)["modules"]
            if module is not None:
                cells = modules[module]["cells"]
            else:
                if len(modules) != 1:
                    cells = {}
                    ok = self.check(
                        False,
                        f"pin census {p.name}: expected a single module, got {sorted(modules)}",
                    ) and ok
                else:
                    cells = next(iter(modules.values()))["cells"]
            values = cells.values() if isinstance(cells, dict) else cells
            got = dict(Counter(c["type"] for c in values))
            want = dict(census)
            ok = self.check(
                got == want,
                f"pin census {p.name}: got {got}, want {want}",
            ) and ok
        return ok

    def finish(self) -> int:
        report = {
            "task_id": self.task_id,
            "checks": self.checks,
            "failures": self.failures,
            "pass": not self.failures,
            "discrepancy_class": self.discrepancy_classes,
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

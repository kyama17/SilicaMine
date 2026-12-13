#!/usr/bin/env python3
"""Alias for `prim-arbiter-curiosity.py`.

`contract.json` `acceptance.crosscheck` names `prim-arbiter-ppc.py`, while
`scripts/audit_runner.py` resolves the script by task id
(`prim-arbiter-curiosity.py`).  Both entry points run the same 740-check
independent model; this thin alias keeps the contract path valid.

It is NOT an independent verifier.  After delegating to the target via
`runpy`, the final report line gains two additive, report-only provenance
fields: `alias_of` and `independent_verifier=false`.  All gate-relevant fields
(`pass`, `checks`, `failures`) and the exit code are copied unchanged from the
target; `discrepancy_class` is left at the target's value (default []).
"""

from __future__ import annotations

import contextlib
import io
import json
import runpy
import sys
from pathlib import Path

target = Path(__file__).with_name("prim-arbiter-curiosity.py")
sys.argv[0] = str(target)

_buf = io.StringIO()
_rc = 0
with contextlib.redirect_stdout(_buf):
    try:
        runpy.run_path(str(target), run_name="__main__")
    except SystemExit as exc:  # the target ends with sys.exit(main())
        _rc = exc.code if isinstance(exc.code, int) else (0 if exc.code is None else 1)

_lines = _buf.getvalue().splitlines()
if _lines:
    try:
        _report = json.loads(_lines[-1])
    except json.JSONDecodeError:
        _report = None
    if isinstance(_report, dict):
        _report["alias_of"] = "prim-arbiter-curiosity"
        _report["independent_verifier"] = False
        _report.setdefault("discrepancy_class", [])
        _lines[-1] = json.dumps(_report, ensure_ascii=False)
    print("\n".join(_lines))

raise SystemExit(_rc)

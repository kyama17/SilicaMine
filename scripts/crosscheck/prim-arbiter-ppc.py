#!/usr/bin/env python3
"""Alias for `prim-arbiter-curiosity.py`.

`contract.json` `acceptance.crosscheck` names `prim-arbiter-ppc.py`, while
`scripts/audit_runner.py` resolves the script by task id
(`prim-arbiter-curiosity.py`).  Both entry points run the same 740-check
independent model; this thin alias keeps the contract path valid.
"""

import runpy
import sys
from pathlib import Path

target = Path(__file__).with_name("prim-arbiter-curiosity.py")
sys.argv[0] = str(target)
runpy.run_path(str(target), run_name="__main__")

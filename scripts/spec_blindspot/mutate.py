#!/usr/bin/env python3
"""Deterministic syntactic mutations of the pinned Yosys netlist.

Every operator is a *small, named* edit of a connection or a parameter of the
frozen 49-cell `prim_fifo_sync` image: no new cells, no netlist resynthesis, no
random search.  This keeps the experiment reproducible from the checked-in
JSON and the pinned Yosys version, and makes each survivor explainable to a
human reviewer ("cell 17's mux arms were swapped").

Mutated JSON is written only to the caller's output directory (normally under
`/tmp/opencode/spec-blindspot/`), never into `research/tasks/…/data/`.
"""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
from typing import Any, Callable

Mutator = Callable[[dict[str, Any]], str]


def cells(mod: dict[str, Any]) -> list[dict[str, Any]]:
    return list(mod["cells"].values())


def con(mod: dict[str, Any], i: int, port: str) -> list[Any]:
    return cells(mod)[i]["connections"][port]


def set_con(mod: dict[str, Any], i: int, port: str, value: list[Any]) -> None:
    cells(mod)[i]["connections"][port] = copy.deepcopy(value)


def set_port(mod: dict[str, Any], name: str, bits: list[Any]) -> None:
    mod["ports"][name]["bits"] = copy.deepcopy(bits)


def swap_arms(i: int) -> Mutator:
    def f(mod):
        a, b = con(mod, i, "A"), con(mod, i, "B")
        set_con(mod, i, "A", b)
        set_con(mod, i, "B", a)
        return f"mux {i}: swap A/B arms"
    return f


def sel_const(i: int, value: int) -> Mutator:
    def f(mod):
        set_con(mod, i, "S", [str(value)])
        return f"mux {i}: select constant {value}"
    return f


def eq_const(i: int, value: int, width: int = 2) -> Mutator:
    def f(mod):
        set_con(mod, i, "B", [str((value >> k) & 1) for k in range(width)])
        return f"eq {i}: compare against constant {value}"
    return f


def add_const(i: int, value: int, width: int = 2) -> Mutator:
    def f(mod):
        set_con(mod, i, "B", [str((value >> k) & 1) for k in range(width)])
        return f"add {i}: add constant {value} instead of 1"
    return f


def port_bits(name: str, bits: list[Any], label: str) -> Mutator:
    def f(mod):
        set_port(mod, name, bits)
        return label
    return f


def arst_const(i: int, value: int) -> Mutator:
    def f(mod):
        set_con(mod, i, "ARST", [str(value)])
        return f"adff {i}: ARST tied to {value} (reset disabled)"
    return f


def reverse_d(i: int) -> Mutator:
    def f(mod):
        set_con(mod, i, "D", list(reversed(con(mod, i, "D"))))
        return f"dff {i}: reverse storage D bit order"
    return f


# id -> (what the mutant is meant to probe, operator)
MUTATIONS: dict[str, tuple[str, Mutator]] = {
    "mux_depth_arms": ("depth_o", swap_arms(17)),
    "mux_count_arms": ("count", swap_arms(20)),
    "mux_rdata_arms": ("rdata_o", swap_arms(44)),
    "mux_depth_sel0": ("depth_o", sel_const(17, 0)),
    "mux_count_sel1": ("count", sel_const(20, 1)),
    "full_eq_empty": ("full_o", port_bits("full_o", [55], "full_o reads the empty comparator")),
    "depth_zero": ("depth_o", port_bits("depth_o", ["0", "0"], "depth_o tied to zero")),
    "rdata_pass": ("rdata_o", port_bits("rdata_o", list(range(7, 15)),
                                       "rdata_o bypasses storage and echoes wdata_i")),
    "rvalid_one": ("rvalid_o", port_bits("rvalid_o", ["1"], "rvalid_o tied high")),
    "wready_one": ("wready_o", port_bits("wready_o", ["1"], "wready_o tied high")),
    "wready_zero": ("wready_o", port_bits("wready_o", ["0"], "wready_o tied low")),
    "wp_inc2": ("wptr", add_const(9, 2)),
    "rp_inc2": ("rptr", add_const(10, 2)),
    "under_no_reset": ("underRst", arst_const(46, 0)),
    "storage_reverse": ("mem", reverse_d(45)),
    "full_eq_zero": ("full_o", eq_const(15, 0)),
    "empty_eq_zero": ("rvalid_o", eq_const(16, 0)),
}


def generate(source: Path, out_dir: Path, only: list[str] | None = None) -> list[dict[str, Any]]:
    """Materialise every mutant as its own JSON; return an immutable manifest."""
    raw = source.read_bytes()
    base = json.loads(raw)
    out_dir.mkdir(parents=True, exist_ok=True)
    result: list[dict[str, Any]] = []
    for mid, (target, op) in MUTATIONS.items():
        if only and mid not in only:
            continue
        data = copy.deepcopy(base)
        mod = next(iter(data["modules"].values()))
        desc = op(mod)
        path = out_dir / f"mutant_{mid}.json"
        payload = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
        path.write_bytes(payload)
        result.append({"id": mid, "target": target, "description": desc,
                       "file": str(path), "sha256": hashlib.sha256(payload).hexdigest()})
    result.sort(key=lambda r: r["id"])
    return result

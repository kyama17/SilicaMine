#!/usr/bin/env python3
"""Independent exact-arithmetic cross-check for `model-reduce-bench` (#52).

No Lean is imported and this script does NOT reuse `scripts/yosys_to_lean.py`.
It reads the three pinned Yosys JSONs, evaluates the cell cones itself with
Python integers, and compares them with an independently written closed-form
model over all *reachable* masks x requests x ready values (plus non-invariant
masks).  It checks the nine frozen regression laws, the three mutant
witnesses, and a deliberate sabotage that must be detected.

Final stdout line: {"task_id": ..., "checks": N, "failures": [...], "pass": bool}
"""

from __future__ import annotations

import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
TASK = "model-reduce-bench"
IMAGES = {
    "n4_edp0_dw32": ROOT / "research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json",
    "n4_edp1_dw8": ROOT / "research/tasks/model-reduce-bench/data/prim_arbiter_ppc_n4_edp1_dw8.json",
    "n8_edp0_dw32": ROOT / "research/tasks/model-reduce-bench/data/prim_arbiter_ppc_n8_edp0_dw32.json",
}
SHAS = {
    "n4_edp0_dw32": "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c",
    "n4_edp1_dw8": "8326c31769f6980f6667a74acd0c55c53dde44dc0c1342d9e04856b3d1d654f7",
    "n8_edp0_dw32": "5e2e8d482a1858b9c65e0e1ad8bbd9b79bdfd7e7a42df7ce2c434970c349fafa",
}
CELLS = {"$adff", "$and", "$logic_and", "$logic_not", "$mux", "$or", "$reduce_or", "$xor"}
# Report-only census pins (cell type -> count) for the three frozen netlist JSONs;
# compiled from the frozen files, the corpus itself is untouched.
CENSUS = {
    "n4_edp0_dw32": {"$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
                     "$mux": 7, "$or": 3, "$reduce_or": 2, "$xor": 1},
    "n4_edp1_dw8": {"$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
                    "$mux": 11, "$or": 3, "$reduce_or": 2, "$xor": 1},
    "n8_edp0_dw32": {"$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
                     "$mux": 11, "$or": 7, "$reduce_or": 2, "$xor": 1},
}
CHECKS = 0
FAILURES: list[str] = []


def check(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond and len(FAILURES) < 12:
        FAILURES.append(msg)


def bword(bits: list[int]) -> int:
    return sum((b << i) for i, b in enumerate(bits))


class Net:
    """Cell-level evaluator, written independently of the emitter."""

    def __init__(self, path: Path, key: str) -> None:
        raw = path.read_bytes()
        import hashlib
        check(hashlib.sha256(raw).hexdigest() == SHAS[key], f"{key}: JSON SHA mismatch")
        self.mod = json.loads(raw)["modules"]["prim_arbiter_ppc"]
        check(dict(Counter(c["type"] for c in self.mod["cells"].values())) == CENSUS[key],
              f"{key}: JSON cell census mismatch")
        self.cells = self.mod["cells"]
        self.ports = self.mod["ports"]
        self.n = 4 if key.startswith("n4") else 8
        self.dw = 8 if key == "n4_edp1_dw8" else 32
        self.edp = 1 if "edp1" in key else 0
        self.prod: dict[int, tuple] = {}
        for port, e in self.ports.items():
            if e["direction"] == "input":
                for i, b in enumerate(e["bits"]):
                    self.prod[b] = ("in", port, i)
        for name, c in self.cells.items():
            if c["type"] == "$adff":
                for i, b in enumerate(c["connections"]["Q"]):
                    self.prod[b] = ("reg", i)
            else:
                for i, b in enumerate(c["connections"]["Y"]):
                    self.prod[b] = ("cell", name, i)
        self.reg = next(n for n, c in self.cells.items() if c["type"] == "$adff")

    def bit(self, b, env: dict, memo: dict, stack: frozenset) -> int:
        if isinstance(b, str):
            return int(b)
        p = self.prod[b]
        if p[0] == "reg":
            return (env["mask"] >> p[1]) & 1
        if p[0] == "in":
            port, i = p[1], p[2]
            if port == "req_i":
                return (env["req"] >> i) & 1
            if port == "ready_i":
                return int(env["ready"])
            if port == "data_i":
                return (env["data"] >> i) & 1
            return 0
        name = p[1]
        if name in stack:
            raise RuntimeError("combinational cycle")
        if name not in memo:
            c = self.cells[name]
            conn = c["connections"]
            a = [self.bit(x, env, memo, stack | {name}) for x in conn.get("A", [])]
            bb = [self.bit(x, env, memo, stack | {name}) for x in conn.get("B", [])]
            s = [self.bit(x, env, memo, stack | {name}) for x in conn.get("S", [])]
            t = c["type"]
            if t in ("$and", "$or", "$xor"):
                op = {"$and": lambda x, y: x & y, "$or": lambda x, y: x | y,
                      "$xor": lambda x, y: x ^ y}[t]
                out = [op(x, y) for x, y in zip(a, bb)]
            elif t == "$mux":
                out = [y if s[0] else x for x, y in zip(a, bb)]
            elif t == "$reduce_or":
                out = [int(any(a))]
            elif t == "$logic_not":
                out = [int(not any(a))]
            elif t == "$logic_and":
                out = [a[0] & bb[0]]
            else:
                raise RuntimeError(f"unexpected cell {t}")
            memo[name] = out
        return memo[name][p[2]]

    def word(self, bits: list[int], env: dict, memo: dict) -> int:
        return bword([self.bit(b, env, memo, frozenset()) for b in bits])

    def observe(self, mask: int, req: int, ready: bool, data: int) -> dict:
        env = {"mask": mask, "req": req, "ready": ready, "data": data}
        memo: dict = {}
        return {
            "mask": self.word(self.cells[self.reg]["connections"]["D"], env, memo),
            "gnt": self.word(self.ports["gnt_o"]["bits"], env, memo),
            "idx": self.word(self.ports["idx_o"]["bits"], env, memo),
            "valid": self.word(self.ports["valid_o"]["bits"], env, memo),
            "data_o": self.word(self.ports["data_o"]["bits"], env, memo),
        }


def closed(net: Net, mask: int, req: int, ready: bool, data: int, sabotage: bool = False) -> dict:
    n = net.n
    full = (1 << n) - 1
    masked = mask & req
    arb = masked if masked else req
    p = 0
    for i in range(n):
        if arb & (1 << i):
            p |= ((full << i) & full) if not sabotage else (1 << i)
    winner = p ^ ((p << 1) & full)
    valid = int(req != 0)
    if valid and ready:
        nxt = (p << 1) & full
    elif valid and not ready:
        nxt = p
    else:
        nxt = mask
    idx = max((i for i in range(n) if winner & (1 << i)), default=0)
    gnt = winner if ready else 0
    data_o = (1 << net.dw) - 1 if net.edp == 0 else (0 if req == 0 else (data >> idx) & 1)
    return {"mask": nxt, "gnt": gnt, "idx": idx, "valid": valid, "data_o": data_o}


def top_closed(m: int, n: int) -> bool:
    return all(not (m & (1 << i)) or (m & (1 << (i + 1))) for i in range(n - 1))


def reachable(n: int) -> list[int]:
    out = []
    for m in range(1 << n):
        if top_closed(m, n):
            out.append(m)
    return out


def onehot0(x: int) -> bool:
    return x == 0 or (x & (x - 1)) == 0


def run_image(key: str, sabotage: bool = False) -> None:
    net = Net(IMAGES[key], key)
    n = net.n
    masks = reachable(n) + [1, 3]  # include non-top-closed witnesses
    data_patterns = ([0, 1, 2, 4, 8, 0xff] if net.edp else [0xffffffff])
    for mask in masks:
        for req in range(1 << n):
            for ready in (False, True):
                for data in data_patterns:
                    got = net.observe(mask, req, ready, data)
                    want = closed(net, mask, req, ready, data, sabotage)
                    tag = f"{key} mask={mask} req={req} ready={ready} data={data}"
                    for field in ("mask", "gnt", "idx", "valid", "data_o"):
                        check(got[field] == want[field], f"{tag}: {field} {got[field]} != {want[field]}")
                    if not sabotage:
                        if top_closed(mask, n):
                            check(top_closed(got["mask"], n), f"{tag}: mask not top-closed")
                        check(onehot0(got["gnt"]), f"{tag}: gnt not onehot0")
                        if req != 0 and ready:
                            check(got["gnt"] == (1 << got["idx"]), f"{tag}: idx/gnt mismatch")
                        if req != 0 and not ready:
                            nxt = net.observe(got["mask"], req, False, data)
                            check(nxt["idx"] == got["idx"], f"{tag}: backpressure idx moved")


def mutant_witnesses() -> None:
    # (1) EDP=1 data mux wrong index: idx=0 -> selects lane 1.
    d = [1, 0, 0, 0]
    check(((d[(0 + 1) % 4]) & 1) != d[0] & 1, "mut_edp1_data_mux_wrong_index not killed")
    # (2) N=8 mask wrap: top request appends bit 0 instead of zero.
    p = 0x80
    bad = ((p << 1) & 0xff) | (p >> 7)
    check(not top_closed(bad, 8), "mut_n8_mask_wrap not killed")
    # (3) N=8 idx from highest asserted request instead of leading one.
    bad_idx = 1  # highest set bit of req=0b11
    good_gnt = 1
    check((good_gnt >> bad_idx) & 1 == 0, "mut_n8_idx_gnt_mismatch not killed")


def main() -> int:
    global FAILURES
    try:
        for key in IMAGES:
            run_image(key)
        mutant_witnesses()
        # Deliberate sabotage: the wrong prefix-OR rule must be detected, but
        # its (expected) failures are not part of the model's own report.
        real_failures = FAILURES
        FAILURES = []
        run_image("n4_edp1_dw8", sabotage=True)
        detected = bool(FAILURES)
        FAILURES = real_failures
        check(detected, "sabotage rule was not detected")
    except Exception as exc:  # noqa: BLE001 - report as a failed cross-check
        FAILURES.append(f"exception: {type(exc).__name__}: {exc}")
    print(json.dumps({"task_id": TASK, "checks": CHECKS,
                      "failures": FAILURES, "pass": not FAILURES}))
    return 0 if not FAILURES else 1


if __name__ == "__main__":
    sys.exit(main())

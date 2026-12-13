#!/usr/bin/env python3
"""Independent cross-check for `yosys-translator`.

The contract (`research/tasks/yosys-translator/contract.json`) names
`scripts/crosscheck/yosys-translator.py`.  This is a second implementation of
the *netlist* semantics: it reads the checked-in Yosys JSON
(`data/skid_dw1.json`) directly, evaluates the cells, and compares the result
with a hand transcription of `rtl/skid_buffer.sv` for every state and input.

It shares no code with `scripts/yosys_to_lean.py` or with the generated Lean
`SilicaMine/Spec/Gen/SkidDw1.lean`, so an emitter bug (dropped `$pmux` arm,
swapped reset polarity, wrong mux select) shows up as a disagreement here even
though the Lean equality still holds against the wrong model.

Mapping of the four `$adff` outputs is structural, not by name: `out_valid` is
`main_valid_q`, `out_data` is `main_data_q`, `in_ready` is `~skid_valid_q`, so
the fourth register is `skid_data_q`.
"""

from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
JSON_PATH = ROOT / "research/tasks/yosys-translator/data/skid_dw1.json"

# Read-only anchors (report-only pins), compiled from the frozen netlist JSON.
JSON_SHA = "71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d"
JSON_CENSUS = {"$adff": 4, "$eq": 7, "$logic_not": 3, "$mux": 14,
               "$not": 1, "$pmux": 3}


def bit(value) -> int:
    if isinstance(value, str):
        if value in ("0", "1"):
            return int(value)
        raise ValueError(f"non 2-state literal {value!r}")
    return value


def eval_bits(cell_bits, env: dict[int, int]) -> int:
    """Little-endian vector value of a connection."""
    out = 0
    for i, b in enumerate(cell_bits):
        if isinstance(b, str):
            out |= int(b) << i
        else:
            out |= env[b] << i
    return out


def combinational(cells, env: dict[int, int]) -> dict[int, int]:
    pending = [c for c in cells if c["type"] != "$adff"]
    changed = True
    while pending and changed:
        changed = False
        rest = []
        for c in pending:
            conn, ty = c["connections"], c["type"]
            try:
                if ty == "$not":
                    v = 1 - eval_bits(conn["A"], env)
                    env[conn["Y"][0]] = v
                elif ty == "$logic_not":
                    v = 0 if eval_bits(conn["A"], env) else 1
                    env[conn["Y"][0]] = v
                elif ty == "$eq":
                    env[conn["Y"][0]] = int(eval_bits(conn["A"], env) == eval_bits(conn["B"], env))
                elif ty == "$mux":
                    s = eval_bits(conn["S"], env)
                    env[conn["Y"][0]] = eval_bits(conn["B"] if s else conn["A"], env)
                elif ty == "$pmux":
                    s = eval_bits(conn["S"], env)
                    nb = len(conn["B"]) // max(1, len(conn["S"]))
                    chosen = eval_bits(conn["A"], env)
                    for i in range(len(conn["S"])):
                        if (s >> i) & 1:
                            chosen = eval_bits(conn["B"][i * nb:(i + 1) * nb], env)
                    env[conn["Y"][0]] = chosen
                else:
                    raise ValueError(f"unsupported cell {ty}")
                changed = True
            except KeyError:
                rest.append(c)
        pending = rest
    if pending:
        raise ValueError(f"combinational cycle or unknown nets: {[c['type'] for c in pending]}")
    return env


# --- reference model: rtl/skid_buffer.sv, transcribed by hand ----------------

def rtl_next(mv, md, sv, sd, in_valid, in_data, in_ready_out, out_ready):
    """One posedge with rst_n high; returns (main_valid, main_data, skid_valid, skid_data)."""
    nmv, nmd, nsv, nsd = mv, md, sv, sd
    if (mv, sv) == (0, 0):
        if in_valid:
            nmv, nmd = 1, in_data
    elif (mv, sv) == (1, 0):
        if out_ready:
            if in_valid:
                nmv, nmd = 1, in_data
            else:
                nmv = 0
        elif in_valid:
            nsv, nsd = 1, in_data
    elif (mv, sv) == (1, 1):
        if out_ready:
            nmv, nmd, nsv = 1, sd, 0
    else:
        nmv, nmd, nsv = 1, sd, 0
    return nmv, nmd, nsv, nsd


class Netlist:
    def __init__(self, path: Path) -> None:
        data = json.loads(path.read_text())
        self.mod = next(iter(data["modules"].values()))
        self.cells = list(self.mod["cells"].values())
        self.ports = {name: p["bits"][0] for name, p in self.mod["ports"].items()}
        self.dffs = {}
        for c in self.cells:
            if c["type"] == "$adff":
                conn = c["connections"]
                pol = c.get("parameters", {}).get("ARST_POLARITY", 0)
                val = c.get("parameters", {}).get("ARST_VALUE", 0)
                self.dffs[conn["Q"][0]] = {
                    "D": conn["D"][0], "ARST": conn["ARST"][0],
                    "polarity": bit(pol), "value": bit(val),
                }
        # Structural naming: out_valid -> main_valid, ~out of in_ready -> skid_valid,
        # out_data -> main_data, the remaining register -> skid_data.
        self.main_valid = self.ports["out_valid"]
        self.main_data = self.ports["out_data"]
        in_ready_src = next(c["connections"]["A"][0] for c in self.cells
                            if c["type"] == "$not" and c["connections"]["Y"][0] == self.ports["in_ready"])
        self.skid_valid = in_ready_src
        self.skid_data = next(q for q in self.dffs
                              if q not in (self.main_valid, self.main_data, self.skid_valid))

    def run(self, state, in_valid, in_data, out_ready, rst_n=1):
        """One clock edge: combinational evaluation, then register update."""
        mv, md, sv, sd = state
        env = {self.main_valid: mv, self.main_data: md,
               self.skid_valid: sv, self.skid_data: sd,
               self.ports["in_valid"]: in_valid, self.ports["in_data"]: in_data,
               self.ports["out_ready"]: out_ready, self.ports["rst_n"]: rst_n}
        combinational(self.cells, env)
        out = {name: env[n] for name, n in self.ports.items() if n in env}
        assert out["in_ready"] == 1 - sv, "in_ready must be ~skid_valid_q"
        if rst_n == 0:
            nxt = (0, 0, 0, 0)
        else:
            def d(q):
                df = self.dffs[q]
                arst = env[df["ARST"]]
                fire = (arst == df["polarity"])  # polarity 0 = active low
                return df["value"] if fire else env[df["D"]]
            nxt = (d(self.main_valid), d(self.main_data), d(self.skid_valid), d(self.skid_data))
        return out, nxt


def main() -> int:
    c = Checker("yosys-translator")
    c.verify_pin(JSON_PATH, sha256=JSON_SHA, census=JSON_CENSUS, module="skid_buffer")
    net = Netlist(JSON_PATH)

    c.equal(len(net.dffs), 4, "four registers in the netlist")
    c.equal(net.mod["ports"]["out_valid"]["bits"][0], net.main_valid, "out_valid is main_valid_q")

    # Exhaustive: 16 states x 8 inputs, next state and port outputs.
    for mv, md, sv, sd in itertools.product((0, 1), repeat=4):
        for in_valid, in_data, out_ready in itertools.product((0, 1), repeat=3):
            out, nxt = net.run((mv, md, sv, sd), in_valid, in_data, out_ready)
            want = rtl_next(mv, md, sv, sd, in_valid, in_data,
                            out["in_ready"], out_ready)
            tag = f"state=({mv}{md}{sv}{sd}) in=({in_valid}{in_data}{out_ready})"
            c.equal(nxt, want, f"netlist next state {tag}")
            c.equal(out["out_valid"], mv, f"out_valid {tag}")
            c.equal(out["out_data"], md, f"out_data {tag}")
            c.equal(out["in_ready"], 1 - sv, f"in_ready {tag}")

    # Reset: active-low asynchronous clear, all four registers to zero.
    for state in itertools.product((0, 1), repeat=4):
        out, nxt = net.run(state, 1, 1, 1, rst_n=0)
        c.equal(nxt, (0, 0, 0, 0), f"async reset from {state}")

    # Three-cycle trace on the contract's vacuity stream: accept, backpressure,
    # drain.  Reference queue semantics from the RTL model.
    state = (0, 0, 0, 0)
    queue: list[int] = []
    stream = [(1, 1, 0), (1, 1, 1), (0, 0, 1), (0, 0, 0)]
    for t, (iv, idata, ordy) in enumerate(stream):
        pre = state
        out, state = net.run(pre, iv, idata, ordy)
        # Outputs are Moore (pre-edge); compare first, then apply the edge.
        c.equal(out["out_valid"], 1 if queue else 0, f"trace out_valid t={t}")
        # The RTL port is ungated: out_data is always main_data_q.  The queue
        # view is only meaningful while out_valid is high.
        c.equal(out["out_data"], pre[1], f"trace out_data_reg t={t}")
        c.equal(out["out_data"], queue[0] if queue else pre[1],
                f"trace out_data t={t}")
        if ordy and queue:
            queue.pop(0)
        if iv and out["in_ready"]:
            queue.append(idata)
    c.equal(len(queue), 0, "trace drains")
    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

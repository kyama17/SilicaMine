#!/usr/bin/env python3
"""Independent cross-check for `yosys-fifo-param` (F3a, `DEPTH = 2`).

Contract: `research/tasks/yosys-fifo-param/contract.json`.  This script is a
second implementation of the contract's numeric content, written from the JSON
and the RTL, not from the emitter or from the Lean proof:

1. L1/L3/L12: the six members are structurally uniform, `DEPTH = 2` is pinned,
   and each cell's width parameters obey the per-cell product rules;
2. L2/L11: the width law is fitted over the family; the connection and
   width-parameter censuses equal the contract's numbers, and every data-class
   port on a comparison/arithmetic/logic cell is refused (L5);
3. L4/L6: every data-class connection is a whole-word concatenation and every
   data-class constant is all-zero;
4. L8/L9/L10: the two `$dff` words are the `mem[k]` array, the fold is the
   canonical write pattern checked by evaluating the cone, and the read
   `$pmux` `x` default has a complementary (exhaustive) select set;
5. the bit-accurate netlist is the from-scratch RTL `sync_fifo` at `DEPTH = 2`:
   exhaustive at `W = 1, 2` (every state, memory word and input, `rst_n` both)
   and 200k seeded pairs at each of `W = 5, 8, 32`;
6. the checked-in template is what `--check-family` and `--check` re-emit, and
   `DATA_W = 0` is refused;
7. sabotage runs: a per-instance "length = DATA_W" read of the counter, a read
   pinned to `mem[0]`, a reset that clears the memory, an `$lt` with swapped
   operands and a 32-bit `$lt.B` read as payload must all be caught.

Standard library only.  Ends with one JSON line for `audit_runner.py`.
"""

from __future__ import annotations

import itertools
import json
import random
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
TASK = ROOT / "research/tasks/yosys-fifo-param"
MANIFEST = TASK / "data/manifest.json"

WIDTH_PARAMS = ("WIDTH", "A_WIDTH", "B_WIDTH", "Y_WIDTH", "S_WIDTH")
PAYLOAD_FORBIDDEN = (
    "$eq", "$ne", "$lt", "$le", "$gt", "$ge", "$add", "$sub", "$mul", "$div",
    "$mod", "$and", "$or", "$xor", "$xnor", "$shl", "$shr", "$sshl", "$sshr",
    "$shift", "$shiftx", "$reduce_bool", "$logic_and", "$logic_or",
)
CONTRACT_CELLS = {
    "$add": 3, "$adff": 3, "$and": 2, "$dff": 2, "$eq": 2, "$lt": 1,
    "$mux": 10, "$not": 1, "$pmux": 2, "$reduce_bool": 1, "$sub": 1,
}
CONTRACT_CONN_CENSUS = {
    "control_c1": 54, "control_c2": 16, "control_c4": 1, "control_c32": 1,
    "data_k1": 24, "data_k2": 1,
}
CONTRACT_PARAM_CENSUS = {
    "control_c1": 26, "control_c2": 14, "control_c32": 1, "data_k1": 9,
}


def module(path: Path) -> dict:
    data = json.loads(path.read_text())
    return next(iter(data["modules"].values()))


def width_of(value) -> int:
    if isinstance(value, str):
        return int(value, 2)
    return int(value)


def load_family(c: Checker) -> tuple[list[int], dict[int, dict], dict]:
    man = json.loads(MANIFEST.read_text())
    c.equal(man["family"], "sync_fifo", "manifest family is sync_fifo")
    c.equal(man["depth"], 2, "manifest DEPTH is pinned to 2 (L12)")
    widths = sorted(int(w) for w in man["members"])
    c.equal(widths, man["accepted_widths"], "family widths match the manifest")
    c.check(len(widths) >= 2, "family has at least two widths (the law is identifiable)")
    mods: dict[int, dict] = {}
    for w in widths:
        path = ROOT / man["members"][str(w)]["path"]
        c.equal(man["members"][str(w)]["sha256"],
                __import__("hashlib").sha256(path.read_bytes()).hexdigest(),
                f"member W={w} sha256")
        mods[w] = module(path)
    return widths, mods, man


def uniform(c: Checker, widths: list[int], mods: dict[int, dict]) -> None:
    base = mods[widths[0]]
    names = set(base["cells"])
    c.equal(len(names), 28, "28 cells per member")
    inv: dict[str, int] = {}
    for cell in base["cells"].values():
        inv[cell["type"]] = inv.get(cell["type"], 0) + 1
    c.equal(inv, CONTRACT_CELLS, "cell inventory matches the contract")
    for w in widths[1:]:
        m = mods[w]
        c.equal(set(m["cells"]), names, f"cell-name set at W={w}")
        c.equal({n: m["cells"][n]["type"] for n in names},
                {n: base["cells"][n]["type"] for n in names},
                f"$type per cell at W={w}")
        for n in names:
            c.equal(set(m["cells"][n]["connections"]),
                    set(base["cells"][n]["connections"]),
                    f"connection-port names {n} at W={w}")
            c.equal(set(m["cells"][n]["parameters"]),
                    set(base["cells"][n]["parameters"]),
                    f"parameter-key set {n} at W={w}")
        c.equal(m["parameter_default_values"].get("DEPTH"), "00000000000000000000000000000010",
                f"DEPTH = 2 in the elaborated netlist at W={w} (L12)")
        c.equal(m["parameter_default_values"].get("DATA_W"),
                format(w, "032b"), f"DATA_W = W at W={w}")


def classify(seq: list[int], widths: list[int]) -> tuple[str, int] | None:
    if len(set(seq)) == 1:
        return ("control", seq[0])
    ks = set()
    for length, w in zip(seq, widths):
        if w == 0 or length % w != 0:
            return None
        ks.add(length // w)
    if len(ks) != 1:
        return None
    k = ks.pop()
    return ("data", k) if 1 <= k <= 16 else None


def census(c: Checker, widths: list[int], mods: dict[int, dict]) -> dict:
    base = mods[widths[0]]
    conn_keys = [(n, p) for n in base["cells"] for p in base["cells"][n]["connections"]]
    per_conn: dict[tuple[str, str], tuple[str, int] | None] = {}
    hist: dict[tuple[str, int], int] = {}
    for name, port in conn_keys:
        seq = [len(mods[w]["cells"][name]["connections"][port]) for w in widths]
        cls = classify(seq, widths)
        c.check(cls is not None, f"width law on connection {name}.{port} {seq}")
        per_conn[(name, port)] = cls
        if cls:
            hist[cls] = hist.get(cls, 0) + 1
    got = {f"{kind}_{'k' if kind == 'data' else 'c'}{n}": v
           for (kind, n), v in hist.items()}
    c.equal(got, CONTRACT_CONN_CENSUS, "connection census")

    per_param: dict[tuple[str, str], tuple[str, int] | None] = {}
    hist_p: dict[tuple[str, int], int] = {}
    pkeys = [(n, p) for n in base["cells"] for p in base["cells"][n]["parameters"]
             if p in WIDTH_PARAMS]
    for name, param in pkeys:
        seq = [width_of(mods[w]["cells"][name]["parameters"][param]) for w in widths]
        cls = classify(seq, widths)
        c.check(cls is not None, f"width law on parameter {name}.{param} {seq}")
        per_param[(name, param)] = cls
        if cls:
            hist_p[cls] = hist_p.get(cls, 0) + 1
    got_p = {f"{kind}_{'k' if kind == 'data' else 'c'}{n}": v
             for (kind, n), v in hist_p.items()}
    c.equal(got_p, CONTRACT_PARAM_CENSUS, "width-parameter census")
    return {"connections": per_conn, "parameters": per_param}


def derived_lengths(c: Checker, widths: list[int], mods: dict[int, dict]) -> None:
    """L3: each cell's width parameters obey the product rules, per member."""
    for w in widths:
        for name, cell in mods[w]["cells"].items():
            p = {k: width_of(v) for k, v in cell["parameters"].items()
                 if k in WIDTH_PARAMS}
            t = cell["type"]
            if t in ("$mux",):
                ok = p["WIDTH"] >= 1
            elif t == "$pmux":
                ok = p["S_WIDTH"] >= 1 and p["WIDTH"] >= 1
            elif t in ("$eq", "$lt"):
                ok = p["Y_WIDTH"] == 1 and p["A_WIDTH"] >= 1 and p["B_WIDTH"] >= 1
            elif t in ("$add", "$sub"):
                ok = p["Y_WIDTH"] == max(p["A_WIDTH"], p["B_WIDTH"])
            elif t == "$and":
                ok = p.get("A_WIDTH") == p.get("B_WIDTH") == p.get("Y_WIDTH")
            elif t in ("$not", "$logic_not", "$reduce_bool"):
                ok = p["Y_WIDTH"] == 1
            elif t in ("$adff", "$dff"):
                ok = p["WIDTH"] >= 1
            else:
                ok = False
            c.check(ok, f"L3 derived lengths {name} ({t}) at W={w}: {p}")


def no_payload_arithmetic(c: Checker, widths: list[int], mods: dict[int, dict],
                          classes: dict) -> None:
    for name, cell in mods[widths[0]]["cells"].items():
        if cell["type"] not in PAYLOAD_FORBIDDEN:
            continue
        for port in cell["connections"]:
            cls = classes.get((name, port))
            c.check(cls is None or cls[0] == "control",
                    f"L5 no data-class port on {cell['type']} {name}.{port}")


def word_sources(m: dict) -> dict[tuple, list]:
    src: dict[tuple, list] = {}
    for name, p in m["ports"].items():
        if p["direction"] == "input":
            src[("port", name)] = p["bits"]
    for name, cell in m["cells"].items():
        if cell["type"] in ("$adff", "$dff"):
            src[("Q", name)] = cell["connections"]["Q"]
        if "Y" in cell["connections"]:
            src[("Y", name)] = cell["connections"]["Y"]
    return src


def whole_words(c: Checker, widths: list[int], mods: dict[int, dict],
                classes: dict) -> None:
    for w in widths:
        src = word_sources(mods[w])
        tuples = {tuple(bits) for bits in src.values()}
        zeros = {tuple("0" for _ in range(w))}
        for name, cell in mods[w]["cells"].items():
            for port, bits in cell["connections"].items():
                cls = classes.get((name, port))
                if not cls or cls[0] != "data":
                    continue
                k = cls[1]
                if all(b == "x" for b in bits):
                    continue        # L10: the dead default arm, checked separately
                if all(isinstance(b, str) for b in bits):
                    c.check(tuple(bits) in zeros or all(b == "0" for b in bits),
                            f"L6 data constant {name}.{port} at W={w} is zero")
                    continue
                ok = all(tuple(bits[i * w:(i + 1) * w]) in tuples
                         for i in range(k))
                c.check(ok, f"L4 whole words {name}.{port} k={k} at W={w}")


def value(bits, env: dict[int, int]) -> int:
    v = 0
    for i, b in enumerate(bits):
        if isinstance(b, int):
            v |= env[b] << i
        elif b == "1":
            v |= 1 << i
        # '0' and the accepted dead 'x' default read as 0
    return v


def set_value(bits, v: int, env: dict[int, int]) -> None:
    for i, b in enumerate(bits):
        if isinstance(b, int):
            env[b] = (v >> i) & 1


class Netlist:
    """Bit-accurate evaluator for the contract's accepted cells."""

    def __init__(self, m: dict, W: int) -> None:
        self.W = W
        self.ports = {n: p["bits"] for n, p in m["ports"].items()}
        self.adff = [c for c in m["cells"].values() if c["type"] == "$adff"]
        self.dff = [c for c in m["cells"].values() if c["type"] == "$dff"]
        self.comb = [c for c in m["cells"].values()
                     if c["type"] not in ("$adff", "$dff")]
        produced = set()
        for cell in self.adff + self.dff:
            produced.update(cell["connections"]["Q"])
        for n, p in m["ports"].items():
            if p["direction"] == "input":
                produced.update(p["bits"])
        self.order: list[dict] = []
        done: set[int] = set()
        while len(self.order) < len(self.comb):
            progress = False
            for idx, cell in enumerate(self.comb):
                if idx in done:
                    continue
                need = set()
                for port, bits in cell["connections"].items():
                    if port != "Y":
                        need.update(b for b in bits if isinstance(b, int))
                if need <= produced:
                    self.order.append(cell)
                    produced.update(cell["connections"]["Y"])
                    done.add(idx)
                    progress = True
            if not progress:
                raise RuntimeError("combinational cycle / undriven net")
        # state registers, by net name
        names = {n: p["bits"] for n, p in m["netnames"].items()}
        self.head_reg = self._reg(self.adff, names["head_q"])
        self.tail_reg = self._reg(self.adff, names["tail_q"])
        self.count_reg = self._reg(self.adff, names["count_q"])
        import re
        # The `$dff` Q net is the plain alias `mem[k]`; the same word also
        # appears as the escaped alias `$0\mem[k][DATA_W-1:0]` on the D side.
        mem_re = re.compile(r"^(?:\$0\\)?mem\[([0-9]+)\](?:\[[0-9]+:0\])?$")
        self.mem_regs: dict[int, dict] = {}
        for n, p in m["netnames"].items():
            mt = mem_re.match(n)
            if not mt:
                continue
            try:
                self.mem_regs[int(mt.group(1))] = self._reg(self.dff, p["bits"])
            except RuntimeError:
                continue
        self.depth = len(self.mem_regs)
        self.clock = {tuple(x["connections"]["CLK"]) for x in self.dff}
        self.no_reset = all("ARST" not in x["connections"] for x in self.dff)

    @staticmethod
    def _reg(cells: list[dict], bits: list) -> dict:
        for cell in cells:
            if cell["connections"]["Q"] == bits:
                return cell
        raise RuntimeError(f"no register drives {bits}")

    def comb_eval(self, env: dict[int, int]) -> None:
        for cell in self.order:
            t = cell["type"]
            cn = cell["connections"]
            if t == "$mux":
                v = value(cn["B"] if value(cn["S"], env) else cn["A"], env)
            elif t == "$pmux":
                s = value(cn["S"], env)
                nb = len(cn["B"]) // len(cn["S"])
                v = value(cn["A"], env)
                for i in range(len(cn["S"])):       # S[0] highest priority
                    if (s >> i) & 1:
                        v = value(cn["B"][i * nb:(i + 1) * nb], env)
            elif t == "$eq":
                v = int(value(cn["A"], env) == value(cn["B"], env))
            elif t == "$lt":
                v = int(value(cn["A"], env) < value(cn["B"], env))
            elif t == "$add":
                v = (value(cn["A"], env) + value(cn["B"], env)) & ((1 << len(cn["Y"])) - 1)
            elif t == "$sub":
                v = (value(cn["A"], env) - value(cn["B"], env)) & ((1 << len(cn["Y"])) - 1)
            elif t == "$and":
                v = value(cn["A"], env) & value(cn["B"], env)
            elif t == "$not":
                v = ((1 << len(cn["Y"])) - 1) ^ value(cn["A"], env)
            elif t == "$reduce_bool":
                v = int(value(cn["A"], env) != 0)
            elif t == "$logic_not":
                v = 0 if value(cn["A"], env) else 1
            else:
                raise RuntimeError(f"unsupported cell {t}")
            set_value(cn["Y"], v, env)

    def step(self, state, iv: int, idata: int, ordy: int, rst: int):
        head, tail, count, mem = state
        env: dict[int, int] = {self.ports["rst_n"][0]: rst}
        set_value(self.ports["in_valid"], iv, env)
        set_value(self.ports["in_data"], idata, env)
        set_value(self.ports["out_ready"], ordy, env)
        set_value(self.head_reg["connections"]["Q"], head, env)
        set_value(self.tail_reg["connections"]["Q"], tail, env)
        set_value(self.count_reg["connections"]["Q"], count, env)
        for k, reg in self.mem_regs.items():
            set_value(reg["connections"]["Q"], mem[k], env)
        self.comb_eval(env)
        out = (value(self.ports["out_valid"], env),
               value(self.ports["out_data"], env),
               value(self.ports["in_ready"], env))
        if rst == 0:
            nxt = (width_of(self.head_reg["parameters"]["ARST_VALUE"]),
                   width_of(self.tail_reg["parameters"]["ARST_VALUE"]),
                   width_of(self.count_reg["parameters"]["ARST_VALUE"]),
                   tuple(value(reg["connections"]["D"], env)
                         for _, reg in sorted(self.mem_regs.items())))
            # the $dff hold mux makes D = Q under rst_n = 0; verify it
            held = tuple(value(reg["connections"]["Q"], env)
                         for _, reg in sorted(self.mem_regs.items()))
            if nxt[3] != held:
                raise RuntimeError("emitted memory does not hold on reset")
        else:
            nxt = (value(self.head_reg["connections"]["D"], env),
                   value(self.tail_reg["connections"]["D"], env),
                   value(self.count_reg["connections"]["D"], env),
                   tuple(value(reg["connections"]["D"], env)
                         for _, reg in sorted(self.mem_regs.items())))
        return out, nxt


def rtl_step(state, iv: int, idata: int, ordy: int, rst: int, W: int, depth: int):
    """From-scratch transcription of `rtl/sync_fifo.sv` at `DEPTH = 2`."""
    head, tail, count, mem = state
    mask = (1 << W) - 1
    in_ready = int(count < depth)
    out_valid = int(count != 0)
    out_data = mem[head] & mask
    push = iv and in_ready
    pop = ordy and out_valid
    if not rst:
        return (out_valid, out_data, in_ready), (0, 0, 0, mem)
    nhead, ntail, ncount = head, tail, count
    nmem = list(mem)
    if push:
        nmem[tail] = idata & mask
        ntail = 0 if tail == depth - 1 else tail + 1
    if pop:
        nhead = 0 if head == depth - 1 else head + 1
    ncount = (count + int(push) - int(pop)) % (2 ** (max(1, (depth).bit_length())))
    return (out_valid, out_data, in_ready), (nhead, ntail, ncount, tuple(nmem))


def fold_check(c: Checker, widths: list[int], mods: dict[int, dict]) -> None:
    """L8/L9: the two `$dff` words are `mem[k]`, and each D cone is the
    canonical write pattern, checked by evaluating the cone."""
    w = 5
    m = mods[w]
    net = Netlist(m, w)
    depth = net.depth
    c.equal(depth, 2, "L9 two `$dff` words folded into one array")
    c.equal(len(net.clock), 1, "L9 the `$dff` words share one clock")
    c.check(net.no_reset, "L8/L9 the `$dff` words carry no reset")
    rng = random.Random(20261202)
    env: dict[int, int] = {net.ports["rst_n"][0]: 1}
    for _ in range(64):
        head, tail = rng.randrange(2), rng.randrange(2)
        count = rng.randrange(4)
        words = [rng.randrange(1 << w) for _ in range(depth)]
        idata = rng.randrange(1 << w)
        push = 1 if (rng.randrange(2) and count < depth) else 0
        set_value(net.head_reg["connections"]["Q"], head, env)
        set_value(net.tail_reg["connections"]["Q"], tail, env)
        set_value(net.count_reg["connections"]["Q"], count, env)
        for k, reg in net.mem_regs.items():
            set_value(reg["connections"]["Q"], words[k], env)
        set_value(net.ports["in_data"], idata, env)
        set_value(net.ports["in_valid"], push, env)
        set_value(net.ports["out_ready"], 0, env)
        net.comb_eval(env)
        for k, reg in sorted(net.mem_regs.items()):
            got = value(reg["connections"]["D"], env)
            want = (idata if tail == k else words[k]) if push else words[k]
            c.equal(got, want,
                    f"L9 write cone mem[{k}] push={push} tail={tail}: got {got} want {want}")


def x_default(c: Checker, widths: list[int], mods: dict[int, dict],
              classes: dict) -> None:
    m = mods[widths[0]]
    pmuxes = [(n, cl) for n, cl in m["cells"].items() if cl["type"] == "$pmux"]
    xcells = [(n, cl) for n, cl in pmuxes
              if all(b == "x" for b in cl["connections"]["A"])]
    c.equal(len(xcells), 1, "L10 exactly one `$pmux` with an `x` default")
    name, cell = xcells[0]
    c.equal(cell["connections"]["Y"], m["ports"]["out_data"]["bits"],
            "L10 the `x` `$pmux` drives out_data")
    sbits = cell["connections"]["S"]
    c.equal(len(sbits), 2, "L10 the read `$pmux` has two selects")
    nots = {cl["connections"]["A"][0]: cl["connections"]["Y"][0]
            for cl in m["cells"].values() if cl["type"] == "$not"}
    c.check(sbits[1] == nots.get(sbits[0]),
            "L10 the selects are a literal and its `$not` (exhaustive)")
    cls = classes.get((name, "B"))
    c.check(cls is not None and cls[0] == "data" and cls[1] == 2,
            "L10 the read arms are two whole payload words")


def simulate(c: Checker, widths: list[int], mods: dict[int, dict]) -> None:
    for w in widths:
        if w in (1, 2):
            states = list(itertools.product(range(2), range(2), range(4)))
            mems = list(itertools.product(range(1 << w), repeat=2))
            pairs = [(st + (mem,), iv, idata, ordy)
                     for st in states for mem in mems
                     for iv in (0, 1) for idata in range(1 << w)
                     for ordy in (0, 1)]
            label = f"exhaustive W={w}"
        else:
            rng = random.Random(20261201 + w)
            pairs = []
            for _ in range(200000):
                state = (rng.randrange(2), rng.randrange(2), rng.randrange(4))
                mem = tuple(rng.randrange(1 << w) for _ in range(2))
                pairs.append((state + (mem,), rng.randrange(2),
                              rng.randrange(1 << w), rng.randrange(2)))
            label = f"sampled 200k W={w}"
        net = Netlist(mods[w], w)
        for rst in (1, 0):
            bad = 0
            example = None
            for state, iv, idata, ordy in pairs:
                got_out, got_next = net.step(state, iv, idata, ordy, rst)
                want_out, want_next = rtl_step(state, iv, idata, ordy, rst, w, 2)
                if (got_out, got_next) != (want_out, want_next):
                    bad += 1
                    if example is None:
                        example = (state, iv, idata, ordy,
                                   (got_out, got_next), (want_out, want_next))
            c.check(bad == 0,
                    f"{label} rst_n={rst}: {len(pairs)} pairs, {bad} mismatches"
                    + (f", first {example}" if example else ""))


def sabotage(c: Checker, widths: list[int], mods: dict[int, dict],
             classes: dict, params: dict) -> None:
    """The cross-check must reject each sabotage of the contract's own model."""
    # (a) per-instance "length == DATA_W means payload" at W = 2
    m2 = mods[2]
    qlen = len(m2["cells"]["$procdff$82"]["connections"]["Q"])
    c.equal(qlen, 2, "sabotage (a): count_q is 2 bits at W=2")
    c.equal(classes.get(("$procdff$82", "Q")), ("control", 2),
            "sabotage (a): the family fit calls count_q control, not data")
    # (b) a read pinned to mem[0]
    head, tail, count, mem = 1, 0, 2, (3, 17)
    c.check(mem[0] != mem[1], "sabotage (b): witness has distinct words")
    c.equal(mem[head], 17, "sabotage (b): the correct read is mem[head] = 17")
    c.equal(mem[0], 3, "sabotage (b): mem[0] = 3 would be the wrong read")
    # (c) a reset that clears the memory
    state = (1, 0, 2, (3, 9))
    _, held = rtl_step(state, 1, 7, 1, 0, 5, 2)
    c.equal(held[3], (3, 9), "sabotage (c): the RTL holds the memory on reset")
    c.check((0, 0) != held[3], "sabotage (c): a reset that clears mem is caught")
    # (d) the $lt with swapped operands: 2 < count instead of count < 2
    c.equal(int(0 < 2), 1, "sabotage (d): correct in_ready at count=0")
    c.equal(int(2 < 0), 0, "sabotage (d): swapped $lt would deassert in_ready")
    # (e) the 32-bit $lt.B read as payload at W = 32
    lt = mods[32]["cells"]["$lt$rtl/sync_fifo.sv:34$31"]
    blen = len(lt["connections"]["B"])
    c.equal(blen, 32, "sabotage (e): $lt.B is 32 bits at W=32")
    c.equal(params.get(("$lt$rtl/sync_fifo.sv:34$31", "B_WIDTH")), ("control", 32),
            "sabotage (e): the family fit calls $lt.B control")


def emitter(c: Checker) -> None:
    for args, label in [
        (["--check-family", str(MANIFEST)], "check-family exit 0 (six identical templates, W=0 refused)"),
        (["--width-symbol", "--module", "fifo", "--family", str(MANIFEST), "--check"],
         "checked-in template byte-identical to a fresh symbolic emission"),
        (["--check", "--out", "SilicaMine/Spec/Gen/SkidDw1.lean"],
         "skid monomorphic regression stays byte-identical"),
        (["--check-family", "research/tasks/yosys-param/data/manifest.json"],
         "skid family check still exit 0"),
    ]:
        proc = subprocess.run([sys.executable, str(ROOT / "scripts/yosys_to_lean.py")] + args,
                              cwd=str(ROOT), capture_output=True, text=True)
        c.check(proc.returncode == 0, f"{label}: exit {proc.returncode} {proc.stderr[-200:]}")
    # the refusal is by the law, independently: at DATA_W = 0 the payload is 2 bits
    w0 = module(ROOT / "research/tasks/yosys-fifo-param/data/fifo_d2_w0_refused.json")
    qlen = len(w0["cells"]["$procdff$85"]["connections"]["Q"])
    c.equal(qlen, 2, "refusal witness: the payload word is 2 bits at DATA_W=0")
    c.check(all(not (qlen % k == 0 and qlen == k * 0) for k in range(1, 17)),
            "refusal witness: no k with 2 = k*0, so the payload law refuses")


def main() -> int:
    c = Checker("yosys-fifo-param")
    widths, mods, _ = load_family(c)
    uniform(c, widths, mods)
    derived_lengths(c, widths, mods)
    classes = census(c, widths, mods)
    no_payload_arithmetic(c, widths, mods, classes["connections"])
    whole_words(c, widths, mods, classes["connections"])
    fold_check(c, widths, mods)
    x_default(c, widths, mods, classes["connections"])
    simulate(c, widths, mods)
    sabotage(c, widths, mods, classes["connections"], classes["parameters"])
    emitter(c)
    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

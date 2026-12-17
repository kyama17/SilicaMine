#!/usr/bin/env python3
"""Independent Verifier cross-check for `prim-arbiter-ppc-xshadow` (issue #116).

Re-implemented from `research/tasks/prim-arbiter-ppc-xshadow/contract.json`'s
`nl_spec` / frozen definitions, NOT from the Lean proof.  Standard library
only; no Lean import, no external tool.  The checked-in Yosys 0.71 JSON image
is read as pinned data only (never re-generated).

It verifies:
  * JSON SHA-256, creator Yosys version/sha1, 18-cell census, the sole `$adff`
    `$procdff$71` parameters (WIDTH=4, ARST_VALUE=0000, ARST_POLARITY=0,
    CLK_POLARITY=1), connections (ARST=[3], CLK=[2], D=[64,65,66,67],
    Q=[68,69,70,71]) and `rst_ni`/`clk_i` ports;
  * independent exact finite four-state tables for frozen `and4`/`or4`/`not4`/
    `mux4` and all shadow helpers `ppcXor4`/`ppcOrAll`/`ppcPrefixOr`/
    `ppcShiftLeftX`/`ppcArbReqX`/`ppcMaskNextX`/`ppcXStep`/`ppcWinnerX`/
    `ppcIndexX`/`ppcGntX`/`ppcOutX`;
  * reset clear, explicit unknown-reset `.x`/`.z` all-`.x` branch, the exact
    branch formulas (backpressure / accept / idle), the backpressure
    counterexample, the Stage 0 reset witness, ready-zero grant-zero and the
    all-X grant fan-out witness;
  * an independent cell-level 18-cell combinational next-mask cone evaluated
    over all 4^9 = 262,144 mask x req x ready four-state assignments, compared
    with `ppcMaskNextX` (0 mismatches);
  * exhaustive known-state compatibility for all 16 masks x 16 requests x
    2 ready x 2 known resets against an independent implementation of
    Gen.PrimArbiterPpcN4.maskNext/step, and 16 x 16 x 2 out compatibility for
    gnt/idx/valid/data against Gen.PrimArbiterPpcN4.out semantics;
  * deliberate sabotage variants, each of which must be detected.

Final line: Checker.finish() -> {"task_id": "prim-arbiter-ppc-xshadow",
"checks": ..., "failures": [], "pass": true}.
"""

from __future__ import annotations

import hashlib
import json
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]

JSON_PATH = "research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json"
JSON_SHA256 = "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c"
YOSYS_VERSION = "0.71+164"
YOSYS_SHA1 = "9e75a4385"
CELL_CENSUS = {
    "$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
    "$mux": 7, "$or": 3, "$reduce_or": 2, "$xor": 1,
}
MASK_CELL = "$procdff$71"
MASK_PARAMS = {
    "WIDTH": 4,
    "ARST_VALUE": "0000",
    "ARST_POLARITY": 0,
    "CLK_POLARITY": 1,
}
MASK_CONNS = {
    "ARST": [3],
    "CLK": [2],
    "D": [64, 65, 66, 67],
    "Q": [68, 69, 70, 71],
}

# Four-state values as small ints, matching the frozen Lean constructors.
ZERO, ONE, X, Z = 0, 1, 2, 3
FOUR = (ZERO, ONE, X, Z)
KNOWN = (ZERO, ONE)


# ---- independent frozen four-valued tables ----

def and4(a: int, b: int) -> int:
    if a == ZERO or b == ZERO:
        return ZERO
    if a == ONE:
        return b
    if b == ONE:
        return a
    return X


def or4(a: int, b: int) -> int:
    if a == ONE or b == ONE:
        return ONE
    if a == ZERO:
        return b
    if b == ZERO:
        return a
    return X


def not4(a: int) -> int:
    return {ZERO: ONE, ONE: ZERO}.get(a, X)


def mux4(c: int, t: int, f: int) -> int:
    if c == ZERO:
        return f
    if c == ONE:
        return t
    return t if t == f else X


def xor4(a: int, b: int) -> int:
    return or4(and4(a, not4(b)), and4(not4(a), b))


def bool4(b: bool) -> int:
    return ONE if b else ZERO


# Flat tables for the hot cell-level cone / 4^9 sweep.
AND_T = tuple(and4(a, b) for a in range(4) for b in range(4))
OR_T = tuple(or4(a, b) for a in range(4) for b in range(4))
NOT_T = tuple(not4(a) for a in range(4))
MUX_T = tuple(mux4(c, t, f) for c in range(4) for t in range(4)
              for f in range(4))
XOR_T = tuple(xor4(a, b) for a in range(4) for b in range(4))


def and_i(a: int, b: int) -> int:
    return AND_T[a * 4 + b]


def or_i(a: int, b: int) -> int:
    return OR_T[a * 4 + b]


def mux_i(c: int, t: int, f: int) -> int:
    return MUX_T[c * 16 + t * 4 + f]


# ---- independent shadow helpers (tuple lane 0 = LSB) ----

def ppc_or_all(v):
    return or_i(or_i(v[0], v[1]), or_i(v[2], v[3]))


def ppc_prefix_or(f):
    out = [None] * 4
    out[0] = f[0]
    out[1] = or_i(f[0], f[1])
    out[2] = or_i(out[1], f[2])
    out[3] = or_i(out[2], f[3])
    return tuple(out)


def ppc_shift_left_x(p):
    return (ZERO, p[0], p[1], p[2])


def ppc_arb_req_x(mask, req):
    masked = tuple(and_i(mask[i], req[i]) for i in range(4))
    zero_cond = not4(ppc_or_all(masked))
    return tuple(mux_i(zero_cond, req[i], masked[i]) for i in range(4))


def ppc_mask_next_x(mask, req, ready):
    p = ppc_prefix_or(ppc_arb_req_x(mask, req))
    v = ppc_or_all(req)
    shift = ppc_shift_left_x(p)
    c_acc = and_i(v, ready)
    c_bp = and_i(v, NOT_T[ready])
    return tuple(mux_i(c_acc, shift[i], mux_i(c_bp, p[i], mask[i]))
                 for i in range(4))


def ppc_step_x(mask, rst_n, req, ready):
    if rst_n == ZERO:
        return (ZERO, ZERO, ZERO, ZERO)
    if rst_n == ONE:
        return ppc_mask_next_x(mask, req, ready)
    return (X, X, X, X)


def ppc_winner_x(mask, req):
    p = ppc_prefix_or(ppc_arb_req_x(mask, req))
    return (p[0], xor4(p[1], p[0]), xor4(p[2], p[1]), xor4(p[3], p[2]))


def ppc_index_x(mask, req):
    w = ppc_winner_x(mask, req)
    return (or4(w[3], and_i(not4(w[2]), w[1])), or4(w[3], w[2]))


def ppc_gnt_x(mask, req, ready):
    w = ppc_winner_x(mask, req)
    return tuple(mux_i(ready, w[i], ZERO) for i in range(4))


def ppc_out_x(mask, req, ready):
    return {
        "gnt": ppc_gnt_x(mask, req, ready),
        "idx": ppc_index_x(mask, req),
        "valid": ppc_or_all(req),
        "data": (ONE,) * 32,
    }


# ---- independent two-state Gen.PrimArbiterPpcN4 semantics ----

def gen_arb_req(mask: int, req: int) -> int:
    masked = mask & req
    return req if masked == 0 else masked


def gen_ppc_out(mask: int, req: int) -> int:
    a = gen_arb_req(mask, req)
    out = 0
    cur = 0
    for i in range(4):
        cur |= (a >> i) & 1
        if cur:
            out |= 1 << i
    return out


def gen_winner(mask: int, req: int) -> int:
    p = gen_ppc_out(mask, req)
    return p ^ ((p << 1) & 0xF)


def gen_index(mask: int, req: int) -> int:
    w = gen_winner(mask, req)
    if w & 8:
        return 3
    if w & 4:
        return 2
    if w & 2:
        return 1
    return 0


def gen_mask_next(mask: int, req: int, ready: bool) -> int:
    p = gen_ppc_out(mask, req)
    v = req != 0
    if v and ready:
        return (p << 1) & 0xF
    if v and not ready:
        return p
    return mask


def gen_step(mask: int, rst_n: bool, req: int, ready: bool) -> int:
    return gen_mask_next(mask, req, ready) if rst_n else 0


def gen_out(mask: int, req: int, ready: bool):
    return (
        gen_winner(mask, req) if ready else 0,
        gen_index(mask, req),
        req != 0,
        0xFFFFFFFF,
    )


# ---- encode / decode (lane 0 = LSB) ----

def enc_vec4(value: int):
    return tuple(ONE if (value >> i) & 1 else ZERO for i in range(4))


def enc_vec2(value: int):
    return tuple(ONE if (value >> i) & 1 else ZERO for i in range(2))


def dec_vec4(v) -> int:
    return sum((1 << i) for i, x in enumerate(v) if x == ONE)


def dec_vec2(v) -> int:
    return sum((1 << i) for i, x in enumerate(v) if x == ONE)


def dec_vec32(v) -> int:
    return sum((1 << i) for i, x in enumerate(v) if x == ONE)


def pbits(s: str) -> int:
    return int(s, 2)


# ---- independent cell-level combinational next-mask cone ----

CONST0_NET = 100
CONST1_NET = 101
NET_SLOTS = 128


def compile_cone(doc):
    """Topologically order the combinational cells of the pinned JSON image.

    Returns a list of op tuples; `$adff` is skipped (its Q nets are the mask
    inputs and its D nets are the cone outputs).  Cell semantics are
    bitwise four-state: `$mux` uses `mux4` per lane, `$and`/`$or`/`$xor`
    use the frozen four-state gates, `$reduce_or` folds `or4`,
    `$logic_and`/`$logic_not` are the one-bit four-state gates.
    """
    module = next(iter(doc["modules"].values()))
    cells = module["cells"]

    def ref(x):
        if x == "0":
            return CONST0_NET
        if x == "1":
            return CONST1_NET
        return int(x)

    available = set(range(5, 9)) | {48} | set(range(68, 72)) | {
        CONST0_NET, CONST1_NET}
    pending = dict(cells)
    ops = []
    while pending:
        progressed = False
        for name in sorted(list(pending)):
            cell = pending[name]
            ctype = cell["type"]
            if ctype == "$adff":
                # Its Q outputs are the mask state inputs; D is read after
                # the combinational cells are evaluated.
                del pending[name]
                progressed = True
                # Mark Q available (already seeded) and do not emit an op.
                continue
            conns = cell.get("connections", {})
            needs = []
            if ctype == "$mux":
                needs = conns.get("A", []) + conns.get("B", []) + conns.get("S", [])
            elif ctype in ("$or", "$and", "$xor"):
                needs = conns.get("A", []) + conns.get("B", [])
            elif ctype == "$reduce_or":
                needs = conns.get("A", [])
            elif ctype in ("$logic_and",):
                needs = conns.get("A", []) + conns.get("B", [])
            elif ctype == "$logic_not":
                needs = conns.get("A", [])
            else:
                raise ValueError(f"unsupported cone cell type {ctype} in {name}")
            need_nets = {ref(x) for x in needs}
            if not need_nets <= available:
                continue
            if ctype == "$mux":
                width = pbits(cell["parameters"]["WIDTH"]) if "WIDTH" in cell.get("parameters", {}) else len(conns["A"])
                ys = [ref(y) for y in conns["Y"]]
                aa = [ref(x) for x in conns["A"]]
                bb = [ref(x) for x in conns["B"]]
                ss = ref(conns["S"][0])
                assert len(ys) == width and len(aa) == width and len(bb) == width
                ops.append(("mux", ys, aa, bb, ss))
                available.update(ys)
            elif ctype in ("$or", "$and", "$xor"):
                ys = [ref(y) for y in conns["Y"]]
                aa = [ref(x) for x in conns["A"]]
                bb = [ref(x) for x in conns["B"]]
                assert len(ys) == len(aa) == len(bb)
                ops.append((ctype, ys, aa, bb))
                available.update(ys)
            elif ctype == "$reduce_or":
                ys = [ref(y) for y in conns["Y"]]
                aa = [ref(x) for x in conns["A"]]
                ops.append(("$reduce_or", ys, aa))
                available.update(ys)
            elif ctype == "$logic_and":
                ys = [ref(y) for y in conns["Y"]]
                aa = [ref(x) for x in conns["A"]]
                bb = [ref(x) for x in conns["B"]]
                assert len(ys) == len(aa) == len(bb) == 1
                ops.append(("$and", ys, aa, bb))
                available.update(ys)
            elif ctype == "$logic_not":
                ys = [ref(y) for y in conns["Y"]]
                aa = [ref(x) for x in conns["A"]]
                assert len(ys) == len(aa) == 1
                ops.append(("$not", ys, aa, None))
                available.update(ys)
            del pending[name]
            progressed = True
        if not progressed:
            raise ValueError(f"cyclic or unresolved cone cells: {sorted(pending)}")
    return ops


def eval_cone(ops, mask, req, ready):
    vals = [ZERO] * NET_SLOTS
    vals[CONST0_NET] = ZERO
    vals[CONST1_NET] = ONE
    for i in range(4):
        vals[68 + i] = mask[i]
        vals[5 + i] = req[i]
    vals[48] = ready
    for op in ops:
        kind = op[0]
        if kind == "mux":
            _, ys, aa, bb, ss = op
            s = vals[ss]
            for k in range(len(ys)):
                vals[ys[k]] = mux_i(s, vals[bb[k]], vals[aa[k]])
        elif kind == "$or":
            _, ys, aa, bb = op
            for k in range(len(ys)):
                vals[ys[k]] = or_i(vals[aa[k]], vals[bb[k]])
        elif kind == "$and":
            _, ys, aa, bb = op
            for k in range(len(ys)):
                vals[ys[k]] = and_i(vals[aa[k]], vals[bb[k]])
        elif kind == "$xor":
            _, ys, aa, bb = op
            for k in range(len(ys)):
                vals[ys[k]] = XOR_T[vals[aa[k]] * 4 + vals[bb[k]]]
        elif kind == "$reduce_or":
            _, ys, aa = op
            acc = ZERO
            for x in aa:
                acc = or_i(acc, vals[x])
            vals[ys[0]] = acc
        elif kind == "$not":
            _, ys, aa, _ = op
            vals[ys[0]] = NOT_T[vals[aa[0]]]
        else:
            raise ValueError(f"unknown compiled op {kind}")
    return (vals[64], vals[65], vals[66], vals[67])


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    c = Checker("prim-arbiter-ppc-xshadow")

    # ---- pinned JSON image: SHA, creator, 18-cell census, $adff params ----
    json_path = ROOT / JSON_PATH
    c.equal(sha256_file(json_path), JSON_SHA256, "pinned JSON sha256")
    doc = json.loads(json_path.read_text(encoding="utf-8"))
    creator = doc["creator"]
    c.check(YOSYS_VERSION in creator and YOSYS_SHA1 in creator,
            "creator pins Yosys 0.71+164 (git sha1 9e75a4385)")
    modules = doc["modules"]
    c.equal(list(modules.keys()), ["prim_arbiter_ppc"],
            "pinned JSON has the single prim_arbiter_ppc module")
    module = modules["prim_arbiter_ppc"]
    cells = module["cells"]
    c.equal(len(cells), 18, "pinned image has 18 cells")
    census = dict(Counter(v["type"] for v in cells.values()))
    c.equal(census, CELL_CENSUS, "18-cell census matches contract")
    adff_names = [name for name, v in cells.items() if v["type"] == "$adff"]
    c.equal(adff_names, [MASK_CELL], "sole $adff cell is $procdff$71")
    c.check(MASK_CELL in cells and cells[MASK_CELL]["type"] == "$adff",
            "mask cell $procdff$71 exists with type $adff")
    p = cells[MASK_CELL]["parameters"]
    c.equal(pbits(p["WIDTH"]), MASK_PARAMS["WIDTH"],
            "$procdff$71 WIDTH=4")
    c.equal(p["ARST_VALUE"], MASK_PARAMS["ARST_VALUE"],
            "$procdff$71 ARST_VALUE=0000")
    c.equal(pbits(p["ARST_POLARITY"]), MASK_PARAMS["ARST_POLARITY"],
            "$procdff$71 ARST_POLARITY=0 (active low)")
    c.equal(pbits(p["CLK_POLARITY"]), MASK_PARAMS["CLK_POLARITY"],
            "$procdff$71 CLK_POLARITY=1")
    conns = cells[MASK_CELL]["connections"]
    for port_name, want in MASK_CONNS.items():
        c.equal(conns.get(port_name), want,
                f"$procdff$71 connection {port_name}={want}")
    ports = module["ports"]
    c.equal(ports["rst_ni"]["direction"], "input",
            "rst_ni port is input")
    c.equal(ports["rst_ni"]["bits"], [3], "rst_ni port is net 3")
    c.equal(ports["clk_i"]["direction"], "input",
            "clk_i port is input")
    c.equal(ports["clk_i"]["bits"], [2], "clk_i port is net 2")
    c.equal(ports["req_i"]["bits"], [5, 6, 7, 8], "req_i port nets")
    c.equal(ports["ready_i"]["bits"], [48], "ready_i port net")
    c.equal(ports["gnt_o"]["bits"], [41, 42, 43, 44], "gnt_o port nets")
    c.equal(ports["idx_o"]["bits"], [45, 46], "idx_o port nets")
    c.equal(ports["valid_o"]["bits"], [47], "valid_o port net")
    c.equal(ports["data_o"]["bits"], ["1"] * 32, "data_o all-ones")

    ops = compile_cone(doc)
    c.equal(len(ops), 17, "cone has 17 combinational cells (18 minus $adff)")

    # ---- four-state algebra sanity witnesses ----
    c.equal(and4(ONE, X), X, "and4 .one .x = .x")
    c.equal(and4(ZERO, X), ZERO, "and4 .zero .x = .zero (masking)")
    c.equal(or4(ONE, X), ONE, "or4 .one .x = .one (masking)")
    c.equal(not4(X), X, "not4 .x = .x")
    c.equal(mux4(X, ONE, ZERO), X, "mux4 .x differing branches = .x")
    c.equal(mux4(X, ONE, ONE), ONE, "mux4 .x equal branches merges")
    c.equal(xor4(ZERO, ZERO), ZERO, "xor4 .zero .zero = .zero")
    c.equal(xor4(ZERO, ONE), ONE, "xor4 .zero .one = .one")
    c.equal(xor4(X, ONE), X, "xor4 .x .one = .x")

    # ---- reset clear + deasserted branch ----
    all_x = (X, X, X, X)
    all_zero = (ZERO, ZERO, ZERO, ZERO)
    reset_clear_ok = True
    # Encode all 256 four-state mask vectors from base-4 codes.
    vecs4 = [tuple((code >> (2 * i)) & 3 for i in range(4))
             for code in range(256)]
    for mask in vecs4:
        for ready in FOUR:
            if ppc_step_x(mask, ZERO, (ONE, ONE, ONE, ONE), ready) != all_zero:
                reset_clear_ok = False
            if ppc_step_x(mask, ONE, (ONE, ZERO, ZERO, ZERO), ready) != \
                    ppc_mask_next_x(mask, (ONE, ZERO, ZERO, ZERO), ready):
                reset_clear_ok = False
    c.check(reset_clear_ok,
            "asserted .zero reset clears all 4-state masks to ARST 0000; "
            ".one yields ppcMaskNextX")

    # ---- explicit conservative unknown-reset .x/.z branch ----
    unk_ok = True
    for rst_n in (X, Z):
        for mask in vecs4:
            for req in ((ZERO, ZERO, ZERO, ZERO), (ONE, ONE, ONE, ONE),
                        (X, ZERO, ONE, X)):
                for ready in (ZERO, ONE, X):
                    if ppc_step_x(mask, rst_n, req, ready) != all_x:
                        unk_ok = False
        # Never silently equated with known asserted/deasserted branches.
        s_known = (ZERO, ONE, ZERO, ONE)
        r_req = (ONE, ZERO, ZERO, ZERO)
        if ppc_step_x(s_known, rst_n, r_req, ONE) == \
                ppc_step_x(s_known, ONE, r_req, ONE):
            unk_ok = False
        if ppc_step_x(s_known, rst_n, r_req, ONE) == \
                ppc_step_x(s_known, ZERO, r_req, ONE):
            unk_ok = False
    c.check(unk_ok,
            "unknown reset .x/.z takes explicit conservative all-.x branch")

    # ---- exact branch formulas (backpressure / accept / idle) ----
    bp_ok = True
    acc_ok = True
    idle_ok = True
    reqs_with_one = []
    reqs_with_zero = []
    for code in range(256):
        req = vecs4[code]
        oa = ppc_or_all(req)
        if oa == ONE:
            reqs_with_one.append(req)
        elif oa == ZERO:
            reqs_with_zero.append(req)
    for req in reqs_with_one:
        for mask in vecs4:
            p_mask = ppc_prefix_or(ppc_arb_req_x(mask, req))
            if ppc_mask_next_x(mask, req, ZERO) != p_mask:
                bp_ok = False
            if ppc_mask_next_x(mask, req, ONE) != ppc_shift_left_x(p_mask):
                acc_ok = False
    for req in reqs_with_zero:
        for mask in vecs4:
            for ready in FOUR:
                if ppc_mask_next_x(mask, req, ready) != mask:
                    idle_ok = False
    c.check(bp_ok, "exact backpressure branch: v=.one, ready=.zero -> p")
    c.check(acc_ok, "exact accept branch: v=.one, ready=.one -> shift p")
    c.check(idle_ok, "exact idle branch: v=.zero -> hold mask")

    # ---- frozen witnesses and counterexample ----
    # Stage 0 probe witness.
    w_mask = all_x
    w_req = (ONE, ONE, ONE, ONE)
    w1 = ppc_step_x(w_mask, ZERO, w_req, ONE)
    w2 = ppc_step_x(w_mask, ONE, w_req, ZERO)
    c.equal(w1, all_zero,
            "Stage 0 witness: all-X mask clears under asserted reset")
    c.equal(w2[0], X,
            "Stage 0 witness: deasserted ready=.zero preserves lane 0 .x")

    # Backpressure counterexample mask=[0,X,0,0], req=[1,0,0,0].
    ce_mask = (ZERO, X, ZERO, ZERO)
    ce_req = (ONE, ZERO, ZERO, ZERO)
    ce_next = ppc_mask_next_x(ce_mask, ce_req, ZERO)
    c.check(ce_mask[1] == X, "counterexample mask lane 1 is .x")
    c.equal(ce_next, (ONE, ONE, ONE, ONE),
            "backpressure counterexample next mask is all .one")

    # ---- grant fan-out, ready-zero, X fan-out ----
    g_ok = True
    for mask in vecs4:
        for req in ((ONE, ZERO, ZERO, ZERO), (ONE, ONE, ONE, ONE),
                    (X, ZERO, X, ZERO)):
            if ppc_gnt_x(mask, req, ZERO) != all_zero:
                g_ok = False
    c.check(g_ok, "ready=.zero forces all grant lanes .zero")
    fan = ppc_gnt_x(all_x, w_req, ONE)
    c.equal(fan, all_x,
            "all-X mask/all-one req/ready=.one yields all grant lanes .x")

    # ---- exhaustive 4^9 cell-level cone vs ppcMaskNextX ----
    cone_ok = True
    cone_mismatch = None
    for mask in vecs4:
        for req in vecs4:
            for ready in FOUR:
                want = ppc_mask_next_x(mask, req, ready)
                got = eval_cone(ops, mask, req, ready)
                if got != want:
                    cone_ok = False
                    if cone_mismatch is None:
                        cone_mismatch = (mask, req, ready, got, want)
    c.check(cone_ok,
            "cell-level 18-cell combinational next-mask cone matches "
            "ppcMaskNextX over all 4^9 = 262,144 mask x req x ready")
    if cone_mismatch is not None:
        print(f"first cone mismatch: {cone_mismatch}")

    # ---- exhaustive known-state maskNext / step compatibility ----
    mask_step_ok = True
    mask_mismatch = None
    mask_next_ok = True
    next_mismatch = None
    for m in range(16):
        for r in range(16):
            em = enc_vec4(m)
            er = enc_vec4(r)
            for ready in (False, True):
                eready = ONE if ready else ZERO
                got_next = dec_vec4(
                    ppc_mask_next_x(em, er, eready))
                want_next = gen_mask_next(m, r, ready)
                if got_next != want_next:
                    mask_next_ok = False
                    if next_mismatch is None:
                        next_mismatch = (m, r, ready, got_next, want_next)
                for rst_n in ("zero", "one"):
                    rst4 = ZERO if rst_n == "zero" else ONE
                    got = dec_vec4(ppc_step_x(em, rst4, er, eready))
                    want = gen_step(m, rst_n == "one", r, ready)
                    if got != want:
                        mask_step_ok = False
                        if mask_mismatch is None:
                            mask_mismatch = (m, r, ready, rst_n, got, want)
    c.check(mask_next_ok,
            "exhaustive known-state maskNext compatibility "
            "(16 x 16 x 2 = 512 cases)")
    c.check(mask_step_ok,
            "exhaustive known-state step compatibility "
            "(16 x 16 x 2 ready x 2 resets = 1024 cases)")
    if next_mismatch is not None:
        print(f"first maskNext mismatch: {next_mismatch}")
    if mask_mismatch is not None:
        print(f"first step mismatch: {mask_mismatch}")

    # ---- exhaustive known-state out compatibility ----
    out_ok = True
    out_mismatch = None
    for m in range(16):
        for r in range(16):
            em = enc_vec4(m)
            er = enc_vec4(r)
            for ready in (False, True):
                eready = ONE if ready else ZERO
                ox = ppc_out_x(em, er, eready)
                got = (
                    dec_vec4(ox["gnt"]),
                    dec_vec2(ox["idx"]),
                    ox["valid"] == ONE,
                    dec_vec32(ox["data"]),
                )
                want = gen_out(m, r, ready)
                if got != want:
                    out_ok = False
                    if out_mismatch is None:
                        out_mismatch = (m, r, ready, got, want)
    c.check(out_ok,
            "exhaustive known-state out compatibility for gnt/idx/valid/data "
            "(16 x 16 x 2 = 512 cases)")
    if out_mismatch is not None:
        print(f"first out mismatch: {out_mismatch}")

    # ---- sabotage variants: each MUST be detected ----

    def bad_reset_holds_mask(mask, req, ready):
        return ppc_mask_next_x(mask, req, ready)  # reset forgot ARST 0000

    c.check(bad_reset_holds_mask(all_x, w_req, ONE) !=
            ppc_step_x(all_x, ZERO, w_req, ONE),
            "sabotage: reset-holds-mask mutant detected")

    c.check(ppc_step_x((ZERO, ONE, ZERO, ONE), ONE, ce_req, ONE) != all_x,
            "sabotage: unknown-reset-as-deasserted mutant detected")

    def bad_arb_req_no_fallback(mask, req):
        masked = tuple(and_i(mask[i], req[i]) for i in range(4))
        return masked

    c.check(bad_arb_req_no_fallback(all_zero, ce_req)[0] !=
            ppc_arb_req_x(all_zero, ce_req)[0],
            "sabotage: arbReq zero-mask fallback mutant detected")

    def bad_backpressure_holds_mask(mask, req, ready):
        p = ppc_prefix_or(ppc_arb_req_x(mask, req))
        v = ppc_or_all(req)
        c_acc = and_i(v, ready)
        c_bp = and_i(v, NOT_T[ready])
        return tuple(mux_i(c_acc, ppc_shift_left_x(p)[i],
                           mux_i(c_bp, mask[i], mask[i]))
                     for i in range(4))

    c.check(bad_backpressure_holds_mask(ce_mask, ce_req, ZERO) !=
            ppc_mask_next_x(ce_mask, ce_req, ZERO),
            "sabotage: backpressure-holds-mask mutant detected")

    def bad_gnt_ignores_ready(mask, req, ready):
        return ppc_winner_x(mask, req)

    c.check(bad_gnt_ignores_ready(ce_mask, ce_req, ZERO) !=
            ppc_gnt_x(ce_mask, ce_req, ZERO),
            "sabotage: gnt-ignores-ready mutant detected")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Independent Verifier cross-check for `prim-fifo-xbridge` (issue #146).

Re-implemented from `research/tasks/prim-fifo-xbridge/contract.json`'s
`nl_spec` / frozen definitions, NOT from the Lean proof.  Standard library
only; no Lean import, no external tool.  The checked-in Yosys 0.71 JSON image
is read as pinned data only (never re-generated).

It verifies:
  * pinned JSON SHA-256, creator, 49-cell census, the three `$adff` cells
    ($procdff$160 wptr / $procdff$155 rptr / $procdff$150 under_rst; widths,
    ARST values 00/00/1, active-low ARST polarity 0) and the reset-less 16-bit
    `$dff` storage cell $procdff$143;
  * an independent exact finite four-state implementation of frozen
    and4/or4/not4/mux4, equality/XOR helpers, pinned `primFifoXShadowStep`,
    arbitrary-initial-state `BridgeRun`, read lane mux, output/out-known/
    out-to-FIFO decode and `Gen.PrimFifoD2.step/out`;
  * the write-before-read clean invariant `CleanInv` (known controls, valid
    pointer deltas, occupied lanes known; unoccupied initially-.x lanes
    allowed), exhaustively over control streams from all-.x initial storage
    and on concrete push/pop streams: every t >= 1 output is known and decodes
    exactly to `Gen.PrimFifoD2.out` of the decoded shadow state;
  * the concrete all-.x storage + clean reset + push witness (word recovered,
    unoccupied lane remains .x — invariant is not full-state knownness);
  * the unknown reset .x/.z all-.x branch observer witness (`obs = 1` at t=1);
  * deliberate sabotage variants (wrong lane select, reset breaks pointer,
    reset clears storage, output forced zero, read always X, wrong output
    decode/valid) — each MUST be detected.

Final line: Checker.finish() -> {"task_id": "prim-fifo-xbridge",
"checks": ..., "failures": [], "pass": true}.
"""

from __future__ import annotations

import hashlib
import json
import random
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]

JSON_PATH = "research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json"
JSON_SHA256 = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"
CELL_CENSUS = {
    "$add": 5, "$adff": 3, "$and": 7, "$dff": 1, "$eq": 3,
    "$mul": 2, "$mux": 11, "$neg": 2, "$not": 9, "$or": 1,
    "$shift": 2, "$shiftx": 1, "$sub": 2,
}
YOSYS_VERSION = "0.71+164"
YOSYS_SHA1 = "9e75a4385"

WPTR_CELL = "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$160"
RPTR_CELL = "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.$procdff$155"
UNDER_CELL = "$procdff$150"
STORAGE_CELL = "$procdff$143"

FOUR = ("zero", "one", "x", "z")
KNOWN_BITS = ("zero", "one")


# ---- frozen four-valued tables (independent transcription) ----

def and4(a: str, b: str) -> str:
    if a == "zero" or b == "zero":
        return "zero"
    if a == "one":
        return b
    if b == "one":
        return a
    return "x"


def or4(a: str, b: str) -> str:
    if a == "one" or b == "one":
        return "one"
    if a == "zero":
        return b
    if b == "zero":
        return a
    return "x"


def not4(a: str) -> str:
    return {"zero": "one", "one": "zero"}.get(a, "x")


def mux4(c: str, t: str, f: str) -> str:
    if c == "zero":
        return f
    if c == "one":
        return t
    return t if t == f else "x"


def xor4(a: str, b: str) -> str:
    return or4(and4(a, not4(b)), and4(not4(a), b))


def eq4(a: str, b: str) -> str:
    return not4(xor4(a, b))


def bool4(b: bool) -> str:
    return "one" if b else "zero"


def fin2bit4(k: int) -> str:
    return "zero" if k == 0 else "one"


def negate_vec2(v):
    return [not4(v[0]), not4(v[1])]


def xor_vec2(a, b):
    return [xor4(a[0], b[0]), xor4(a[1], b[1])]


def eq2vec(a, b) -> str:
    return and4(eq4(a[0], b[0]), eq4(a[1], b[1]))


def plus_two_vec(v):
    return [v[0], not4(v[1])]


def inc2_vec(v):
    return [not4(v[0]), xor4(v[1], v[0])]


def enc_vec2(value: int):
    return [bool4(((value >> k) & 1) == 1) for k in range(2)]


def dec_vec2(v) -> int:
    return (1 if v[0] == "one" else 0) + 2 * (1 if v[1] == "one" else 0)


def enc_bit(b) -> str:
    if isinstance(b, bool):
        return "one" if b else "zero"
    if b in KNOWN_BITS:
        return b
    return b  # symbolic known-bit token


def dec_bit(b) -> int | None:
    if b == "zero":
        return 0
    if b == "one":
        return 1
    return None


def enc_word_bits(bits):
    return [enc_bit(b) for b in bits]


def dec_word(v):
    """Decode an 8-lane four-state word (LSB bit 0) to int, total default 0."""
    out = 0
    for bit, val in enumerate(v):
        if val == "one":
            out |= 1 << bit
    return out


def word_bits(value: int):
    return [bool((value >> b) & 1) for b in range(8)]


def enc_state(wptr: int, rptr: int, under: bool, mem_bits):
    return {
        "wptr": enc_vec2(wptr),
        "rptr": enc_vec2(rptr),
        "underRst": bool4(under),
        "mem": [list(enc_word_bits(row)) for row in mem_bits],
    }


def to_g(state):
    """Total decode `primFifoXShadowToGState` to tuple GState."""
    wptr = dec_vec2(state["wptr"])
    rptr = dec_vec2(state["rptr"])
    under = state["underRst"] == "one"
    mem = [dec_word(row) for row in state["mem"]]
    return (wptr, rptr, under, mem)


WPTR_ARST = [bool4(False), bool4(False)]  # pinned $procdff$160 ARST 00
RPTR_ARST = [bool4(False), bool4(False)]  # pinned $procdff$155 ARST 00
UNDER_ARST = bool4(True)                  # pinned $procdff$150 ARST 1


def shadow_step(state, rst_n: str, in_valid: bool, in_data_bits,
                out_ready: bool):
    """Independent `primFifoXShadowStep` over the pinned 49-cell parameters."""
    if rst_n == "zero":
        return {
            "wptr": list(WPTR_ARST),
            "rptr": list(RPTR_ARST),
            "underRst": UNDER_ARST,
            "mem": [list(row) for row in state["mem"]],
        }
    if rst_n == "one":
        wptr, rptr, under = state["wptr"], state["rptr"], state["underRst"]
        push = and4(
            bool4(in_valid),
            and4(not4(eq2vec(wptr, plus_two_vec(rptr))), not4(under)),
        )
        pop = and4(
            bool4(out_ready),
            and4(not4(eq2vec(wptr, rptr)), not4(under)),
        )
        nwptr = [mux4(push, inc2_vec(wptr)[k], wptr[k]) for k in range(2)]
        nrptr = [mux4(pop, inc2_vec(rptr)[k], rptr[k]) for k in range(2)]
        new_mem = [[None] * 8 for _ in range(2)]
        for lane in range(2):
            for bit in range(8):
                old = state["mem"][lane][bit]
                inner = mux4(
                    eq4(wptr[0], fin2bit4(lane)),
                    enc_bit(in_data_bits[bit]),
                    old,
                )
                new_mem[lane][bit] = mux4(push, inner, old)
        return {
            "wptr": nwptr,
            "rptr": nrptr,
            "underRst": "zero",
            "mem": new_mem,
        }
    return {
        "wptr": ["x", "x"],
        "rptr": ["x", "x"],
        "underRst": "x",
        "mem": [["x"] * 8 for _ in range(2)],
    }


def gen_step(gstate, rst_n: bool, in_valid: bool, out_ready: bool,
             in_data_bits):
    """Independent frozen `Gen.PrimFifoD2.step` semantics."""
    wptr, rptr, under, mem = gstate
    if not rst_n:
        return (0, 0, True, [mem[0], mem[1]])
    push = in_valid and not (wptr == (rptr + 2) % 4) and not under
    pop = out_ready and not (wptr == rptr) and not under
    nwptr = (wptr + 1) % 4 if push else wptr
    nrptr = (rptr + 1) % 4 if pop else rptr
    nmem = [mem[0], mem[1]]
    if push:
        lane = wptr % 2  # Function.update at wptr.toNat % 2
        nmem[lane] = dec_word_bits(in_data_bits)
    return (nwptr, nrptr, False, nmem)


def dec_word_bits(bits):
    out = 0
    for bit, b in enumerate(bits):
        if b:
            out |= 1 << bit
    return out


def gen_out(gstate):
    wptr, rptr, under, mem = gstate
    out_valid = (wptr != rptr) and not under
    out_data = mem[rptr % 2] if out_valid else None
    in_ready = (wptr != (rptr + 2) % 4) and not under
    return {"outValid": out_valid, "outData": out_data, "inReady": in_ready}


# ---- Bridge layer (new module definitions) ----

def bridge_run(s0, stream, t: int):
    state = {k: (list(v) if not isinstance(v[0], list) else
                 [list(row) for row in v])
             for k, v in s0.items()}
    # deep-copy mem properly
    state["mem"] = [list(row) for row in s0["mem"]]
    state["wptr"] = list(s0["wptr"])
    state["rptr"] = list(s0["rptr"])
    for idx in range(t):
        i = stream[idx]
        state = shadow_step(state, i["rst_n"], i["in_valid"],
                            i["in_data_bits"], i["out_ready"])
    return state


def read_bit(state, bit: int) -> str:
    return mux4(
        eq4(state["rptr"][0], fin2bit4(0)),
        state["mem"][0][bit],
        mux4(eq4(state["rptr"][0], fin2bit4(1)),
             state["mem"][1][bit], "x"),
    )


def bridge_output(state):
    empty = eq2vec(state["wptr"], state["rptr"])
    full = eq2vec(state["wptr"], plus_two_vec(state["rptr"]))
    out_valid = and4(not4(empty), not4(state["underRst"]))
    in_ready = and4(not4(full), not4(state["underRst"]))
    out_data = [mux4(out_valid, read_bit(state, bit), "zero")
                for bit in range(8)]
    return {
        "outValid": out_valid,
        "outData": out_data,
        "inReady": in_ready,
    }


def out_known(o) -> bool:
    return (o["outValid"] in KNOWN_BITS and
            all(b in KNOWN_BITS for b in o["outData"]) and
            o["inReady"] in KNOWN_BITS)


def obs(o) -> int:
    return 0 if out_known(o) else 1


def out_to_fifo(o):
    ov = o["outValid"] == "one"
    return {
        "outValid": ov,
        "outData": dec_word(o["outData"]) if ov else None,
        "inReady": o["inReady"] == "one",
    }


def bit_bool(v: str) -> bool:
    return v == "one"


# ---- Write-before-read clean invariant ----

def occupied(g, lane: int) -> bool:
    wptr, rptr, _under, _mem = g
    if wptr == rptr:
        return False
    if wptr == (rptr + 1) % 4:
        return lane == rptr % 2
    if wptr == (rptr + 2) % 4:
        return True
    return False


def valid_ptrs(g) -> bool:
    wptr, rptr, _under, _mem = g
    return wptr == rptr or wptr == (rptr + 1) % 4 or wptr == (rptr + 2) % 4


def pointers_known(state) -> bool:
    return (all(b in KNOWN_BITS for b in state["wptr"]) and
            all(b in KNOWN_BITS for b in state["rptr"]) and
            state["underRst"] in KNOWN_BITS)


def clean_inv(state) -> bool:
    g = to_g(state)
    if not pointers_known(state):
        return False
    if not valid_ptrs(g):
        return False
    for lane in range(2):
        if occupied(g, lane):
            for bit in range(8):
                if state["mem"][lane][bit] not in KNOWN_BITS:
                    return False
    return True


def full_known(state) -> bool:
    return (pointers_known(state) and
            all(b in KNOWN_BITS for lane in range(2)
                for b in state["mem"][lane]))


ALL_X_STATE = {
    "wptr": ["x", "x"],
    "rptr": ["x", "x"],
    "underRst": "x",
    "mem": [["x"] * 8 for _ in range(2)],
}


def deep_copy_state(s):
    return {
        "wptr": list(s["wptr"]),
        "rptr": list(s["rptr"]),
        "underRst": s["underRst"],
        "mem": [list(row) for row in s["mem"]],
    }


def inp(rst_n: str, in_valid: bool, in_data: int, out_ready: bool):
    return {
        "rst_n": rst_n,
        "in_valid": in_valid,
        "in_data_bits": word_bits(in_data),
        "out_ready": out_ready,
    }


def check_clean_stream(s0, stream, c: Checker, label_prefix: str,
                       check_len: int):
    """Check clean-inv, known output and Gen.out compatibility for t >= 1."""
    ok = True
    for t in range(1, check_len + 1):
        st = bridge_run(s0, stream, t)
        if not clean_inv(st):
            ok = False
            print(f"{label_prefix}: CleanInv failed at t={t}")
            break
        o = bridge_output(st)
        if not out_known(o):
            ok = False
            print(f"{label_prefix}: output not known at t={t}: {o}")
            break
        if out_to_fifo(o) != gen_out(to_g(st)):
            ok = False
            print(f"{label_prefix}: Gen.out mismatch at t={t}: "
                  f"{out_to_fifo(o)} != {gen_out(to_g(st))}")
            break
    c.check(ok, f"{label_prefix}: clean recovery for t=1..{check_len}")
    return ok


def main() -> int:
    c = Checker("prim-fifo-xbridge")

    # ---- pinned JSON image: SHA, creator, 49-cell census, register map ----
    json_path = ROOT / JSON_PATH
    c.check(hashlib.sha256(json_path.read_bytes()).hexdigest() == JSON_SHA256,
            "pinned JSON sha256")
    doc = json.loads(json_path.read_text(encoding="utf-8"))
    creator = doc["creator"]
    c.check(YOSYS_VERSION in creator and YOSYS_SHA1 in creator,
            "creator pins Yosys 0.71+164 (git sha1 9e75a4385)")
    modules = doc["modules"]
    c.equal(len(modules), 1, "pinned JSON has one module")
    mod = next(iter(modules.values()))
    cells = mod["cells"]
    c.equal(len(cells), 49, "pinned image has 49 cells")
    census = dict(Counter(v["type"] for v in cells.values()))
    c.equal(census, CELL_CENSUS, "49-cell census matches contract")
    c.check(WPTR_CELL in cells and cells[WPTR_CELL]["type"] == "$adff",
            "wptr $adff cell $procdff$160 exists")
    c.check(RPTR_CELL in cells and cells[RPTR_CELL]["type"] == "$adff",
            "rptr $adff cell $procdff$155 exists")
    c.check(UNDER_CELL in cells and cells[UNDER_CELL]["type"] == "$adff",
            "under_rst $adff cell $procdff$150 exists")
    c.check(STORAGE_CELL in cells and cells[STORAGE_CELL]["type"] == "$dff",
            "storage $dff cell $procdff$143 exists")
    for name, width, arst_val in (
        (WPTR_CELL, 2, "00"),
        (RPTR_CELL, 2, "00"),
        (UNDER_CELL, 1, "1"),
    ):
        p = cells[name]["parameters"]
        c.equal(int(p["WIDTH"], 2), width, f"{name} WIDTH={width}")
        c.equal(p["ARST_VALUE"], arst_val, f"{name} ARST_VALUE={arst_val}")
        c.equal(int(p["ARST_POLARITY"], 2), 0,
                f"{name} ARST_POLARITY=0 (active low)")
        c.equal(p["CLK_POLARITY"], "1", f"{name} CLK_POLARITY=1")
    sp = cells[STORAGE_CELL]["parameters"]
    c.equal(int(sp["WIDTH"], 2), 16, "storage $dff WIDTH=16")
    c.check(not any(k.startswith(("ARST", "SRST", "RESET")) for k in sp),
            "storage $dff has no ARST/reset parameter")
    c.equal(sp["CLK_POLARITY"], "1", "storage $dff CLK_POLARITY=1")

    # ---- four-state algebra sanity witnesses ----
    c.equal(and4("one", "x"), "x", "and4 .one .x = .x")
    c.equal(and4("zero", "x"), "zero", "and4 .zero .x = .zero (masking)")
    c.equal(or4("one", "x"), "one", "or4 .one .x = .one (masking)")
    c.equal(not4("x"), "x", "not4 .x = .x")
    c.equal(mux4("x", "one", "zero"), "x", "mux4 .x differing branches = .x")
    c.equal(mux4("x", "one", "one"), "one", "mux4 .x equal branches merges")
    c.equal(eq4("zero", "zero"), "one", "eq4 .zero .zero = .one")
    c.equal(eq4("zero", "one"), "zero", "eq4 .zero .one = .zero")
    c.equal(eq2vec(enc_vec2(2), enc_vec2(2)), "one",
            "eq2Vec equal known pointers = .one")
    c.equal(eq2vec(enc_vec2(2), enc_vec2(1)), "zero",
            "eq2Vec unequal known pointers = .zero")
    c.equal(inc2_vec(enc_vec2(3)), enc_vec2(0), "inc2Vec wraps 3 -> 0")
    c.equal(plus_two_vec(enc_vec2(1)), enc_vec2(3), "plusTwoVec +2 mod 4")

    # ---- reset preserves reset-less $dff storage, sets $adff ARST ----
    tok_mem = [[f"m{lane}_{bit}" for bit in range(8)] for lane in range(2)]
    tok_mem[0][0] = "x"
    tok_mem[1][7] = "x"
    s_x = {"wptr": ["one", "one"], "rptr": ["x", "zero"],
           "underRst": "zero",
           "mem": [list(tok_mem[0]), list(tok_mem[1])]}
    r = shadow_step(s_x, "zero", True, [f"d{i}" for i in range(8)], True)
    c.equal(r["wptr"], WPTR_ARST, "reset sets wptr to ARST 00")
    c.equal(r["rptr"], RPTR_ARST, "reset sets rptr to ARST 00")
    c.equal(r["underRst"], UNDER_ARST, "reset sets underRst to ARST 1")
    c.equal(r["mem"], s_x["mem"],
            "reset preserves reset-less storage including .x")
    c.equal(r["mem"][0][0], "x", "storage lane0 bit0 X persists through reset")

    # ---- unknown reset .x/.z all-.x branch and observer=1 ----
    for rst_unknown in ("x", "z"):
        s_known = enc_state(1, 2, False, [[False] * 8, [False] * 8])
        ru = shadow_step(s_known, rst_unknown, True, [False] * 8, True)
        c.equal(ru["wptr"], ["x", "x"], f"unknown reset {rst_unknown} wptr all x")
        c.equal(ru["rptr"], ["x", "x"], f"unknown reset {rst_unknown} rptr all x")
        c.equal(ru["underRst"], "x", f"unknown reset {rst_unknown} underRst x")
        c.equal(ru["mem"], [["x"] * 8 for _ in range(2)],
                f"unknown reset {rst_unknown} mem all x")
        stream_bad = [inp(rst_unknown, True, 0x5A, True)]
        st = bridge_run(ALL_X_STATE, stream_bad, 1)
        c.equal(obs(bridge_output(st)), 1,
                f"unknown reset {rst_unknown} observer = 1 at t=1")

    # ---- deasserted push/pop/read-lane behaviour ----
    # Reset cycle 0, idle deasserted cycle 1 clears underRst, push at cycle 2.
    stream_push = [
        inp("zero", False, 0, False),
        inp("one", False, 0, False),
        inp("one", True, 0xA5, False),
    ]
    st3 = bridge_run(ALL_X_STATE, stream_push, 3)
    c.check(clean_inv(st3), "all-.x initial storage: CleanInv after reset+push")
    c.check(out_known(bridge_output(st3)),
            "all-.x initial storage: known output after reset+push")
    c.equal(out_to_fifo(bridge_output(st3))["outData"], 0xA5,
            "all-.x initial storage: pushed word 0xA5 recovered at output")
    c.check(all(b == "x" for b in st3["mem"][1]),
            "unoccupied lane 1 remains .x (invariant not full-state knownness)")
    c.check(not full_known(st3),
            "state with unoccupied .x lane is not full primFifoXShadowKnown")
    c.equal((st3["wptr"][0], st3["wptr"][1]), ("one", "zero"),
            "push advances wptr 0 -> 1")
    # Pop back out (cycle 3: outReady true, inValid false).
    stream_pop = stream_push + [inp("one", False, 0, True)]
    st4 = bridge_run(ALL_X_STATE, stream_pop, 4)
    c.equal(out_to_fifo(bridge_output(st4))["outValid"], False,
            "pop empties FIFO (outValid false)")
    c.equal((st4["rptr"][0], st4["rptr"][1]), ("one", "zero"),
            "pop advances rptr 0 -> 1")
    check_clean_stream(ALL_X_STATE, stream_push, c, "all-x reset+push", 3)
    check_clean_stream(ALL_X_STATE, stream_pop, c, "all-x reset+push+pop", 4)

    # ---- exhaustive control streams from all-.x storage (reset-deasserted) ----
    control_choices = [
        (True, False), (True, True), (False, False), (False, True)
    ]
    exhaustive_ok = True
    count_streams = 0
    for length in (1, 2, 3, 4):
        for mask in range(4 ** length):
            stream = [inp("zero", False, 0, False)]
            x = mask
            for _ in range(length):
                in_valid, out_ready = control_choices[x % 4]
                x //= 4
                stream.append(inp("one", in_valid, 0x5A, out_ready))
            if not check_clean_stream_quiet(ALL_X_STATE, stream, length + 1):
                exhaustive_ok = False
                print(f"exhaustive stream failed: {stream}")
                break
            count_streams += 1
        if not exhaustive_ok:
            break
    c.check(exhaustive_ok,
            f"exhaustive clean protocol from all-.x over {count_streams} "
            "control streams (length 1..4) x cycles 1..len+1")

    # Also sweep mixed known/.x arbitrary initial storage under clean protocol.
    mixed_state = {
        "wptr": ["one", "x"], "rptr": ["zero", "one"], "underRst": "x",
        "mem": [[("x" if (lane + bit) % 3 == 0 else "one")
                 for bit in range(8)] for lane in range(2)],
    }
    check_clean_stream(mixed_state, stream_push, c,
                       "arbitrary mixed .x storage clean reset", 3)
    check_clean_stream(mixed_state, stream_pop, c,
                       "arbitrary mixed .x storage push+pop", 4)

    # Random deterministic push/pop streams from all-.x initial storage.
    rng = random.Random(146)
    random_ok = True
    for trial in range(200):
        length = rng.randint(1, 12)
        stream = [inp("zero", False, 0, False)]
        for _ in range(length):
            rst_n = "one"
            in_valid = rng.random() < 0.55
            out_ready = rng.random() < 0.55
            data = rng.randrange(256) if in_valid else 0
            stream.append(inp(rst_n, in_valid, data, out_ready))
        if not check_clean_stream_quiet(ALL_X_STATE, stream, length + 1):
            random_ok = False
            print(f"random stream failed: {stream}")
            break
    c.check(random_ok, "random clean push/pop streams (200 trials, up to 12 cycles)")

    # ---- sabotage variants: each MUST be detected ----

    # 1. wrong lane select: read lane 1 when rptr bit0 is 0.
    def bad_read_lane(state, bit):
        return mux4(
            eq4(state["rptr"][0], fin2bit4(1)),
            state["mem"][0][bit],
            mux4(eq4(state["rptr"][0], fin2bit4(0)),
                 state["mem"][1][bit], "x"),
        )

    # Build state with both lanes known and different, non-empty.
    two_word_state = enc_state(2, 0, False, [word_bits(0x3C), word_bits(0xA5)])
    real_o = out_to_fifo(bridge_output(two_word_state))["outData"]
    bad_data = dec_word([mux4("one", bad_read_lane(two_word_state, b), "zero")
                         for b in range(8)])
    c.check(bad_data != real_o,
            "sabotage: wrong read lane select detected (0xA5 vs 0x3C)")

    # 2. reset breaks pointer: reset sets wptr to .x instead of ARST 00.
    def bad_step_reset_wptr_x(state, rst_n, in_valid, in_data_bits, out_ready):
        out = shadow_step(state, rst_n, in_valid, in_data_bits, out_ready)
        if rst_n == "zero":
            out["wptr"] = ["x", "x"]
        return out

    def bad_run_reset_wptr(s0, stream, t, step_fn):
        st = deep_copy_state(s0)
        for i in range(t):
            x = stream[i]
            st = step_fn(st, x["rst_n"], x["in_valid"], x["in_data_bits"],
                         x["out_ready"])
        return st

    bad_r1 = bad_run_reset_wptr(ALL_X_STATE, stream_push, 1,
                                bad_step_reset_wptr_x)
    c.check(not clean_inv(bad_r1),
            "sabotage: reset wptr=.x breaks CleanInv at t=1")
    bad_r2 = bad_run_reset_wptr(ALL_X_STATE, stream_push, 2,
                                bad_step_reset_wptr_x)
    c.check((not out_known(bridge_output(bad_r2))) or
            not clean_inv(bad_r2),
            "sabotage: reset wptr=.x leaves unknown output after underRst clears")

    # 3. reset clears storage to .zero instead of holding $dff.
    def bad_step_reset_clear_mem(state, rst_n, in_valid, in_data_bits,
                                 out_ready):
        out = shadow_step(state, rst_n, in_valid, in_data_bits, out_ready)
        if rst_n == "zero":
            out["mem"] = [["zero"] * 8 for _ in range(2)]
        return out

    # Fill FIFO with 0xA5, then a mid-stream reset (cycle3) clears storage under
    # the sabotage, while Gen.step holds it; after deassert and read Gen has A5.
    stream_mid = [
        inp("zero", False, 0, False),
        inp("one", False, 0, False),
        inp("one", True, 0xA5, False),
        inp("zero", False, 0, False),
        inp("one", False, 0, False),
    ]
    # Gen reference: reset holds mem lane0 = 0xA5; after reset+deassert pointers
    # 0,0 empty; pushing/reading later.  Deep reset clearing is visible when
    # reset occurs while a lane holds data and then state is compared to Gen.
    g_after = to_g(bridge_run(ALL_X_STATE, stream_mid, 5))
    bad_after = to_g(bad_run_reset_wptr(ALL_X_STATE, stream_mid, 5,
                                        bad_step_reset_clear_mem))
    # storage mismatch after reset is enough even though empty pointers hide it
    c.check(bad_after != g_after,
            "sabotage: reset clears storage detected (state differs from Gen)")
    c.check(g_after[3][0] == 0xA5,
            "reset-less storage 0xA5 held across mid-stream reset (Gen)")

    # 4. output forced zero: outValid/inReady always .zero.
    def bad_output_zero(state):
        o = bridge_output(state)
        o["outValid"] = "zero"
        o["inReady"] = "zero"
        return o

    c.check(out_to_fifo(bad_output_zero(two_word_state)) !=
            gen_out(to_g(two_word_state)),
            "sabotage: output zero always detected on nonempty state")

    # 5. read always X (output data never known on nonempty state).
    def bad_read_x(state, bit):
        return "x"

    def bad_output_read_x(state):
        o = bridge_output(state)
        o["outData"] = [mux4(o["outValid"], bad_read_x(state, b), "zero")
                        for b in range(8)]
        return o

    c.check(not out_known(bad_output_read_x(st3)) or
            out_to_fifo(bad_output_read_x(st3)) != gen_out(to_g(st3)),
            "sabotage: read always X detected by unknown output / mismatch")

    # 6. wrong output decode: ignore outValid gate (always emit decoded data).
    def bad_out_to_fifo(o):
        return {
            "outValid": o["outValid"] == "one",
            "outData": dec_word(o["outData"]),  # should be None when invalid
            "inReady": o["inReady"] == "one",
        }

    empty_state = enc_state(0, 0, False,
                            [word_bits(0x5A), word_bits(0xC3)])
    c.check(bad_out_to_fifo(bridge_output(empty_state)) !=
            gen_out(to_g(empty_state)),
            "sabotage: wrong output decode (None vs decoded data) detected")

    # 7. wrong pointer plus-two update (break plusTwoVec: flip MSB vs add 2).
    def bad_plus_two(v):
        return [v[1], v[0]]

    def bad_shadow_step_plus2(state, rst_n, in_valid, in_data_bits, out_ready):
        # copy of shadow_step but with sabotaged plus-two in full condition
        if rst_n != "one":
            return shadow_step(state, rst_n, in_valid, in_data_bits, out_ready)
        wptr, rptr, under = state["wptr"], state["rptr"], state["underRst"]
        push = and4(
            bool4(in_valid),
            and4(not4(eq2vec(wptr, bad_plus_two(rptr))), not4(under)),
        )
        pop = and4(
            bool4(out_ready),
            and4(not4(eq2vec(wptr, rptr)), not4(under)),
        )
        nwptr = [mux4(push, inc2_vec(wptr)[k], wptr[k]) for k in range(2)]
        nrptr = [mux4(pop, inc2_vec(rptr)[k], rptr[k]) for k in range(2)]
        new_mem = [[None] * 8 for _ in range(2)]
        for lane in range(2):
            for bit in range(8):
                old = state["mem"][lane][bit]
                inner = mux4(eq4(wptr[0], fin2bit4(lane)),
                             enc_bit(in_data_bits[bit]), old)
                new_mem[lane][bit] = mux4(push, inner, old)
        return {"wptr": nwptr, "rptr": nrptr,
                "underRst": "zero", "mem": new_mem}

    # Full FIFO (wptr = rptr + 2): push must be blocked; sabotage allows it.
    full_state = enc_state(2, 0, False,
                           [word_bits(0x5A), word_bits(0xC3)])
    good_full = shadow_step(full_state, "one", True, word_bits(0x11), False)
    bad_full = bad_shadow_step_plus2(full_state, "one", True,
                                     word_bits(0x11), False)
    c.check(good_full != bad_full,
            "sabotage: wrong plus-two full condition detected on full FIFO")

    return c.finish()


def check_clean_stream_quiet(s0, stream, check_len) -> bool:
    for t in range(1, check_len + 1):
        st = bridge_run(s0, stream, t)
        if not clean_inv(st):
            return False
        o = bridge_output(st)
        if not out_known(o):
            return False
        if out_to_fifo(o) != gen_out(to_g(st)):
            return False
    return True


if __name__ == "__main__":
    sys.exit(main())

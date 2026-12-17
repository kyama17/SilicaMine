#!/usr/bin/env python3
"""Independent Verifier cross-check for `prim-fifo-d2-xshadow` (issue #115).

Re-implemented from `research/tasks/prim-fifo-d2-xshadow/contract.json`'s
`nl_spec` / frozen definitions, NOT from the Lean proof.  Standard library
only; no Lean import, no external tool.  The checked-in Yosys 0.71 JSON image
is read as pinned data only (never re-generated).

It verifies:
  * JSON SHA-256, 49-cell census, the three named `$adff` cells
    (widths, ARST values/polarities, active-low polarity 0) and the reset-less
    16-bit `$dff` storage cell `$procdff$143`;
  * an independent exact finite implementation of frozen `and4` / `or4` /
    `not4` / `mux4` and the shadow helpers `xor4` / `eq4` / `eq2Vec` /
    `plusTwoVec` / `inc2Vec` / known-state encode/decode;
  * the asserted-reset `$dff` storage X preservation with pinned `$adff` ARST
    `00/00/1`, the explicit unknown-reset `.x`/`.z` all-`.x` branch, and the
    deasserted taint / no-push hold / non-full push lane-0 overwrite cases;
  * exhaustive known-state compatibility for all BitVec-2 pointer pairs,
    `underRst`, input control pairs and both known reset values against an
    independent implementation of `Gen.PrimFifoD2.step` semantics with
    symbolic storage and input words;
  * deliberate sabotage variants, each of which must be detected.

Final line: Checker.finish() -> {"task_id": "prim-fifo-d2-xshadow",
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


def mux4(c: str, t, f):
    if c == "zero":
        return f
    if c == "one":
        return t
    if c == "x" or c == "z":
        return t if t == f else "x"
    raise ValueError(f"mux4 select is not a four-state value: {c!r}")


def xor4(a: str, b: str) -> str:
    return or4(and4(a, not4(b)), and4(not4(a), b))


def eq4(a: str, b: str) -> str:
    return not4(xor4(a, b))


def enc_bit(b) -> str:
    """Encode a known two-state bit (or symbolic known-bit token) as FourState."""
    if isinstance(b, bool):
        return "one" if b else "zero"
    if b in KNOWN_BITS:
        return b
    return b  # symbolic known-bit token, opaque to the controls


def bool4(b: bool) -> str:
    return "one" if b else "zero"


def fin2bit4(k: int) -> str:
    return "zero" if k == 0 else "one"


def eq2vec(a, b) -> str:
    return and4(eq4(a[0], b[0]), eq4(a[1], b[1]))


def plus_two_vec(v):
    return [v[0], not4(v[1])]


def inc2_vec(v):
    return [not4(v[0]), xor4(v[1], v[0])]


def enc_vec2(value: int):
    return [bool4(((value >> k) & 1) == 1) for k in range(2)]


def dec_bit(v):
    if v == "zero":
        return False
    if v == "one":
        return True
    if v in ("x", "z"):
        return None
    return v  # symbolic known-bit token


def dec_vec2(v) -> int:
    return (1 if v[0] == "one" else 0) + 2 * (1 if v[1] == "one" else 0)


def enc_state(wptr: int, rptr: int, under: bool, mem_bits):
    return {
        "wptr": enc_vec2(wptr),
        "rptr": enc_vec2(rptr),
        "underRst": bool4(under),
        "mem": [[enc_bit(b) for b in row] for row in mem_bits],
    }


def dec_state(state):
    return (
        dec_vec2(state["wptr"]),
        dec_vec2(state["rptr"]),
        state["underRst"] == "one",
        [[dec_bit(b) for b in row] for row in state["mem"]],
    )


WPTR_ARST = [bool4(False), bool4(False)]  # pinned $procdff$160 ARST 00
RPTR_ARST = [bool4(False), bool4(False)]  # pinned $procdff$155 ARST 00
UNDER_ARST = bool4(True)                  # pinned $procdff$150 ARST 1


def shadow_step(state, rst_n: str, in_valid: bool, in_data_bits, out_ready: bool):
    """Four-state shadow of `primFifoXShadowStep` in exact tables."""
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


def gen_step(gstate, rst_n: bool, in_valid: bool, out_ready: bool, in_data_bits):
    """Independent implementation of the frozen `Gen.PrimFifoD2.step` semantics.

    State is `(wptr, rptr, underRst, mem_words)`, words are lists of 8 bits
    (LSB-first).  `mem_words` is two lanes of 8-bit words.
    """
    wptr, rptr, under, mem = gstate
    if not rst_n:  # `if !rst_n then` active-low asserted reset
        return (0, 0, True, [list(mem[0]), list(mem[1])])
    push = in_valid and not (wptr == (rptr + 2) % 4) and not under
    pop = out_ready and not (wptr == rptr) and not under
    nwptr = (wptr + 1) % 4 if push else wptr
    nrptr = (rptr + 1) % 4 if pop else rptr
    new_mem = [list(mem[0]), list(mem[1])]
    if push:
        lane = wptr % 2  # Function.update mem ⟨wptr.toNat % 2, ...⟩ inData
        new_mem[lane] = list(in_data_bits)
    return (nwptr, nrptr, False, new_mem)


def pbits(s: str) -> int:
    return int(s, 2)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    c = Checker("prim-fifo-d2-xshadow")

    # ---- pinned JSON image: SHA, creator, 49 cells, register cells ----
    json_path = ROOT / JSON_PATH
    c.equal(sha256_file(json_path), JSON_SHA256, "pinned JSON sha256")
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
    # Cell names (escaped backslash in JSON key is one backslash).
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
        c.equal(pbits(p["WIDTH"]), width, f"{name} WIDTH={width}")
        c.equal(p["ARST_VALUE"], arst_val, f"{name} ARST_VALUE={arst_val}")
        c.equal(pbits(p["ARST_POLARITY"]), 0, f"{name} ARST_POLARITY=0 (active low)")
    sp = cells[STORAGE_CELL]["parameters"]
    c.equal(pbits(sp["WIDTH"]), 16, "storage $dff WIDTH=16")
    c.check(not any(k.startswith(("ARST", "SRST", "RESET")) for k in sp),
            "storage $dff has no ARST/reset parameter")

    # ---- four-state algebra sanity witnesses ----
    c.equal(and4("one", "x"), "x", "and4 .one .x = .x")
    c.equal(and4("zero", "x"), "zero", "and4 .zero .x = .zero (masking)")
    c.equal(or4("one", "x"), "one", "or4 .one .x = .one (masking)")
    c.equal(not4("x"), "x", "not4 .x = .x")
    c.equal(mux4("x", "one", "zero"), "x", "mux4 .x differing branches = .x")
    c.equal(mux4("x", "one", "one"), "one", "mux4 .x equal branches merges")
    c.equal(eq4("zero", "zero"), "one", "eq4 .zero .zero = .one")
    c.equal(eq4("zero", "one"), "zero", "eq4 .zero .one = .zero")
    c.equal(eq2vec([bool4(True), bool4(False)],
                   [bool4(True), bool4(False)]), "one",
            "eq2Vec equal known pointers = .one")
    c.equal(eq2vec([bool4(True), bool4(False)],
                   [bool4(False), bool4(False)]), "zero",
            "eq2Vec unequal known pointers = .zero")
    c.equal(inc2_vec(enc_vec2(3)), enc_vec2(0), "inc2Vec wraps 3 -> 0")
    c.equal(plus_two_vec(enc_vec2(1)), enc_vec2(3), "plusTwoVec +2 mod 4")

    # ---- asserted reset: $dff storage X preserved, $adff ARST 00/00/1 ----
    token_mem = [[f"m{lane}_{bit}" for bit in range(8)] for lane in range(2)]
    token_mem[0][0] = "x"
    token_mem[1][7] = "x"
    s_x = {"wptr": ["one", "one"], "rptr": ["x", "zero"],
           "underRst": "zero", "mem": [list(token_mem[0]), list(token_mem[1])]}
    r = shadow_step(s_x, "zero", True, [f"d{i}" for i in range(8)], True)
    c.equal(r["wptr"], WPTR_ARST, "reset sets $adff wptr to ARST 00")
    c.equal(r["rptr"], RPTR_ARST, "reset sets $adff rptr to ARST 00")
    c.equal(r["underRst"], UNDER_ARST, "reset sets $adff underRst to ARST 1")
    c.equal(r["mem"], s_x["mem"], "reset preserves reset-less $dff storage including .x")
    c.equal(r["mem"][0][0], "x", "storage lane0 bit0 X persists through reset")
    c.equal(r["mem"][1][7], "x", "storage lane1 bit7 X persists through reset")

    # ---- unknown reset port values .x/.z: explicit all-.x branch ----
    for rst_unknown in ("x", "z"):
        s_known = enc_state(1, 2, False, token_mem)
        ru = shadow_step(s_known, rst_unknown, True, [False] * 8, True)
        c.equal(ru["wptr"], ["x", "x"],
                f"unknown reset {rst_unknown} makes wptr all-.x")
        c.equal(ru["rptr"], ["x", "x"],
                f"unknown reset {rst_unknown} makes rptr all-.x")
        c.equal(ru["underRst"], "x",
                f"unknown reset {rst_unknown} makes underRst .x")
        c.equal(ru["mem"], [["x"] * 8 for _ in range(2)],
                f"unknown reset {rst_unknown} makes all mem lanes .x")
        c.check(ru["wptr"] != shadow_step(s_known, "one", True, [False] * 8, True)["wptr"],
                f"unknown reset {rst_unknown} not silently deasserted")

    # ---- deasserted taint: underRst=.x taints known .zero pointer bit ----
    s_taint = enc_state(0, 0, True, [[False] * 8, [False] * 8])
    s_taint["underRst"] = "x"
    rt = shadow_step(s_taint, "one", True, [False] * 8, False)
    c.equal(rt["wptr"][0], "x",
            "deasserted .one with underRst=.x taints wptr 0 .zero -> .x")
    c.check(rt["wptr"][0] == "x" and s_taint["wptr"][0] == "zero",
            "taint is genuine known -> .x transition, not sticky hold")

    # ---- deasserted no-push hold: inValid=false holds mem including .x ----
    mem_mixed = [["x" if (lane == 0 and bit == 0) else "one" for bit in range(8)]
                 for lane in range(2)]
    s_hold = {"wptr": ["zero", "one"], "rptr": ["one", "x"],
              "underRst": "x", "mem": [list(mem_mixed[0]), list(mem_mixed[1])]}
    rh = shadow_step(s_hold, "one", False, [False] * 8, True)
    c.equal(rh["mem"], s_hold["mem"],
            "deasserted no-push holds every storage lane including .x")
    c.equal(rh["mem"][0][0], "x", "no-push hold keeps lane0 bit0 .x")

    # ---- deasserted non-full push writes selected lane 0 ----
    word_bits = [True, False, True, True, False, False, True, False]  # 0b01001101? LSB-first
    old_mem = [["x"] * 8, ["one"] * 8]
    s_push = {"wptr": ["zero", "zero"], "rptr": ["zero", "zero"],
              "underRst": "zero", "mem": [list(old_mem[0]), list(old_mem[1])]}
    rp = shadow_step(s_push, "one", True, word_bits, False)
    c.equal(rp["mem"][0], [enc_bit(b) for b in word_bits],
            "non-full push with wptr 0 writes encoded input word to lane 0")
    c.equal(rp["mem"][1], old_mem[1], "lane 1 holds on push targeting lane 0")
    c.equal(rp["underRst"], "zero", "deasserted step sets underRst=.zero")
    # A pre-existing .x in the target lane is overwritten by the known word.
    c.check(rp["mem"][0][0] != "x", "push overwrites prior lane0 .x")

    # ---- exhaustive known-state compatibility (symbolic words) ----
    sym_mem = [[f"m{lane}_{bit}" for bit in range(8)] for lane in range(2)]
    sym_data = [f"d{bit}" for bit in range(8)]
    compat_ok = True
    mismatch = None
    for wptr in range(4):
        for rptr in range(4):
            for under in (False, True):
                for in_valid in (False, True):
                    for out_ready in (False, True):
                        for rst_n in ("zero", "one"):
                            s4 = enc_state(wptr, rptr, under, sym_mem)
                            sh = shadow_step(s4, rst_n, in_valid, sym_data,
                                             out_ready)
                            got = dec_state(sh)
                            g = (wptr, rptr, under, [list(sym_mem[0]),
                                                     list(sym_mem[1])])
                            want = gen_step(g, rst_n == "one", in_valid,
                                            out_ready, sym_data)
                            ok = got == want
                            compat_ok &= ok
                            if not ok and mismatch is None:
                                mismatch = (wptr, rptr, under, in_valid,
                                            out_ready, rst_n, got, want)
    c.check(compat_ok,
            "exhaustive known-state compatibility over 4x4x2 pointer/underRst "
            "states x 2x2 inputs x 2 known resets (symbolic words)")
    if mismatch is not None:
        print(f"first compatibility mismatch: {mismatch}")

    # Concrete-word compatibility sweep too (fixed words 0x5A / 0xC3 / 0x01).
    concrete_mem = [[(0x5A >> b) & 1 == 1 for b in range(8)],
                    [(0xC3 >> b) & 1 == 1 for b in range(8)]]
    concrete_data = [(0x01 >> b) & 1 == 1 for b in range(8)]
    concrete_ok = True
    for wptr in range(4):
        for rptr in range(4):
            for under in (False, True):
                for in_valid in (False, True):
                    for out_ready in (False, True):
                        for rst_n in ("zero", "one"):
                            s4 = enc_state(wptr, rptr, under, concrete_mem)
                            got = dec_state(shadow_step(
                                s4, rst_n, in_valid, concrete_data, out_ready))
                            want = gen_step(
                                (wptr, rptr, under, [list(concrete_mem[0]),
                                                     list(concrete_mem[1])]),
                                rst_n == "one", in_valid, out_ready,
                                concrete_data)
                            concrete_ok &= got == want
    c.check(concrete_ok,
            "exhaustive known-state compatibility with concrete memory/input words")

    # ---- sabotage variants: each MUST be detected ----

    def bad_reset_clears_x(s, in_data):
        out = shadow_step(s, "zero", True, in_data, True)
        out["mem"] = [["zero"] * 8 for _ in range(2)]
        return out

    c.check(bad_reset_clears_x(s_x, [False] * 8)["mem"] != s_x["mem"],
            "sabotage: reset-clears-storage mutant detected")

    def bad_under_not_two_state(s, in_valid):
        # treat underRst=.x as not deasserted (two-state test), suppressing taint
        under = s["underRst"]
        replacement = "one" if under == "x" else under
        s2 = {**s, "underRst": replacement}
        return shadow_step(s2, "one", in_valid, [False] * 8, False)

    c.check(bad_under_not_two_state(s_taint, True)["wptr"][0] != "x",
            "sabotage: underRst two-state no-taint mutant detected")

    def bad_unknown_as_deasserted(s):
        return shadow_step(s, "one", True, [False] * 8, True)

    c.check(bad_unknown_as_deasserted(enc_state(0, 0, False, token_mem))["wptr"]
            != ["x", "x"],
            "sabotage: unknown-reset-as-deasserted mutant detected")

    def bad_push_holds_mem(s, in_data):
        out = shadow_step(s, "one", True, in_data, False)
        out["mem"] = [list(s["mem"][0]), list(s["mem"][1])]
        return out

    c.check(bad_push_holds_mem(s_push, word_bits)["mem"][0]
            != [enc_bit(b) for b in word_bits],
            "sabotage: push-holds-mem mutant detected")

    def bad_gen_writes_wrong_lane(gstate, in_valid, out_ready, in_data):
        wptr, rptr, under, mem = gstate
        if not in_valid or wptr == (rptr + 2) % 4 or under:
            return gen_step(gstate, True, in_valid, out_ready, in_data)
        nm = [list(mem[0]), list(mem[1])]
        nm[(wptr + 1) % 2] = list(in_data)
        return ((wptr + 1) % 4, rptr, False, nm)

    mismatch_found = False
    for wptr in range(4):
        g = (wptr, 0, False, [list(sym_mem[0]), list(sym_mem[1])])
        got = dec_state(shadow_step(enc_state(wptr, 0, False, sym_mem),
                                    "one", True, sym_data, False))
        bad = bad_gen_writes_wrong_lane(g, True, False, sym_data)
        if got != bad:
            mismatch_found = True
            break
    c.check(mismatch_found,
            "sabotage: wrong-lane word-update generator mismatch detected")

    def bad_mux_ignore_merge(csel, t, f):
        if csel in ("zero", "one"):
            return mux4(csel, t, f)
        return "x"  # ignores merge-equal-branches

    c.check(bad_mux_ignore_merge("x", "one", "one") != mux4("x", "one", "one"),
            "sabotage: mux4 ignoring equal-branch merge detected")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Independent Verifier cross-check for `x-stateful-width` (issue #67).

Re-implemented from the frozen contract's `nl_spec` / `frozen_definitions` /
`acceptance.vacuity_witness`, NOT from the Lean proof.  The domain is finite:

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    Dom       = cst False | cst True | taint | top
    SkidInput4 = (inValid, inData, outReady)

We re-implement the point-wise width lifts (xStepW / xRunW / xMuxW), the
.x-only stickiness table, the W = 2 false-positive and non-vacuity witnesses,
the W = 1 reduction to the frozen 1-bit theorem, and sabotage switches that
must be rejected so the check can actually fail.  Standard library only; no
Lean import and no shared code with the proof.

Final line: Checker.finish() -> {"task_id": ..., "checks": ..., "failures": [],
"pass": true}.
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

FOUR = ("zero", "one", "x", "z")
BOOLS = (False, True)
ZERO_STATE = ("zero", False, False)


# ---- frozen one-bit tables, independently transcribed ----

def of_bool(b: bool) -> str:
    return "one" if b else "zero"


def mux4(c: str, t: str, f: str) -> str:
    if c == "zero":
        return f
    if c == "one":
        return t
    return t if t == f else "x"


def alpha(v: str):
    return {"zero": False, "one": True}.get(v)


def xfree(v: str) -> bool:
    return alpha(v) is not None


def gamma(dom, v: str) -> bool:
    if dom == "top":
        return True
    if dom == "taint":
        return v in ("zero", "one")
    return v == of_bool(dom[1])


def xstep(s, i, *, clear_x: bool = False, z_sticky: bool = False):
    """One edge: .x is absorbing; .z is overwritten by i.inData.

    `clear_x` and `z_sticky` are deliberately wrong models used only by the
    sabotage checks at the end.
    """
    reg = s[0]
    if clear_x:
        reg = "zero" if reg == "x" else i[1]
    elif z_sticky:
        reg = reg if reg in ("x", "z") else i[1]
    else:
        reg = "x" if reg == "x" else i[1]
    return (reg, False, False)


def xrun(inp, t: int, step=xstep):
    s = ZERO_STATE
    for n in range(t):
        s = step(s, inp(n))
    return s


def xreset(s):
    return ("x", True, False)


def xdet(s, *, ignore_rst: bool = False, ignore_mux: bool = False):
    reg, under, mux = s
    if (under and not ignore_rst) or (mux and not ignore_mux):
        return "top"
    if reg == "zero":
        return ("cst", False)
    if reg == "one":
        return ("cst", True)
    return "top"


def xmux(c, t, f, *, mark_none: bool = False, mark_x_only: bool = False):
    tr, tu, _tm = t
    fr, fu, _fm = f
    if mark_none:
        flag = False
    elif mark_x_only:
        flag = c == "x"
    else:
        flag = c in ("x", "z")
    return (mux4(c, tr, fr), tu and fu, flag)


# ---- point-wise width lifts (the only width-specific content) ----

def xstepW(s, i, j, **kw):
    return xstep(s[j], i[j], **kw)


def xrunW(inp, t, j, step=xstep):
    return xrun(lambda n: inp(n)[j], t, step=step)


def xmuxW(c, t, f, j, **kw):
    return xmux(c[j], t[j], f[j], **kw)


def all_states():
    for reg in FOUR:
        for under in BOOLS:
            for mux in BOOLS:
                yield (reg, under, mux)


def all_inputs():
    for iv in FOUR:
        for idata in FOUR:
            for ordy in FOUR:
                yield (iv, idata, ordy)


def w2_state():
    """(s 0).reg = .x, (s 1).reg = .one."""
    return [("x", False, False), ("one", False, False)]


def w2_input():
    """(i 0).inData = .one (differs from the held .x), (i 1).inData = .zero."""
    return [("one", "one", "one"), ("one", "zero", "one")]


def w2_stream(n: int):
    """Beat 0 writes .x on both components, later beats supply known bits."""
    if n == 0:
        return [("one", "x", "zero"), ("one", "x", "zero")]
    return [("zero", "one", "zero"), ("zero", "one", "zero")]


def w1_stream(n: int):
    return [w2_stream(n)[0]]


def main() -> int:
    c = Checker("x-stateful-width")

    # --- frozen value tables and the mux false-positive primitive ---
    c.equal(mux4("x", "one", "one"), "one", "mux4 .x .one .one")
    c.equal(mux4("x", "one", "zero"), "x", "mux4 .x .one .zero")
    c.equal(mux4("z", "one", "one"), "one", "mux4 .z .one .one")
    c.check(xfree("one") and not xfree("x") and not xfree("z"),
            "XFree domain: only zero/one")
    c.check(gamma(("cst", True), "one") and gamma("top", "x"),
            "gamma(cst true, one) and gamma(top, x)")

    # --- W = 2 non-vacuous hold at j = 0 (input differs from the held value) ---
    s2, i2 = w2_state(), w2_input()
    c.check(len(s2) == 2 and len(i2) == 2, "W = 2 bundle is genuinely two components")
    c.equal(s2[0][0], "x", "(s 0).reg = .x")
    c.equal(s2[1][0], "one", "(s 1).reg = .one")
    c.equal(i2[0][1], "one", "(i 0).inData = .one")
    c.equal(xstepW(s2, i2, 0)[0], "x", "xStepW holds .x at j = 0")
    c.check(xstepW(s2, i2, 0)[0] != i2[0][1],
            "non-trivial: held .x differs from the sampled .one")

    # --- .x-only stickiness: exhaustive over W = 2 components ---
    x_states = [s for s in all_states() if s[0] == "x"]
    c.check(len(x_states) == 4, "four concrete X-states with reg = .x")
    c.check(all(xstepW([s, s], [i, i], j)[0] == "x"
                for j in (0, 1) for s in x_states for i in all_inputs()),
            "xStepW holds .x for both components, 4 X-states x 64 inputs each")

    # --- .z is NOT sticky (the frozen xStep overwrites it) ---
    zs2 = [("x", False, False), ("z", False, False)]
    zi2 = [("one", "one", "one"), ("one", "zero", "one")]
    c.equal(xstepW(zs2, zi2, 1)[0], "zero", ".z at j = 1 is overwritten by .zero")
    c.check(not all(xstepW([s, s], [i, i], 0)[0] == s[0]
                    for s in all_states() if s[0] == "z" for i in all_inputs()),
            ".z stickiness is not a property of the frozen table")

    # --- multi-cycle sticky hold along the point-wise xRunW trajectory ---
    c.equal(xrunW(w2_stream, 1, 0)[0], "x", "xRunW at cycle 1 holds X at j = 0")
    c.check(all(xrunW(w2_stream, t, 0)[0] == "x" for t in range(1, 13)),
            "xSticky_until_clear_width: X held at cycles 1..12 at j = 0")
    c.check(all(xrunW(w2_stream, t, 1)[0] == "x" for t in range(1, 13)),
            "xSticky_until_clear_width: X held at cycles 1..12 at j = 1")

    # --- reset-uninitialized boundary, component-indexed ---
    c.equal(xdet(xreset(s2[1])), "top", "xDet (xReset (s 1)) = .top")
    c.check(xstep(xreset(s2[1]), i2[1])[1] is False,
            "underRst deasserts after one step at j = 1")
    c.check(all(gamma(xdet(s), s[0]) for s in all_states()),
            "detector soundness over all 16 concrete states")

    # --- mux soundness and the W = 2 false-positive witness ---
    c.check(all(gamma(xdet(xmux(cc, t, f)), mux4(cc, t[0], f[0]))
                for cc in FOUR for t in all_states() for f in all_states()),
            "xMux_sound: gamma at 4 x 16 x 16 selections")
    cm = ["x", "x"]
    tm = [("one", False, False), ("one", False, False)]
    c.equal(xdet(xmuxW(cm, tm, tm, 0)), "top", "detector says .top at j = 0")
    c.check(xfree(mux4(cm[0], "one", "one")),
            "mux4 .x .one .one is X-free")
    c.check(xdet(xmuxW(cm, tm, tm, 0)) == "top"
            and xfree(mux4(cm[0], tm[0][0], tm[0][0])),
            "xMux_false_positive_width witness at W = 2, j = 0")

    # --- W = 1 reduces to the frozen 1-bit theorem ---
    s1, i1 = [("x", False, False)], [("one", "one", "one")]
    c.equal(xstepW(s1, i1, 0), xstep(s1[0], i1[0]),
            "W = 1 xStepW is definitionally the 1-bit xStep")
    c.equal(xstepW(s1, i1, 0)[0], "x", "W = 1 xHold_step_width holds")
    c.equal(xstep(s1[0], i1[0])[0], "x", "W = 1 result equals 1-bit xHold_step")
    c.check(all(xrunW(w1_stream, t, 0) == xrun(lambda n: w1_stream(n)[0], t)
                for t in range(8)),
            "W = 1 xRunW equals the 1-bit xRun for cycles 0..7")
    c.check(all(len(w2_stream(n)) == 2 for n in range(4)),
            "W = 2 witness has two components at every cycle")

    # --- sabotage sensitivity: a cross-check that cannot fail is decoration ---
    c.check(not all(xstepW([s, s], [i, i], 0, clear_x=True)[0] == "x"
                    for s in x_states for i in all_inputs()),
            "sabotage: a clearing xStepW is detected")
    c.check(xstepW(zs2, zi2, 1, z_sticky=True)[0] == "z"
            and xstepW(zs2, zi2, 1)[0] == "zero",
            "sabotage: a .z-sticky xStepW is detected")
    c.check(not any(xdet(xmuxW(cm, tm, tm, 0, mark_none=True)) == "top"
                    and xfree(mux4(cm[0], tm[0][0], tm[0][0]))
                    for _ in (0,)),
            "sabotage: ignoring the X select kills the false-positive witness")
    c.check(xdet(xmux("z", tm[0], tm[0], mark_x_only=True)) != "top",
            "sabotage: ignoring the Z select breaks conservativeness")
    c.check(xdet(("one", True, False), ignore_rst=True) != "top",
            "sabotage: dropping the reset gate breaks a reset-gated witness")
    c.check(xdet(("one", False, True), ignore_mux=True) != "top",
            "sabotage: dropping the mux marker breaks conservativeness")
    c.check(not all(xrunW(w2_stream, t, 0, step=lambda s, i: xstep(s, i, clear_x=True))[0]
                    == "x" for t in range(1, 5)),
            "sabotage: clearing X breaks the multi-cycle sticky witness")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Independent Verifier cross-check for `stateful-x-detector`.

Re-implemented from the frozen contract's `nl_spec` / `frozen_definitions`,
NOT from the Lean proof.  The concrete domain is finite:

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    Dom       = cst False | cst True | taint | top
    gamma(top, v) = True;  gamma(cst b, v) = (v == ofBool b)

We enumerate *every* state / input / select combination in the finite domain
and check the contract's concrete witnesses, the hold invariant, the reset
boundary, the detector soundness, the mux table and the false-positive witness.
A deliberately sabotaged model is checked to be rejected, so the cross-check
can actually fail.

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


# ---- four-valued tables (independent transcription of the LRM one-bit rows) ----

def mux4(c: str, t: str, f: str) -> str:
    if c == "zero":
        return f
    if c == "one":
        return t
    return t if t == f else "x"


def of_bool(b: bool) -> str:
    return "one" if b else "zero"


def alpha(v: str):
    return {"zero": False, "one": True}.get(v, None)


def xfree(v: str) -> bool:
    return alpha(v) is not None


def gamma(dom, v: str) -> bool:
    if dom == "top":
        return True
    if dom == "taint":
        return v in ("zero", "one")
    # dom is ("cst", b)
    return v == of_bool(dom[1])


# ---- the stateful detector (independent re-implementation) ----

def xstep(s, i):
    reg, _under, _mux = s
    return ("x" if reg == "x" else i[1], False, False)


def xrun(inp, t: int):
    s = ("zero", False, False)
    for n in range(t):
        s = xstep(s, inp(n))
    return s


def xreset(s):
    return ("x", True, False)


def xdet(s, *, ignore_mux: bool = False, ignore_rst: bool = False):
    reg, under, mux = s
    if (under and not ignore_rst) or (mux and not ignore_mux):
        return "top"
    if reg == "zero":
        return ("cst", False)
    if reg == "one":
        return ("cst", True)
    return "top"


def xmux(c, t, f, *, mark_x_only: bool = False, mark_none: bool = False):
    tr, tu, tm = t
    fr, fu, fm = f
    if mark_none:
        flag = False
    elif mark_x_only:
        flag = c == "x"
    else:
        flag = c in ("x", "z")
    return (mux4(c, tr, fr), tu and fu, flag)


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


def hold_pred() -> bool:
    """xStep holds .x for every state with reg=.x and every sampled input."""
    return all(
        xstep(s, i)[0] == "x"
        for s in all_states() if s[0] == "x"
        for i in all_inputs()
    )


def reset_pred() -> bool:
    """xReset sets reg=.x and underRst=true; one step deasserts it."""
    for s in all_states():
        r = xreset(s)
        if r[0] != "x" or r[1] is not True:
            return False
        for i in all_inputs():
            if xstep(r, i)[1] is not False:
                return False
    return True


def det_sound_pred(model=xdet) -> bool:
    return all(gamma(model(s), s[0]) for s in all_states())


def mux_sound_pred(model=xmux) -> bool:
    for c in FOUR:
        for t in all_states():
            for f in all_states():
                s = model(c, t, f)
                if not gamma(xdet(s), mux4(c, t[0], f[0])):
                    return False
    return True


def fp_pred(c="x", model=xmux) -> bool:
    """The contract's false-positive witness at (c, one, one, flags false)."""
    s = model(c, ("one", False, False), ("one", False, False))
    return xdet(s) == "top" and xfree(mux4(c, "one", "one"))


def main() -> int:
    c = Checker("stateful-x-detector")

    # --- concrete four-valued table witnesses ---
    c.equal(mux4("x", "one", "zero"), "x", "mux4 .x .one .zero")
    c.equal(mux4("x", "one", "one"), "one", "mux4 .x .one .one")
    c.equal(mux4("z", "one", "one"), "one", "mux4 .z .one .one")
    c.check(xfree("one") and not xfree("x") and not xfree("z"), "XFree domain")

    # --- concrete states from the contract's vacuity witness ---
    xs = ("x", False, False)
    rs = ("zero", True, False)
    os_ = ("one", False, False)
    c.equal(xdet(xs), "top", "detector(reg=.x, underRst=false) = top")
    c.equal(xdet(rs), "top", "detector(reg=.zero, underRst=true) = top")
    c.equal(xdet(os_), ("cst", True), "detector(reg=.one) = cst true")
    c.check(gamma(xdet(os_), os_[0]), "gamma(cst true, one)")
    c.check(gamma(xdet(xs), xs[0]), "gamma(top, x)")

    # --- one-step and multi-cycle hold ---
    c.check(hold_pred(), "xStep holds .x for all 16 X-states x 64 inputs")
    c.check(reset_pred(), "xReset sets .x/true and xStep deasserts for all inputs")

    def xinp(n: int):
        return ("one", "x", "zero") if n == 0 else ("zero", "one", "zero")

    c.equal(xrun(xinp, 1)[0], "x", "xRun at cycle 1 holds X")
    c.equal(xrun(xinp, 2)[0], "x", "xRun_hold at cycle 2")
    c.check(all(xrun(xinp, t)[0] == "x" for t in range(1, 13)),
            "xSticky_until_clear holds X at cycles 1..12")
    c.check(xrun(lambda n: ("zero", "one", "zero"), 3)[0] == "one",
            "xRun from a known stream yields a known bit")

    # --- detector soundness over the full finite domain ---
    c.check(det_sound_pred(), "gamma(xDet s) s.reg for all 16 states")
    c.check(mux_sound_pred(),
            "gamma(xDet (xMux c t f), mux4 c t.reg f.reg) for 4x16x16")
    c.check(mux_sound_pred(model=lambda cc, t, f: xmux(cc, t, f, mark_x_only=True)),
            "mux soundness still holds when Z is unmarked (soundness is not the witness)")

    # --- false-positive witnesses ---
    c.check(fp_pred("x"), "false positive at c=.x (detector top, mux X-free)")
    c.check(fp_pred("z"), "false positive at c=.z (detector top, mux X-free)")

    # --- sabotage sensitivity: the checks above must reject broken models ---
    def bad_step(s, i):
        reg = "zero" if s[0] == "x" else i[1]
        return (reg, False, False)

    c.check(not all(bad_step(s, i)[0] == "x"
                    for s in all_states() if s[0] == "x" for i in all_inputs()),
            "sabotage: a clearing xStep is detected")

    c.check(not fp_pred("x", model=lambda cc, t, f: xmux(cc, t, f, mark_none=True)),
            "sabotage: ignoring the X select kills the false-positive witness")
    c.check(not fp_pred("z", model=lambda cc, t, f: xmux(cc, t, f, mark_x_only=True)),
            "sabotage: ignoring the Z select kills the Z witness")
    c.check(xdet(rs, ignore_rst=True) != "top",
            "sabotage: dropping the reset gate breaks the reset witness")
    c.check(xdet(("one", False, True), ignore_mux=True) != "top",
            "sabotage: dropping the mux marker breaks a conservative witness")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

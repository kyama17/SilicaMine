#!/usr/bin/env python3
"""Independent Verifier cross-check for `x-reset-sticky` (issue #85).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  The model is finite and
exact:

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    obs       = 0 / 1  (compared with exact Fractions)

We re-implement: the absorbing `xStep`, the `xReset`-image initial state
(reg = x, underRst = true, muxX = false), the point-wise reset-seeded
trajectory, `xTopObs` and the X-free ideal `xFreeStreamSpec` at one
component (W = 1 transcription; the Lean statement is point-wise in j).
We verify, for all-known, all-X, all-zero and alternating sample streams,
that reg = x at every cycle 1..50 while underRst = false from cycle 1
(flag/reg separation), that the observation gap against the X-free ideal
at cycle 1 is exactly 1 (exceeding eps = 1/2 and 9/10 for every shift l),
and that no bound B <= 50 clears the X (bounded-release contrast).
Deliberately wrong sabotage variants (clear-after-release, known-init,
no-gap observation) must be detected.
Standard library only, no Lean import, no shared code with the proof.

Final line: Checker.finish() -> {"task_id": ..., "checks": ..., "failures": [],
"pass": true}.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

FOUR = ("zero", "one", "x", "z")
BOOLS = (False, True)
ZERO_STATE = ("zero", False, False)
# xReset image: insensitive to the prior state (reg = x, underRst, muxX clear).
RESET_INIT = ("x", True, False)
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)


# ---- frozen one-bit tables, independently transcribed ----

def of_bool(b: bool) -> str:
    return "one" if b else "zero"


def xstep(s, i, *, clear_after_release: bool = False):
    """One clock edge: .x is absorbing; both flags are deasserted.

    `clear_after_release` is a deliberately wrong model used only by a
    sabotage check: once underRst has cleared, an X register resolves to
    the sampled input.
    """
    if clear_after_release and s[0] == "x" and not s[1]:
        reg = i[1]
    elif s[0] == "x":
        reg = "x"
    else:
        reg = i[1]
    return (reg, False, False)


def xreset(s):
    """Frozen reset: register X, reset flag asserted, mux marker cleared."""
    return ("x", True, False)


def xrun_reset(inp, t: int, *, init=RESET_INIT, clear_after_release: bool = False):
    """Reset-seeded trajectory: cycle 0 is the xReset image."""
    s = init
    for n in range(t):
        s = xstep(s, inp(n), clear_after_release=clear_after_release)
    return s


def xdet(s, *, ignore_x: bool = False):
    reg, under, mux = s
    if under or mux:
        return "top"
    if reg == "zero":
        return ("cst", False)
    if reg == "one":
        return ("cst", True)
    if ignore_x:
        return ("cst", False)
    return "top"


def x_top_obs(s, *, no_gap: bool = False) -> Fraction:
    """1 for a top verdict, 0 otherwise; `no_gap` is a sabotage switch."""
    if xdet(s) == "top" and not no_gap:
        return ONE
    return ZERO


def x_free_spec_reg(inp, t: int, d: bool):
    """Component j's ideal register: known image of inData, X/Z defaulted."""
    data = inp(t)[1]
    b = True if data == "one" else False if data == "zero" else d
    return of_bool(b)


def spec_obs(inp, t: int, d: bool, *, no_gap: bool = False) -> Fraction:
    s = (x_free_spec_reg(inp, t, d), False, False)
    return x_top_obs(s, no_gap=no_gap)


# ---- witness streams (transcribed from the contract, not from the proof) ----

def all_known(n: int):
    return ("one", "one", "one")


def all_zero(n: int):
    return ("one", "zero", "one")


def all_x(n: int):
    return ("one", "x", "one")


def alternating(n: int):
    return ("one", "one" if n % 2 == 0 else "zero", "one")


def alternating_x(n: int):
    return ("one", "x" if n % 2 == 0 else "one", "one")


STREAMS = {
    "all-known": all_known,
    "all-zero": all_zero,
    "all-X": all_x,
    "alternating": alternating,
    "alternating-X": alternating_x,
}


def all_states():
    for reg, under, mux in product(FOUR, BOOLS, BOOLS):
        yield (reg, under, mux)


def all_inputs():
    for iv, data, ordy in product(FOUR, FOUR, FOUR):
        yield (iv, data, ordy)


def main() -> int:
    c = Checker("x-reset-sticky")

    # --- frozen step / reset / detector tables ---
    c.check(all(xreset(s) == RESET_INIT for s in all_states()),
            "xReset: every state resets to (x, true, false)")
    c.check(all(xstep(RESET_INIT, i)[0] == "x" and xstep(RESET_INIT, i)[1] is False
                for i in all_inputs()),
            "flag/reg separation (1-bit): one step from xReset clears underRst, keeps reg x")
    c.check(all(xstep(s, i)[0] == "x" for s in all_states() if s[0] == "x"
                for i in all_inputs()),
            "xStep: .x is absorbing for all 16 states x 64 inputs")
    c.check(all(xstep(ZERO_STATE, i)[0] == i[1] for i in all_inputs()),
            "xStep: a known register takes the sampled input")
    c.check(all(xdet(s) == "top" for s in all_states() if s[0] in ("x", "z")),
            "xDet: x/z map to top")
    c.check(xdet(RESET_INIT) == "top", "xDet: the reset image is top (underRst)")

    # --- forall-input persistence, cycles 1..50, every stream ---
    for name, inp in STREAMS.items():
        c.check(xrun_reset(inp, 0) == RESET_INIT,
                f"{name}: cycle 0 is the xReset image (reg x, underRst true)")
        for t in range(1, 51):
            state = xrun_reset(inp, t)
            c.equal(state[0], "x", f"{name}: reg = x at cycle {t}")
            c.check(state[1] is False, f"{name}: underRst = false at cycle {t}")
            c.check(state[2] is False, f"{name}: muxX = false at cycle {t}")

    # --- observation gap exactly 1 against the X-free ideal at cycle 1 ---
    for name, inp in STREAMS.items():
        for l in (0, 1, 2, 3, 7, 11, 49):
            circuit = x_top_obs(xrun_reset(inp, 1 + l))
            ideal = spec_obs(inp, 1, False)
            c.equal(circuit, ONE, f"{name}: circuit observation at 1 + {l} is 1")
            c.equal(ideal, ZERO, f"{name}: X-free ideal observation at cycle 1 is 0")
            gap = abs(circuit - ideal)
            c.equal(gap, ONE, f"{name}: observation gap is exactly 1 at shift {l}")
            for eps in (Fraction(1, 2), Fraction(9, 10)):
                c.lt(eps, gap, f"{name}: eps {eps} < gap 1 => LatencyRefines fails at shift {l}")

    # --- exact arithmetic: 1/2, 9/10, 99/100 all strictly below 1 ---
    c.lt(Fraction(1, 2), ONE, "1/2 < 1")
    c.lt(Fraction(9, 10), ONE, "9/10 < 1")
    c.lt(Fraction(99, 100), ONE, "99/100 < 1")
    c.le(ONE, ONE, "eps = 1 is NOT refuted by the gap-1 witness")

    # --- bounded-release contrast: no bound B <= 50 clears the X ---
    for B in (0, 1, 2, 10, 49, 50):
        k = B + 1
        c.check(B < k, f"bound {B}: chosen cycle index k = B + 1 exceeds B")
        for name, inp in STREAMS.items():
            c.equal(xrun_reset(inp, 1 + k)[0], "x",
                    f"bound {B}: reg still x beyond it at cycle 1 + {k} ({name})")

    # --- sabotage sensitivity: a cross-check that cannot fail is decoration ---
    c.check(not all(xrun_reset(all_known, t, clear_after_release=True)[0] == "x"
                    for t in range(1, 51)),
            "sabotage: clear-after-release variant is detected (X resolves at cycle 2)")
    c.equal(xrun_reset(all_known, 2, clear_after_release=True)[0], "one",
            "sabotage: clear-after-release takes the sampled known input at cycle 2")
    c.check(not all(xrun_reset(all_known, t, init=ZERO_STATE)[0] == "x"
                    for t in range(1, 51)),
            "sabotage: known-init variant is detected (no reset-origin X)")
    c.equal(xrun_reset(all_known, 1, init=ZERO_STATE)[0], "one",
            "sabotage: known-init takes the sampled input at cycle 1")
    c.check(x_top_obs(xrun_reset(all_known, 3), no_gap=True) == ZERO
            and x_top_obs(xrun_reset(all_known, 3)) == ONE,
            "sabotage: dropping the top observation closes the gap")
    c.check(xdet(("x", False, False), ignore_x=True) != "top",
            "sabotage: ignoring an X register breaks the detector verdict")
    c.check(not all(xstep(s, i, clear_after_release=True)[0] == "x"
                    for s in all_states() if s[0] == "x" and not s[1]
                    for i in all_inputs()),
            "sabotage: a clearing step is detected on released X states")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

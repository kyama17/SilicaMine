#!/usr/bin/env python3
"""Independent Verifier cross-check for `x-timing-latency` (issue #73, cand. 4).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  The model is finite and
exact:

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    Dom       = cst False | cst True | taint | top
    obs       = 0 / 1  (compared with exact Fractions)

We re-implement: the absorbing `xStep` / point-wise `xRunW`, the `xShadowCircuit`
trajectory, `xTopObs`, `xFreeStreamSpec`, `xDefObs`, `XDefaultAt`; verify the
cycle-0 X injection produces observation 1 at cycle 1 + l and 0 in the ideal at
cycle 1 (gap exactly 1, exceeding eps = 1/2 and 9/10 for every l); verify the
X-default interpretation agrees with the ideal on the shift-one repair witness
that *does* hold; and verify the two counterexamples that refute the frozen
general repair claim.  Deliberately wrong sabotage variants must be detected.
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
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)


# ---- frozen one-bit tables, independently transcribed ----

def of_bool(b: bool) -> str:
    return "one" if b else "zero"


def xstep(s, i, *, clear_x: bool = False):
    """One clock edge: .x is absorbing; both flags are deasserted.

    `clear_x` is a deliberately wrong model used only by a sabotage check.
    """
    reg = "zero" if clear_x and s[0] == "x" else ("x" if s[0] == "x" else i[1])
    return (reg, False, False)


def xrun(inp, t: int, *, clear_x: bool = False):
    s = ZERO_STATE
    for n in range(t):
        s = xstep(s, inp(n), clear_x=clear_x)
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


def x_free_spec(inp, t: int, d: bool):
    """Component j's ideal state: known image of inData, X/Z defaulted to d."""
    data = inp(t)[1]
    b = True if data == "one" else False if data == "zero" else d
    return {"reg": of_bool(b), "underRst": False, "muxX": False}


def spec_obs(inp, t: int, d: bool, *, no_gap: bool = False) -> Fraction:
    s = (x_free_spec(inp, t, d)["reg"], False, False)
    return x_top_obs(s, no_gap=no_gap)


def x_def_obs(s, d: bool, *, ignore_default: bool = False) -> Fraction:
    verdict = xdet(s)
    if verdict == "top":
        if ignore_default:
            return ZERO
        return ONE if d else ZERO
    return ONE if verdict[1] else ZERO


def x_default_at(inp, tau: int, d: bool) -> bool:
    return inp(tau)[1] == of_bool(d)


# ---- witnesses (transcribed from the contract, not from the proof) ----

def inject_stream(n: int):
    """Cycle 0 samples x at component j (W = 1, j = 0); later known one."""
    return ("one", "x" if n == 0 else "one", "one")


def all_default_stream(d: bool):
    return lambda n: ("one", of_bool(d), "one")


def l2_stream():
    """Cycle 0 zero, cycle 1 one, cycles >= 2 default zero (d = false)."""
    return lambda n: ("one", "zero" if n == 0 else "one" if n == 1 else "zero", "one")


def all_states():
    for reg, under, mux in product(FOUR, BOOLS, BOOLS):
        yield (reg, under, mux)


def all_inputs():
    for iv, data, ordy in product(FOUR, FOUR, FOUR):
        yield (iv, data, ordy)


def main() -> int:
    c = Checker("x-timing-latency")

    # --- frozen step / detector tables ---
    c.check(all(xstep(s, i)[0] == "x" for s in all_states() if s[0] == "x"
                for i in all_inputs()),
            "xStep: .x is absorbing for all 4 states x 64 inputs")
    c.check(all(xstep(ZERO_STATE, i)[0] == i[1] for i in all_inputs()),
            "xStep: a known register takes the sampled input")
    c.check(all(xdet(s) == "top" for s in all_states() if s[0] in ("x", "z")),
            "xDet: x/z map to top")
    c.check(all(xdet(s)[0] == "cst" for s in all_states()
                if s[0] in ("zero", "one") and not s[1] and not s[2]),
            "xDet: zero/one map to a known constant when the flags are clear")

    # --- gap-1 impossibility for every l, eps = 1/2 and 9/10 ---
    for l in (0, 1, 2, 3, 7, 11):
        state = xrun(inject_stream, 1 + l)
        c.equal(state[0], "x", f"cycle-0 X injection persists to cycle 1 + {l}")
        circuit = x_top_obs(state)
        ideal = spec_obs(inject_stream, 1, False)
        c.equal(circuit, ONE, f"circuit observation at 1 + {l} is 1")
        c.equal(ideal, ZERO, "X-free ideal observation at cycle 1 is 0")
        gap = abs(circuit - ideal)
        c.equal(gap, ONE, f"observation gap is exactly 1 at shift {l}")
        for eps in (Fraction(1, 2), Fraction(9, 10)):
            c.lt(eps, gap, f"eps {eps} < gap 1 => LatencyRefines fails at shift {l}")

    # --- exact arithmetic: 1/2, 9/10, 99/100 all strictly below 1 ---
    c.lt(Fraction(1, 2), ONE, "1/2 < 1")
    c.lt(Fraction(9, 10), ONE, "9/10 < 1")
    c.lt(Fraction(99, 100), ONE, "99/100 < 1")
    c.le(ONE, ONE, "eps = 1 is NOT refuted by the gap-1 witness")

    # --- shift-one repair witness under XDefaultAt (the genuine repair) ---
    for d in BOOLS:
        for data in FOUR:
            def inp(n, d=d, data=data):
                return ("one", data if n == 0 else of_bool(d), "one")
            c.check(all(x_default_at(inp, n + 1, d) for n in range(6)),
                    f"XDefaultAt holds at cycles >= 1 (d={d})")
            same = all(
                x_def_obs(xrun(inp, t + 1), d)
                == x_def_obs((x_free_spec(inp, t, d)["reg"], False, False), d)
                for t in range(7)
            )
            c.check(same, f"shift-one X-default recovery at d={d}, inData0={data}")

    # --- kernel-checked refutations of the frozen general repair claim ---
    # l = 0, d = true: all-one stream satisfies XDefaultAt, circuit observes 0
    # at cycle 0 (known-zero init), ideal observes the default 1.
    inp0 = all_default_stream(True)
    c.check(all(x_default_at(inp0, t + 0, True) for t in range(6)),
            "l=0,d=true: all-one stream satisfies XDefaultAt")
    c.equal(x_def_obs(xrun(inp0, 0), True), ZERO, "l=0: circuit init observes 0")
    c.equal(x_def_obs((x_free_spec(inp0, 0, True)["reg"], False, False), True),
            ONE, "l=0,d=true: ideal observes 1")
    c.equal(abs(x_def_obs(xrun(inp0, 0), True)
                - x_def_obs((x_free_spec(inp0, 0, True)["reg"], False, False), True)),
            ONE, "l=0,d=true refutation gap is exactly 1")

    # l = 2, d = false: XDefaultAt constrains cycles >= 2 only; cycle 1 one
    # reaches the circuit at cycle 2 while the spec reads cycle 0 zero.
    inp2 = l2_stream()
    c.check(all(x_default_at(inp2, t + 2, False) for t in range(6)),
            "l=2,d=false: stream satisfies XDefaultAt at every cycle t+2")
    c.equal(x_def_obs(xrun(inp2, 2), False), ONE, "l=2: circuit observes cycle-1 one")
    c.equal(x_def_obs((x_free_spec(inp2, 0, False)["reg"], False, False), False),
            ZERO, "l=2: ideal observes cycle-0 zero")
    c.equal(abs(x_def_obs(xrun(inp2, 2), False)
                - x_def_obs((x_free_spec(inp2, 0, False)["reg"], False, False), False)),
            ONE, "l=2,d=false refutation gap is exactly 1")

    # --- sabotage sensitivity: a cross-check that cannot fail is decoration ---
    c.check(not all(xstep(s, i, clear_x=True)[0] == "x"
                    for s in all_states() if s[0] == "x" for i in all_inputs()),
            "sabotage: a clearing xStep is detected")
    c.check(x_top_obs(xrun(inject_stream, 3), no_gap=True) == ZERO
            and x_top_obs(xrun(inject_stream, 3)) == ONE,
            "sabotage: dropping the top observation closes the gap")
    c.check(xdet(("x", False, False), ignore_x=True) != "top",
            "sabotage: ignoring an X register breaks the detector verdict")
    c.check(not all(
                x_def_obs(xrun(inject_stream, t + 1), True, ignore_default=True)
                == x_def_obs((x_free_spec(inject_stream, t, True)["reg"], False, False),
                             True, ignore_default=True)
                for t in range(1, 5)),
            "sabotage: ignoring the default breaks sticky-X recovery")
    c.check(not all(xrun(inject_stream, 1 + l, clear_x=True)[0] == "x"
                    for l in range(5)),
            "sabotage: clearing X breaks the multi-cycle gap witness")
    c.check(all(x_def_obs(xrun(inject_stream, 1 + l), False) == ZERO
                for l in range(5)),
            "default interpretation: sticky top reads as the default d=false -> 0")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Independent Verifier cross-check for `x-sram-uninit` (issue #89).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  The model is finite and
exact:

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    array     = tuple of D XStates (D = 2 below)
    obs       = 0 / 1  (compared with exact Fractions)

We re-implement: the new sparse `Function.update` `memUninitStep` (an asserted
write `we = .one` sets only the target cell to `(din, False, False)`, clearing
the per-cell uninitialized flag `underRst` and clearing `muxX`; no asserted
write is the identity), the all-uninitialized `memUninitCircuit` trajectory
(`init` every cell `(x, True, False)`), `xTopObs`, and the frozen X-free ideal
`xFreeStreamSpec` transported along `sramToSkidInput` as `memFreeStreamSpec`.
The step is NOT frozen absorbing `xStep`, and there is no R-W collision branch
(#87 owns collision).

We verify at D = 2 that a cycle-0 write to cell 0 initializes only cell 0
(reg `.one`, underRst false) while clean neighbour cell 1 stays uninitialized
(reg `.x`, underRst true), that unwritten cell 1 persists as the exact
uninitialized cell under arbitrary other-address writes/reads/no-writes while
initialized cell 0 remains underRst false under arbitrary later writes, that
on the explicit no-write witness stream `memUninitStream 0` the circuit
observes 1 at cycle 1 + l and the transported ideal observes 0 at cycle 1 so
the gap is exactly 1 (1 > eps for eps = 1/2, 9/10), and that deliberately
wrong sabotage variants (write keeps uninit flag, whole-array init, no-write
clears flag) are detected.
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
UNINIT_STATE = ("x", True, False)   # width image of frozen xReset
TARGET_STATE = ("one", False, False)
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
D = 2


# ---- frozen observation layer, independently transcribed ----

def xdet(s):
    reg, under, mux = s
    if under or mux:
        return "top"
    if reg == "zero":
        return ("cst", False)
    if reg == "one":
        return ("cst", True)
    return "top"


def x_top_obs_at(state, a) -> Fraction:
    return ONE if xdet(state[a]) == "top" else ZERO


# ---- sparse uninitialized-memory step, transcribed from the contract ----

def mem_uninit_step(state, inp, *, variant="correct"):
    """inp = (waddr, raddr, we, re, din); state is a tuple of XStates.

    A cell separates its data register `reg` (index 0) from the per-cell
    uninitialized flag `underRst` (index 1) and the frozen mux marker (2).
    An asserted write initializes only the target cell.  `variant` selects a
    deliberately wrong sabotage model: write_keeps_flag (asserted write copies
    the old underRst instead of clearing it), whole_array (asserted write
    initializes every cell), read_clears_flag (no-write branch clears
    underRst at the addressed cell).
    """
    waddr, _raddr, we, _re, din = inp
    if we != "one":
        if variant == "read_clears_flag":
            out = list(state)
            r, _u, m = out[waddr]
            out[waddr] = (r, False, m)
            return tuple(out)
        return state
    if variant == "whole_array":
        return tuple((din, False, False) for _ in state)
    if variant == "write_keeps_flag":
        new = (din, state[waddr][1], False)
    else:
        new = (din, False, False)
    out = list(state)
    out[waddr] = new
    return tuple(out)


def mem_uninit_run(inp, t: int, *, variant="correct"):
    """All-uninitialized init; cycle t+1 steps mem_uninit_step on input t."""
    s = tuple(UNINIT_STATE for _ in range(D))
    for n in range(t):
        s = mem_uninit_step(s, inp(n), variant=variant)
    return s


def mem_uninit_stream(a: int):
    """Every cycle: all-known read/no-write access to cell a, din = one."""
    def inp(_n: int):
        return (a, a, "zero", "one", "one")
    return inp


def sram_to_skid(inp):
    """Component k carries din at waddr, known .one elsewhere."""
    waddr, _raddr, _we, _re, din = inp
    return tuple(("one", din if k == waddr else "one", "one") for k in range(D))


def transported_spec_state(inp_stream, t: int, a: int, d: bool = False):
    """Frozen xFreeStreamSpec on the converted stream, at component a."""
    converted = sram_to_skid(inp_stream(t))
    data = converted[a][1]
    b = True if data == "one" else False if data == "zero" else d
    reg = "one" if b else "zero"
    return tuple(
        (reg, False, False) if k == a else ("zero", False, False)
        for k in range(D)
    )


def spec_obs(inp_stream, t: int, a: int, d: bool = False) -> Fraction:
    return x_top_obs_at(transported_spec_state(inp_stream, t, a, d), a)


def all_states():
    for reg, under, mux in product(FOUR, BOOLS, BOOLS):
        yield (reg, under, mux)


def all_inputs():
    for waddr, raddr, we, re, din in product(range(D), range(D), FOUR, FOUR, FOUR):
        yield (waddr, raddr, we, re, din)


def all_arrays():
    for s0 in all_states():
        for s1 in all_states():
            yield (s0, s1)


# Later accesses that do not write cell 1: writes/reads/no-writes at cell 0
# (and reads/no-writes at cell 1, whose waddr is not asserted as a write).
LATER_ACCESSES = [
    (0, 1, "one", "zero", "zero"),    # other-address write to cell 0, din zero
    (0, 0, "one", "one", "x"),        # other-address write to cell 0, din x
    (0, 0, "one", "one", "z"),        # other-address write to cell 0, din z
    (0, 1, "one", "zero", "one"),     # other-address write to cell 0, din one
    (1, 1, "zero", "one", "one"),     # read-only at cell 1
    (0, 0, "zero", "one", "one"),     # no-write (read) at cell 0
    (1, 0, "zero", "zero", "x"),      # no asserted write/read
]


def main() -> int:
    c = Checker("x-sram-uninit")
    stream0 = mem_uninit_stream(0)

    # --- exhaustive sparse uninit-step properties at D = 2 ---
    def write_only_target_ok(s, i):
        if i[2] != "one":
            return True
        nxt = mem_uninit_step(s, i)
        target, other = i[0], 1 - i[0]
        return nxt[target] == (i[4], False, False) and nxt[other] == s[other]

    def other_cell_ok(s, i, a):
        if i[2] == "one" and a == i[0]:
            return True
        return mem_uninit_step(s, i)[a] == s[a]

    def initialized_flag_ok(s, i, a):
        if s[a][1] is not False:
            return True
        return mem_uninit_step(s, i)[a][1] is False

    c.check(all(write_only_target_ok(s, i) for s in all_arrays() for i in all_inputs()),
            "memUninitStep: asserted write initializes only the target cell "
            "(reg := din, underRst := false) and preserves clean neighbour "
            "(exhaustive over 256 arrays x 256 inputs)")
    c.check(all(other_cell_ok(s, i, a) for s in all_arrays() for i in all_inputs()
                for a in range(D)),
            "memUninit_step_preserves_other_cell: a cell is unchanged when "
            "there is no asserted write or the write targets another address "
            "(exhaustive, both cells)")
    c.check(all(initialized_flag_ok(s, i, a) for s in all_arrays() for i in all_inputs()
                for a in range(D)),
            "memUninit_step_preserves_initialized: underRst = false is "
            "monotone under every access, even overwriting reg (exhaustive)")
    c.check(all(mem_uninit_step(s, i) == s for s in all_arrays() for i in all_inputs()
                if i[2] != "one"),
            "memUninitStep: no asserted write is the identity on both cells "
            "(exhaustive)")

    # --- cycle-0 write to cell 0: target-only initialization at D = 2 ---
    def write_then_read(n: int):
        if n == 0:
            return (0, 1, "one", "zero", "one")
        return (1, 1, "zero", "one", "one")

    at1 = mem_uninit_run(write_then_read, 1)
    c.equal(at1[0], TARGET_STATE,
            "cycle-0 write to cell 0: target reg = one, underRst = false, muxX = false")
    c.equal(at1[1], UNINIT_STATE,
            "cycle-0 write to cell 0: clean neighbour cell 1 stays uninitialized "
            "(reg = x, underRst = true, muxX = false)")

    # --- unwritten cell 1 persists; initialized cell 0 flag stays false ---
    s = at1
    c.equal(s[1], UNINIT_STATE, "initialized cell 0: neighbour 1 uninitialized at cycle 1")
    for idx, acc in enumerate(LATER_ACCESSES):
        s = mem_uninit_step(s, acc)
        c.equal(s[1], UNINIT_STATE,
                f"unwritten cell 1 persists as uninit after later access {idx} {acc}")
        c.equal(s[0][1], False,
                f"initialized cell 0 underRst stays false after later access {idx} {acc}")

    # arbitrary other-address write stream: cell 1 never written, cell 0 initialized
    def other_write_stream(n: int):
        return (0, 1, "one", "zero", "zero" if n > 0 else "one")

    for l in (0, 1, 2, 3, 7, 11, 49):
        st = mem_uninit_run(other_write_stream, 1 + l)
        c.equal(st[1], UNINIT_STATE,
                f"other-address write stream: cell 1 still uninit at cycle 1 + {l}")
        c.equal(st[0][1], False,
                f"other-address write stream: cell 0 underRst false at cycle 1 + {l}")
    c.equal(mem_uninit_run(other_write_stream, 5)[0][0], "zero",
            "later write to initialized cell 0 replaces reg with din = zero")
    c.equal(mem_uninit_run(other_write_stream, 5)[0][1], False,
            "later write to initialized cell 0 never reasserts underRst")

    # --- witness stream persistence and observation gap exactly 1 ---
    for l in (0, 1, 2, 3, 7, 11, 49):
        st = mem_uninit_run(stream0, 1 + l)
        c.equal(st[0][0], "x", f"witness stream: cell 0 reg = x at cycle 1 + {l}")
        c.equal(st[0][1], True, f"witness stream: cell 0 underRst = true at cycle 1 + {l}")
        c.equal(st[1], UNINIT_STATE,
                f"witness stream: cell 1 still uninit at cycle 1 + {l}")
        circuit = x_top_obs_at(st, 0)
        ideal = spec_obs(stream0, 1, 0, False)
        c.equal(circuit, ONE, f"circuit observation at 1 + {l} is 1")
        c.equal(ideal, ZERO, "transported ideal observation at cycle 1 is 0")
        gap = abs(circuit - ideal)
        c.equal(gap, ONE, f"observation gap is exactly 1 at shift {l}")
        for eps in (Fraction(1, 2), Fraction(9, 10)):
            c.lt(eps, gap, f"eps {eps} < gap 1 => LatencyRefines fails at shift {l}")
    c.lt(Fraction(99, 100), ONE, "99/100 < 1")
    c.le(ONE, ONE, "eps = 1 is NOT refuted by the gap-1 witness")

    # --- transport adapter equals the frozen spec on the converted stream ---
    c.check(all(transported_spec_state(stream0, t, 0, False)[0][0]
                == ("one" if sram_to_skid(stream0(t))[0][1] == "one"
                    else "zero" if sram_to_skid(stream0(t))[0][1] == "zero"
                    else "zero")
                for t in range(0, 6)),
            "memFreeStreamSpec: transported spec reads the converted inData at a")

    # --- sabotage sensitivity: a cross-check that cannot fail is decoration ---
    c.check(mem_uninit_run(write_then_read, 1, variant="write_keeps_flag")[0][1]
            is not False,
            "sabotage: write-keeps-uninit-flag variant is detected "
            "(target underRst not cleared)")
    c.equal(mem_uninit_run(write_then_read, 1, variant="write_keeps_flag")[0],
            ("one", True, False),
            "sabotage: write-keeps-flag stores din but keeps old underRst true")
    c.check(mem_uninit_run(write_then_read, 1, variant="whole_array")[1]
            != UNINIT_STATE,
            "sabotage: whole-array-init variant is detected (neighbour overwritten)")
    c.equal(mem_uninit_run(write_then_read, 1, variant="whole_array")[1],
            TARGET_STATE,
            "sabotage: whole-array-init sets clean neighbour cell 1 to target state")
    c.check(mem_uninit_run(stream0, 1, variant="read_clears_flag")[0][1]
            is not True,
            "sabotage: read-clears-flag variant is detected "
            "(unwritten cell falsely marked initialized)")
    c.equal(mem_uninit_run(stream0, 1, variant="read_clears_flag")[0],
            ("x", False, False),
            "sabotage: no-write clears underRst while leaving reg x")
    c.equal(mem_uninit_run(stream0, 1)[0], UNINIT_STATE,
            "correct model: no-write witness stream keeps cell 0 uninitialized")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Independent Verifier cross-check for `x-sram-collision` (issue #87).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  The model is finite and
exact:

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    array     = tuple of D XStates (D = 2 below)
    obs       = 0 / 1  (compared with exact Fractions)

We re-implement: the absorbing `xStep`, the sparse `Function.update`
`memStep` (a same-address asserted read+write collision forces the target
cell to .x regardless of din; a non-collision asserted write applies
`xStep` at the target only; no asserted write is the identity), the
known-zero initialised `memCircuit` trajectory, `xTopObs`, and the frozen
X-free ideal `xFreeStreamSpec` transported along `sramToSkidInput`.  We
verify at D = 2 that a cycle-0 collision with known din taints only cell 0
(cell 1 stays the known-zero init cell), that the tainted cell persists to
cycle 1 + l under arbitrary later accesses (other-address writes, reads,
no-writes, writes to itself), that the transported ideal observes 0 at
cycle 1 so the gap is exactly 1 (exceeding eps = 1/2 and 9/10), and that
deliberately wrong sabotage variants (no-taint collision, whole-array
taint, clear-on-next-access) are detected.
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
X_STATE = ("x", False, False)
ONE_STATE = ("one", False, False)
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
D = 2


# ---- frozen one-bit tables, independently transcribed ----

def xstep(s, in_data):
    """Frozen absorbing step: .x is absorbing; both flags deasserted."""
    reg = "x" if s[0] == "x" else in_data
    return (reg, False, False)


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


# ---- sparse SRAM step, transcribed from the contract (not the proof) ----

def mem_step(state, inp, *, variant="correct"):
    """inp = (waddr, raddr, we, re, din); state is a tuple of XStates.

    `variant` selects a deliberately wrong sabotage model:
    no_taint (collision writes din through xStep), whole_array (collision
    taints every cell), clears (a repeated collision on an .x target
    overwrites it with din).
    """
    waddr, raddr, we, re, din = inp
    if we != "one":
        return state
    target = waddr
    if re == "one" and raddr == waddr:
        if variant == "no_taint":
            new = xstep(state[target], din)
        elif variant == "whole_array":
            return tuple(X_STATE for _ in state)
        elif variant == "clears" and state[target][0] == "x":
            new = (din, False, False)
        else:
            new = X_STATE
    else:
        new = xstep(state[target], din)
    out = list(state)
    out[target] = new
    return tuple(out)


def mem_run(inp, t: int, *, variant="correct"):
    """Known-zero init; cycle t+1 steps mem_step with the input at cycle t."""
    s = tuple(ZERO_STATE for _ in range(D))
    for n in range(t):
        s = mem_step(s, inp(n), variant=variant)
    return s


def mem_collision_stream(a: int):
    """Cycle 0: collision write to a with known din; later: reads only."""
    def inp(n: int):
        if n == 0:
            return (a, a, "one", "one", "one")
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
        (reg, False, False) if k == a else ZERO_STATE for k in range(D)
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


# Later accesses applied after the cycle-0 collision: other-address
# collision, other-address writes of every din, self writes (collision and
# non-collision), reads and no-writes.
LATER_ACCESSES = [
    (1, 1, "one", "one", "one"),   # collision at the other address
    (1, 0, "one", "zero", "zero"),  # other-address non-collision write
    (1, 0, "one", "one", "x"),      # other-address write, x din
    (0, 1, "one", "zero", "one"),   # write to the tainted cell, known din
    (0, 0, "one", "one", "one"),    # repeated collision on the tainted cell
    (0, 0, "one", "one", "zero"),   # repeated collision, zero din
    (0, 0, "zero", "one", "one"),   # read only (no write)
    (1, 1, "zero", "one", "one"),   # read only at the other address
    (0, 1, "zero", "zero", "z"),    # no asserted write/read
]


def main() -> int:
    c = Checker("x-sram-collision")
    stream0 = mem_collision_stream(0)

    # --- frozen xStep tables ---
    c.check(all(xstep(s, data)[0] == "x" for s in all_states() if s[0] == "x"
                for data in FOUR),
            "xStep: .x is absorbing for all 16 states x 4 data values")
    c.check(all(xstep(s, data)[0] == data for s in all_states() if s[0] != "x"
                for data in FOUR),
            "xStep: a non-x register takes the sampled din")

    # --- exhaustive sparse-step properties at D = 2 (all arrays x inputs) ---
    def collision_ok(s, i):
        if not (i[2] == "one" and i[3] == "one" and i[1] == i[0]):
            return True
        nxt = mem_step(s, i)
        other = 1 - i[0]
        return nxt[i[0]][0] == "x" and nxt[other] == s[other]

    def neighbour_ok(s, i):
        if i[2] != "one":
            return mem_step(s, i) == s
        nxt = mem_step(s, i)
        return nxt[1 - i[0]] == s[1 - i[0]]

    def preserves_ok(s, i, a):
        if s[a][0] != "x":
            return True
        return mem_step(s, i)[a][0] == "x"

    c.check(all(collision_ok(s, i) for s in all_arrays() for i in all_inputs()),
            "memStep: collision taints only the target, neighbour preserved "
            "(exhaustive over all 256 arrays x 256 inputs)")
    c.check(all(neighbour_ok(s, i) for s in all_arrays() for i in all_inputs()),
            "memStep: only the target cell changes on a write; no-write is identity")
    c.check(all(preserves_ok(s, i, a) for s in all_arrays() for i in all_inputs()
                for a in range(D)),
            "memStep_preserves_x: an .x cell stays .x under every access, "
            "both cells (exhaustive)")

    # --- cycle-0 collision on the witness stream: target-only taint ---
    at1 = mem_run(stream0, 1)
    c.equal(at1[0][0], "x", "collision at a=0 (known din): cell 0 reg = x at cycle 1")
    c.equal(at1[1], ZERO_STATE, "clean neighbour b=1 preserved as known-zero init cell")

    # --- persistence to 1 + l, and under arbitrary later accesses ---
    for l in (0, 1, 2, 3, 7, 11, 49):
        c.equal(mem_run(stream0, 1 + l)[0][0], "x",
                f"witness stream: cell 0 reg = x at cycle 1 + {l}")
        c.equal(mem_run(stream0, 1 + l)[1], ZERO_STATE,
                f"witness stream: cell 1 still known-zero at cycle 1 + {l}")

    s = at1
    for idx, acc in enumerate(LATER_ACCESSES):
        s = mem_step(s, acc)
        c.equal(s[0][0], "x",
                f"persistence: cell 0 still x after later access {idx} {acc}")

    # --- observation gap exactly 1 against the transported ideal ---
    for l in (0, 1, 2, 3, 7, 11, 49):
        circuit = x_top_obs_at(mem_run(stream0, 1 + l), 0)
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
    c.check(mem_run(stream0, 1, variant="no_taint")[0][0] != "x",
            "sabotage: no-taint collision variant is detected (target never taints)")
    c.equal(mem_run(stream0, 1, variant="no_taint")[0][0], "one",
            "sabotage: no-taint collision writes the known din at cycle 1")
    c.check(mem_run(stream0, 1, variant="whole_array")[1] != ZERO_STATE,
            "sabotage: whole-array variant is detected (neighbour tainted)")
    c.equal(mem_run(stream0, 1, variant="whole_array")[1], X_STATE,
            "sabotage: whole-array collision sets the neighbour cell to x")

    def repeat_collision(n: int):
        return (0, 0, "one", "one", "one")

    c.check(mem_run(repeat_collision, 2, variant="clears")[0][0] != "x",
            "sabotage: clear-on-next-access variant is detected (x cleared)")
    c.equal(mem_run(repeat_collision, 2, variant="clears")[0][0], "one",
            "sabotage: repeated collision overwrites x with din at cycle 2")
    c.equal(mem_run(repeat_collision, 2)[0][0], "x",
            "correct model: repeated collision keeps x at cycle 2")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

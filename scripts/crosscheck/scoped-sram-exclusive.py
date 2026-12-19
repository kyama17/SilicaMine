#!/usr/bin/env python3
"""Independent Verifier cross-check for `scoped-sram-exclusive` (issue #113).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  Standard library only, no
Lean import.  The model is finite and exact (all observations and budgets are
`fractions.Fraction`):

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    array     = tuple of D XStates (D in {2, 3})
    memStep   = sparse Function.update SRAM step of frozen #87
    memCircuit= known-zero init, memStep transition, identity output
    xTopObs   = 1 iff xDet (state[a]) = top, else 0
    ideal     = frozen xFreeStreamSpec transported along sramToSkidInput

We re-implement the protocol predicates and witness streams, verify P
membership/negation, the multi-cycle all-known/flags invariant under
SramExclusiveKnownProtocol, collision/unknown-din taint plus persistence, both
clause-omission counterexamples, clause isolation and stream sharpness,
interface conservativity/error monotonicity, correct contravariant protocol
monotonicity, the reversed-orientation refutation at eps = 0 < 1, sharpness
consistency across P subset Q, the concrete observer value mismatch, and the
#89 uninitialized-circuit separation at eps = 0.  Sabotage variants (ignore
exclusivity, ignore known din, ignore re=.one or the same-address condition in
the collision test, collision taints to known, reversed protocol monotonicity
direction, substitute a known-data-value observer) must fail the claimed
property and be detected.

Final line: Checker.finish() -> {"task_id": "scoped-sram-exclusive",
"checks": ..., "failures": [], "pass": true}.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

FOUR = ("zero", "one", "x", "z")
KNOWN = ("zero", "one")
BOOLS = (False, True)
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
HALF = Fraction(1, 2)
NINE_TENTHS = Fraction(9, 10)
ZERO_CELL = ("zero", False, False)
ONE_CELL = ("one", False, False)
X_CELL = ("x", False, False)
UNINIT_CELL = ("x", True, False)


# ---------------------------------------------------------------------------
# Frozen one-bit four-state layer, independently transcribed
# ---------------------------------------------------------------------------

def xstep(cell, in_data):
    """Frozen absorbing xStep: .x is absorbing; both flags deasserted."""
    reg = "x" if cell[0] == "x" else in_data
    return (reg, False, False)


def xdet(cell):
    """Frozen xDet: any uncertainty flag or x/z register maps to top."""
    reg, under_rst, mux_x = cell
    if under_rst or mux_x:
        return "top"
    if reg == "zero":
        return ("cst", False)
    if reg == "one":
        return ("cst", True)
    return "top"


def x_top_obs(state, j):
    return ONE if xdet(state[j]) == "top" else ZERO


def x_value_obs(state, j):
    """Sabotage-only data-value observer: known bits map to 0/1, unknown to 0."""
    d = xdet(state[j])
    if isinstance(d, tuple) and d[0] == "cst":
        return ONE if d[1] else ZERO
    return ZERO


def obs_value(kind, state, j):
    return x_top_obs(state, j) if kind == "top" else x_value_obs(state, j)


# ---------------------------------------------------------------------------
# Sparse SRAM step / circuit / transported ideal, from the contract
# ---------------------------------------------------------------------------

def mem_step(state, inp, *, variant="correct"):
    """inp = (waddr, raddr, we, re, din); state is a tuple of XStates.

    `variant` selects deliberately wrong sabotage models:
      ignore_re            collision test drops `re = .one`
      ignore_addr          collision test drops `raddr = waddr`
      collision_to_known   collision branch stores known din instead of .x
    """
    waddr, raddr, we, re, din = inp
    if we != "one":
        return state
    collision = (re == "one" and raddr == waddr)
    if variant == "ignore_re":
        collision = (raddr == waddr)
    elif variant == "ignore_addr":
        collision = (re == "one")
    if collision:
        if variant == "collision_to_known":
            new = (din, False, False)
        else:
            new = X_CELL
    else:
        new = xstep(state[waddr], din)
    out = list(state)
    out[waddr] = new
    return tuple(out)


def mem_run(inp_stream, t, D, *, variant="correct"):
    """Known-zero init; cycle k+1 steps memStep with the input at cycle k."""
    state = tuple(ZERO_CELL for _ in range(D))
    for n in range(t):
        state = mem_step(state, inp_stream(n), variant=variant)
    return state


def uninit_step(state, inp):
    waddr, _raddr, we, _re, din = inp
    if we != "one":
        return state
    out = list(state)
    out[waddr] = (din, False, False)
    return tuple(out)


def uninit_run(inp_stream, t, D):
    """Frozen #89 memUninitCircuit: all cells uninitialized, sparse init writes."""
    state = tuple(UNINIT_CELL for _ in range(D))
    for n in range(t):
        state = uninit_step(state, inp_stream(n))
    return state


def sram_to_skid(inp, D):
    """Component k carries din at waddr and known .one elsewhere."""
    waddr, _raddr, _we, _re, din = inp
    return tuple(
        ("one", din if k == waddr else "one", "one") for k in range(D)
    )


def mem_free_spec_state(inp_stream, t, a, d, D):
    """Frozen xFreeStreamSpec on the converted stream, at cycle t."""
    converted = sram_to_skid(inp_stream(t), D)
    data = converted[a][1]
    b = True if data == "one" else False if data == "zero" else d
    cell = ("one" if b else "zero", False, False)
    return tuple(cell if k == a else ZERO_CELL for k in range(D))


def spec_obs(inp_stream, t, a, D, *, d=False, kind="top"):
    return obs_value(kind, mem_free_spec_state(inp_stream, t, a, d, D), a)


# ---------------------------------------------------------------------------
# Concrete streams and protocol predicates
# ---------------------------------------------------------------------------

def mem_exclusive_known_stream(a):
    return lambda n: (a, a, "one", "zero", "one")


def mem_collision_stream(a):
    def stream(n):
        if n == 0:
            return (a, a, "one", "one", "one")
        return (a, a, "zero", "one", "one")
    return stream


def mem_unknown_din_stream(a):
    def stream(n):
        if n == 0:
            return (a, a, "one", "zero", "x")
        return (a, a, "zero", "one", "one")
    return stream


def mem_read_only_known_stream(a):
    return lambda n: (a, a, "zero", "one", "one")


def mem_uninit_stream(a):
    return lambda n: (a, a, "zero", "one", "one")


def clean_mixed_stream(D):
    """Deterministic protocol-satisfying mixed stream over D cells."""
    last = D - 1
    other = 1 if D > 1 else 0

    def stream(n):
        r = n % 5
        if r == 0:
            return (0, other, "one", "one", "one" if (n // 5) % 2 == 0 else "zero")
        if r == 1:
            return (0, other, "zero", "one", "one")
        if r == 2:
            return (last, 0, "one", "zero", "zero")
        if r == 3:
            return (last, last, "zero", "zero", "one")
        return (0, other, "one", "one", "one")

    return stream


def sram_exclusive(stream, K=12):
    return all(
        not ((inp[2] == "one") and (inp[3] == "one") and (inp[1] == inp[0]))
        for inp in (stream(t) for t in range(K))
    )


def sram_din_known(stream, K=12):
    return all(inp[4] in KNOWN for inp in (stream(t) for t in range(K)))


def P_unrestricted(_stream):
    return True


def P_exclusive(stream):
    return sram_exclusive(stream)


def P_din_known(stream):
    return sram_din_known(stream)


def P_exclusive_known(stream):
    return sram_exclusive(stream) and sram_din_known(stream)


def P_without_exclusivity(stream):
    return sram_din_known(stream)


def P_without_known_din(stream):
    return sram_exclusive(stream)


# ---------------------------------------------------------------------------
# Finite scoped-refinement semantics for interface-law checks
# ---------------------------------------------------------------------------

def stream_good(stream, a, D, *, eps, l, cycles, kind="top", variant="correct"):
    for t in cycles:
        circ = obs_value(kind, mem_run(stream, t + l, D, variant=variant), a)
        ideal = spec_obs(stream, t, a, D, kind=kind)
        if abs(circ - ideal) > eps:
            return False
    return True


def scoped_holds(P, streams, a, D, *, eps, l, cycles, kind="top",
                 variant="correct"):
    return all(
        stream_good(s, a, D, eps=eps, l=l, cycles=cycles, kind=kind,
                    variant=variant)
        for s in streams if P(s)
    )


def latency_refines_holds(streams, a, D, *, eps, l, cycles, kind="top",
                          variant="correct"):
    return scoped_holds(P_unrestricted, streams, a, D, eps=eps, l=l,
                        cycles=cycles, kind=kind, variant=variant)


def all_arrays(D):
    cells = list(product(FOUR, BOOLS, BOOLS))
    for arr in product(cells, repeat=D):
        yield arr


def all_inputs(D):
    for waddr, raddr, we, re, din in product(
            range(D), range(D), FOUR, FOUR, FOUR):
        yield (waddr, raddr, we, re, din)


def protocol_input_ok(inp):
    waddr, raddr, we, re, din = inp
    return din in KNOWN and not (
        we == "one" and re == "one" and raddr == waddr
    )


def all_protocol_inputs(D):
    for inp in all_inputs(D):
        if protocol_input_ok(inp):
            yield inp


def all_known_arrays(D):
    for regs in product(KNOWN, repeat=D):
        yield tuple((r, False, False) for r in regs)


def invariant_state(state):
    return all(
        cell[0] in KNOWN and cell[1] is False and cell[2] is False
        for cell in state
    )


def main() -> int:
    c = Checker("scoped-sram-exclusive")

    # ------------------------------------------------------------------
    # 1. Frozen one-bit four-state tables
    # ------------------------------------------------------------------
    all_cells = list(product(FOUR, BOOLS, BOOLS))
    c.check(all(xstep(s, d)[0] == ("x" if s[0] == "x" else d)
                for s in all_cells for d in FOUR),
            "xStep: .x absorbing; non-x takes sampled din (16 cells x 4 data)")
    c.check(all(xstep(s, d)[1:] == (False, False)
                for s in all_cells for d in FOUR),
            "xStep: both flags deasserted on every step")
    c.check(all((xdet(s) == "top") == (s[1] or s[2] or s[0] in ("x", "z"))
                for s in all_cells),
            "xDet: top iff flag set or x/z register (16 states)")
    c.check(all(xdet(s) == ("cst", False) for s in all_cells
                if s == ZERO_CELL),
            "xDet: known zero is .cst false")
    c.check(all(xdet(s) == ("cst", True) for s in all_cells
                if s == ONE_CELL),
            "xDet: known one is .cst true")

    # ------------------------------------------------------------------
    # 2. Exhaustive D = 2 memStep table checks, plus D = 2/3 invariant step
    # ------------------------------------------------------------------
    D = 2
    exhaustive_ok = True
    for st in all_arrays(D):
        for inp in all_inputs(D):
            nxt = mem_step(st, inp)
            waddr, raddr, we, re, din = inp
            if we != "one":
                if nxt != st:
                    exhaustive_ok = False
                continue
            for k in range(D):
                if k != waddr and nxt[k] != st[k]:
                    exhaustive_ok = False
            if re == "one" and raddr == waddr:
                if nxt[waddr] != X_CELL:
                    exhaustive_ok = False
            else:
                if nxt[waddr] != xstep(st[waddr], din):
                    exhaustive_ok = False
    c.check(exhaustive_ok,
            "memStep D=2 exhaustive (256 arrays x 256 inputs): sparse update, "
            "collision -> .x, non-collision write -> xStep, no-write identity")

    for D2 in (2, 3):
        step_ok = True
        for st in all_known_arrays(D2):
            for inp in all_protocol_inputs(D2):
                if not invariant_state(mem_step(st, inp)):
                    step_ok = False
        c.check(step_ok,
                f"one-step all-known/flags invariant D={D2} preserved for all "
                "known arrays and all protocol-satisfying inputs")

    # Persistence of .x under arbitrary accesses (D=2 exhaustive, D=3 sample)
    pers_ok = True
    for a_idx in (0, 1):
        for st in all_arrays(2):
            if st[a_idx][0] != "x":
                continue
            for inp in all_inputs(2):
                if mem_step(st, inp)[a_idx][0] != "x":
                    pers_ok = False
    c.check(pers_ok, "memStep_preserves_x D=2 exhaustive for both cells")
    pers3_ok = True
    others = list(product(("zero", "one", "x"), repeat=2))
    for pair in others:
        for under in BOOLS:
            for mux in BOOLS:
                st = (("x", under, mux), (pair[0], False, False),
                      (pair[1], False, False))
                for inp in all_inputs(3):
                    if mem_step(st, inp)[0][0] != "x":
                        pers3_ok = False
    c.check(pers3_ok,
            "memStep_preserves_x D=3 sampled arrays x all 576 inputs")

    # ------------------------------------------------------------------
    # 3. P membership / negation witnesses and clause isolation
    # ------------------------------------------------------------------
    for D in (2, 3):
        for a in range(D):
            ex = mem_exclusive_known_stream(a)
            col = mem_collision_stream(a)
            unk = mem_unknown_din_stream(a)
            ro = mem_read_only_known_stream(a)
            un = mem_uninit_stream(a)
            c.check(P_exclusive_known(ex) and P_exclusive(ex) and P_din_known(ex),
                    f"P witness: memExclusiveKnownStream a={a}, D={D} in P")
            c.check(P_din_known(col) and not P_exclusive(col)
                    and not P_exclusive_known(col),
                    f"isolation: memCollisionStream a={a}, D={D} satisfies "
                    "known-din, violates exclusivity")
            i0 = col(0)
            c.equal((i0[2], i0[3], i0[1] == i0[0]),
                    ("one", "one", True),
                    f"collision cycle 0 fields (we,re,raddr=waddr) a={a}, D={D}")
            c.check(P_exclusive(unk) and not P_din_known(unk)
                    and not P_exclusive_known(unk),
                    f"isolation: memUnknownDinStream a={a}, D={D} satisfies "
                    "exclusivity, violates known-din")
            u0 = unk(0)
            c.check(u0[2] == "one" and u0[3] == "zero"
                    and u0[1] == u0[0] and u0[4] == "x",
                    f"unknown-din cycle 0 non-collision write we=.one, "
                    f"re=.zero, raddr=waddr, din=.x a={a}, D={D}")
            c.check(all(unk(n)[2] == "zero" and unk(n)[3] == "one"
                        and unk(n)[4] == "one" for n in range(1, 12)),
                    f"unknown-din later cycles read-only known a={a}, D={D}")
            c.check(P_exclusive_known(ro), f"read-only known stream in P a={a}, D={D}")
            c.check(P_exclusive_known(un),
                    f"memUninitStream in P a={a}, D={D}")

    # ------------------------------------------------------------------
    # 4. Multi-cycle positive invariant and zero-error recovery
    # ------------------------------------------------------------------
    cycles = range(0, 7)
    for D in (2, 3):
        for a in range(D):
            clean_streams = [
                ("exclusive_known", mem_exclusive_known_stream(a)),
                ("read_only_known", mem_read_only_known_stream(a)),
                ("uninit_stream", mem_uninit_stream(a)),
                ("mixed", clean_mixed_stream(D)),
            ]
            for name, s in clean_streams:
                c.check(sram_exclusive(s) and sram_din_known(s),
                        f"clean stream {name} satisfies P a={a}, D={D}")
                inv_ok = all(invariant_state(mem_run(s, n, D))
                             for n in range(0, 10))
                c.check(inv_ok,
                        f"multi-cycle invariant {name} cycles 0..9 a={a}, D={D}")
                pos_ok = True
                for l in (0, 1, 2, 5):
                    for t in cycles:
                        circ = x_top_obs(mem_run(s, t + l, D), a)
                        ideal = spec_obs(s, t, a, D)
                        if circ != ZERO or ideal != ZERO:
                            pos_ok = False
                        if abs(circ - ideal) > ZERO:
                            pos_ok = False
                c.check(pos_ok,
                        f"positive zero-error scoped recovery {name} a={a}, D={D}")

    # ------------------------------------------------------------------
    # 5. Collision taint/persistence, sharpness and protocol counterexample
    # ------------------------------------------------------------------
    for D in (2, 3):
        for a in range(D):
            col = mem_collision_stream(a)
            at1 = mem_run(col, 1, D)
            c.equal(at1[a], X_CELL,
                    f"collision taints target .x at cycle 1 a={a}, D={D}")
            neighbors = [at1[k] for k in range(D) if k != a]
            c.check(all(cell == ZERO_CELL for cell in neighbors),
                    f"collision target-only taint; neighbors preserved a={a}, D={D}")
            for l in (0, 1, 2, 3, 7):
                c.equal(mem_run(col, 1 + l, D)[a][0], "x",
                        f"collision taint persists to 1+{l} a={a}, D={D}")
                circ = x_top_obs(mem_run(col, 1 + l, D), a)
                ideal = spec_obs(col, 1, a, D)
                c.equal(circ, ONE, f"collision circuit obs 1 at 1+{l} a={a}, D={D}")
                c.equal(ideal, ZERO, f"collision ideal obs 0 cycle 1 a={a}, D={D}")
                gap = abs(circ - ideal)
                c.equal(gap, ONE, f"collision gap exactly 1 at l={l} a={a}, D={D}")
                c.lt(HALF, gap, f"collision eps=1/2 < gap a={a}, D={D}")
                c.lt(NINE_TENTHS, gap,
                     f"collision eps=9/10 < gap a={a}, D={D}")
            c.check(P_without_exclusivity(col) and P_din_known(col),
                    f"exclusivity-omission protocol admits collision a={a}, D={D}")
            c.check(not P_exclusive(col),
                    f"exclusivity-omission witness still violates exclusivity a={a}, D={D}")

    # ------------------------------------------------------------------
    # 6. Unknown-din taint/persistence, sharpness and protocol counterexample
    # ------------------------------------------------------------------
    for D in (2, 3):
        for a in range(D):
            unk = mem_unknown_din_stream(a)
            at1 = mem_run(unk, 1, D)
            c.equal(at1[a][0], "x",
                    f"unknown-din taints target .x at cycle 1 a={a}, D={D}")
            neighbors = [at1[k] for k in range(D) if k != a]
            c.check(all(cell == ZERO_CELL for cell in neighbors),
                    f"unknown-din target-only taint; neighbors preserved a={a}, D={D}")
            for l in (0, 1, 2, 3, 7):
                c.equal(mem_run(unk, 1 + l, D)[a][0], "x",
                        f"unknown-din taint persists to 1+{l} a={a}, D={D}")
                circ = x_top_obs(mem_run(unk, 1 + l, D), a)
                ideal = spec_obs(unk, 1, a, D)
                c.equal(circ, ONE, f"unknown-din circuit obs 1 at 1+{l} a={a}, D={D}")
                c.equal(ideal, ZERO, f"unknown-din ideal obs 0 cycle 1 a={a}, D={D}")
                gap = abs(circ - ideal)
                c.equal(gap, ONE, f"unknown-din gap exactly 1 at l={l} a={a}, D={D}")
                c.lt(HALF, gap, f"unknown-din eps=1/2 < gap a={a}, D={D}")
            c.check(P_without_known_din(unk) and P_exclusive(unk),
                    f"known-din-omission protocol admits unknown-din a={a}, D={D}")
            c.check(not P_din_known(unk),
                    f"known-din-omission witness still violates known-din a={a}, D={D}")

    # ------------------------------------------------------------------
    # 7. Sharpness wrappers and inclusion consistency across P subset Q
    # ------------------------------------------------------------------
    witness_streams = [
        mem_exclusive_known_stream(0),
        mem_read_only_known_stream(0),
        mem_collision_stream(0),
        mem_unknown_din_stream(0),
        mem_uninit_stream(0),
        clean_mixed_stream(2),
    ]
    # Stream-level sharpness: any predicate admitting the bad witness fails at
    # eps = 1/2; generic P instances (P_without_exclusivity, P_unrestricted).
    sharp_ok = True
    for P in (P_without_exclusivity, P_unrestricted):
        if P(mem_collision_stream(0)) and scoped_holds(
                P, witness_streams, 0, 2, eps=HALF, l=0, cycles=cycles):
            sharp_ok = False
    for P in (P_without_known_din, P_unrestricted):
        if P(mem_unknown_din_stream(0)) and scoped_holds(
                P, witness_streams, 0, 2, eps=HALF, l=0, cycles=cycles):
            sharp_ok = False
    c.check(sharp_ok,
            "stream sharpness: predicates admitting collision or unknown-din "
            "fail scoped claim at eps=1/2 (checked over witness stream set)")

    # Inclusion consistency: P subset Q and P admits bad => Q refuses.
    incl_ok = True
    for P, Q, bad in (
        (P_without_exclusivity, P_unrestricted, mem_collision_stream(0)),
        (P_without_known_din, P_unrestricted, mem_unknown_din_stream(0)),
    ):
        subset = all((not P(s)) or Q(s) for s in witness_streams)
        if not (subset and P(bad) and Q(bad)):
            incl_ok = False
        if scoped_holds(Q, witness_streams, 0, 2, eps=HALF, l=0, cycles=cycles):
            incl_ok = False
    c.check(incl_ok,
            "sharpness inclusion consistency P subset Q: widened Q still "
            "refuses bad witnesses at eps=1/2")

    # ------------------------------------------------------------------
    # 8. Interface laws: conservativity, error monotonicity, contravariance
    # ------------------------------------------------------------------
    for D in (2, 3):
        for a in range(D):
            streams = list(witness_streams)
            for eps in (ZERO, HALF, Fraction(2, 1)):
                lhs = scoped_holds(P_unrestricted, streams, a, D,
                                   eps=eps, l=0, cycles=cycles)
                rhs = latency_refines_holds(streams, a, D,
                                            eps=eps, l=0, cycles=cycles)
                c.equal(lhs, rhs,
                        f"conservativity SramUnrestrictedProtocol iff "
                        f"LatencyRefines eps={eps} a={a}, D={D}")
            # Error monotonicity on the concrete positive theorem witness.
            clean = [mem_exclusive_known_stream(a), mem_read_only_known_stream(a),
                     clean_mixed_stream(D)]
            mono_ok = all(
                (not scoped_holds(P_exclusive_known, clean, a, D,
                                  eps=ZERO, l=0, cycles=cycles))
                or scoped_holds(P_exclusive_known, clean, a, D,
                                eps=eps2, l=0, cycles=cycles)
                for eps2 in (ZERO, HALF, ONE, Fraction(2, 1))
            )
            c.check(mono_ok,
                    f"error monotonicity: exact bound transports to larger eps "
                    f"a={a}, D={D}")

    # Contravariant protocol monotonicity on the finite stream semantics:
    # enumerate all admissible masks among 4 sampled streams and check
    # Q subset P => (Scoped P => Scoped Q).  Also confirm the reversed
    # implication fails for the concrete P=exclusive-known, Q=unrestricted pair.
    masks_streams = [
        mem_exclusive_known_stream(0),
        mem_read_only_known_stream(0),
        mem_collision_stream(0),
        mem_unknown_din_stream(0),
        clean_mixed_stream(2),
    ]
    good = [
        stream_good(s, 0, 2, eps=ZERO, l=0, cycles=cycles)
        for s in masks_streams
    ]
    n = len(masks_streams)
    contra_ok = True
    for pm in range(1 << n):
        scoped_p = all(good[i] for i in range(n) if (pm >> i) & 1)
        for qm in range(1 << n):
            if qm & ~pm:
                continue  # not Q subset P
            scoped_q = all(good[i] for i in range(n) if (qm >> i) & 1)
            if scoped_p and not scoped_q:
                contra_ok = False
    c.check(contra_ok,
            "contravariant monotonicity holds on all finite protocol masks "
            f"(2^{n} subsets, Q subset P => Scoped P -> Scoped Q)")

    # Reversed orientation (#112 erratum) refutation at eps = 0 < 1:
    # P = SramExclusiveKnownProtocol, Q = SramUnrestrictedProtocol.
    for D in (2, 3):
        for a in range(D):
            bad = mem_collision_stream(a)
            p_admits = P_exclusive_known(bad)
            q_admits = P_unrestricted(bad)
            p_pos = scoped_holds(P_exclusive_known, [bad], a, D,
                                 eps=ZERO, l=0, cycles=cycles)
            q_pos = scoped_holds(P_unrestricted, [bad], a, D,
                                 eps=ZERO, l=0, cycles=cycles)
            c.check((not p_admits) and q_admits and p_pos and (not q_pos),
                    f"reversed orientation refuted at eps=0<1 a={a}, D={D}: "
                    "P subset Q, P positive, Q negative")
            c.check(ZERO < ONE, f"0 < 1 witness a={a}, D={D}")

    # ------------------------------------------------------------------
    # 9. Concrete observer value mismatch and #89 separation
    # ------------------------------------------------------------------
    ro = mem_read_only_known_stream(0)
    circ1 = mem_run(ro, 1, 2)
    ideal1 = mem_free_spec_state(ro, 1, 0, False, 2)
    c.equal(xdet(circ1[0]), ("cst", False),
            "observer mismatch D=2 a=0: circuit xDet = .cst false at cycle 1")
    c.equal(xdet(ideal1[0]), ("cst", True),
            "observer mismatch D=2 a=0: ideal xDet = .cst true at cycle 1")
    c.equal(x_top_obs(circ1, 0), ZERO,
            "observer mismatch: circuit xTopObs = 0")
    c.equal(x_top_obs(ideal1, 0), ZERO,
            "observer mismatch: ideal xTopObs = 0")
    c.check(x_value_obs(circ1, 0) == ZERO and x_value_obs(ideal1, 0) == ONE,
            "observer mismatch: data values 0 vs 1 differ under the protocol")

    for D in (2, 3):
        for a in range(D):
            un = mem_uninit_stream(a)
            c.check(P_exclusive_known(un),
                    f"#89 separation: memUninitStream in P a={a}, D={D}")
            for l in (0, 1, 2, 3):
                ust = uninit_run(un, 1 + l, D)
                c.check(all(cell == UNINIT_CELL for cell in ust),
                        f"#89 separation: untouched cells stay uninitialized "
                        f"at 1+{l} a={a}, D={D}")
                circ = x_top_obs(ust, a)
                ideal = spec_obs(un, 1, a, D)
                c.equal(circ, ONE,
                        f"#89 separation: memUninitCircuit obs 1 at 1+{l} a={a}, D={D}")
                c.equal(ideal, ZERO,
                        f"#89 separation: ideal obs 0 at cycle 1 a={a}, D={D}")
                c.check(abs(circ - ideal) > ZERO,
                        f"#89 separation: eps=0 refused at 1+{l} a={a}, D={D}")
            # The initialized #87 memCircuit under the same stream is recovered.
            c.check(all(x_top_obs(mem_run(un, n, D), a) == ZERO
                        for n in range(0, 8)),
                    f"#89 separation: initialized memCircuit stays observed 0 "
                    f"under the same stream a={a}, D={D}")

    # ------------------------------------------------------------------
    # 10. Sabotage variants MUST fail the claimed property and be detected
    # ------------------------------------------------------------------
    # (a) ignore exclusivity (protocol drops SramExclusive)
    sab = mem_collision_stream(0)
    c.check(P_without_exclusivity(sab) and not P_exclusive_known(sab)
            and not scoped_holds(P_without_exclusivity, [sab], 0, 2,
                                 eps=ZERO, l=0, cycles=cycles),
            "sabotage ignore exclusivity: mutation admits collision and "
            "breaks positive recovery (detected)")

    # (b) ignore known din (protocol drops SramDinKnown)
    sab = mem_unknown_din_stream(0)
    c.check(P_without_known_din(sab) and not P_exclusive_known(sab)
            and not scoped_holds(P_without_known_din, [sab], 0, 2,
                                 eps=ZERO, l=0, cycles=cycles),
            "sabotage ignore known din: mutation admits unknown-din and "
            "breaks positive recovery (detected)")

    # (c1) memStep collision test ignores re=.one
    sab_stream = mem_exclusive_known_stream(0)
    sab_state = mem_run(sab_stream, 1, 2, variant="ignore_re")
    c.check(not invariant_state(sab_state) and sab_state[0][0] == "x"
            and not stream_good(sab_stream, 0, 2, eps=ZERO, l=0, cycles=cycles,
                                variant="ignore_re"),
            "sabotage memStep ignore re=.one: clean protocol stream gets "
            "tainted, breaking invariant/recovery (detected)")

    # (c2) memStep collision test ignores the same-address equality
    # Exclusive known input: we=.one, re=.one at DIFFERENT addresses.
    sab_stream2 = lambda n: (0, 1, "one", "one", "one")
    c.check(protocol_input_ok(sab_stream2(0))
            and mem_run(sab_stream2, 1, 2, variant="ignore_addr")[0][0] == "x"
            and mem_run(sab_stream2, 1, 2)[0][0] == "one"
            and not invariant_state(mem_run(sab_stream2, 1, 2,
                                            variant="ignore_addr")),
            "sabotage memStep ignore same-address condition: non-colliding "
            "asserted read/write at different addresses misclassified as "
            "collision (detected)")

    # (d) collision branch taints to known
    sab_state = mem_run(mem_collision_stream(0), 1, 2,
                        variant="collision_to_known")
    c.check(sab_state[0] == ("one", False, False)
            and x_top_obs(sab_state, 0) == ZERO
            and abs(x_top_obs(sab_state, 0)
                    - spec_obs(mem_collision_stream(0), 1, 0, 2)) != ONE,
            "sabotage collision taints to known: collision no longer observes "
            "1, sharpness and reversed-orientation witness break (detected)")

    # (e) reversed protocol monotonicity direction
    # Find P subset Q with Scoped P true and Scoped Q false.
    reversed_detected = False
    for pm in range(1 << n):
        scoped_p = all(good[i] for i in range(n) if (pm >> i) & 1)
        for qm in range(1 << n):
            if pm & ~qm:  # require P subset Q (reversed orientation premise)
                continue
            scoped_q = all(good[i] for i in range(n) if (qm >> i) & 1)
            if scoped_p and not scoped_q:
                reversed_detected = True
    c.check(reversed_detected,
            "sabotage reversed protocol monotonicity direction: P subset Q "
            "with Scoped P true and Scoped Q false exists (detected)")

    # (f) substitute known 0/1 data-value observer
    circ1 = mem_run(ro, 1, 2)
    ideal1 = mem_free_spec_state(ro, 1, 0, False, 2)
    c.check(abs(x_value_obs(circ1, 0) - x_value_obs(ideal1, 0)) == ONE
            and not stream_good(ro, 0, 2, eps=ZERO, l=0, cycles=cycles,
                                kind="value"),
            "sabotage known-data-value observer: read-only known stream has "
            "value gap 1 > 0, positive zero-error claim fails (detected)")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

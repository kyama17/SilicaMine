#!/usr/bin/env python3
"""Independent Verifier cross-check for `x-clock-gate` (issue #99).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  The finite model is exact:

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    ClockInput = (clk, en, glitch, din : W -> FourState)
    ClockState = (enQ, clkQ, data : W -> XState)

`and4`/`mux4`/`xStep`/`xDet` follow the frozen left-to-right four-state tables.
`clockLatchNext` is transparent-low, hold-high, merged-unknown; `clockGatedClk`
uses frozen `and4`; `clockEdgeKind` classifies glitch/known-low/rise/none/
unknown; `clockDataNext` holds on none, applies frozen `xStep` capture on
rise, and merges old/new with frozen `mux4 .x new old` on unknown/glitch
captures.  The ideal spec is the frozen `xFreeStreamSpec` transported along
`clockToSkidInput`.

Covers W = 2 and W = 3:

* witness stream `clockXStream j` trajectory at cycles 0, 1, 2 and target
  `.x` persistence at cycles 3..100 under all-known and adversarial tails
  (glitches, unknown clocks, enQ returning known);
* ICG leaves: low-phase unknown-enable taint, unknown-phase conflicting merge,
  high-phase hold, low-phase `and4` masking without over-taint, glitch taint,
  and differing-lane-only merge with clean-neighbour preservation;
* unbounded persistence checkpoints;
* observation gap exactly 1 against the frozen transported ideal for epsilon
  fractions 1/2 and 9/10;
* sabotage variants for all four mutant targets (enable no taint, unknown
  edge no merge, sticky clears, low-phase no mask), each of which must fail
  the contract property.

Standard library only, no Lean import, no shared code with the proof.

Final line: Checker.finish() -> {"task_id": "x-clock-gate", "checks": ...,
"failures": [], "pass": true}.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

FOUR = ("zero", "one", "x", "z")
KNOWN = ("zero", "one")
ZERO_STATE = ("zero", False, False)
ONE_STATE = ("one", False, False)
X_STATE = ("x", False, False)
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)


# ---- frozen one-bit tables, independently transcribed ----

def and4(a, b):
    if a == "zero" or b == "zero":
        return "zero"
    if a == "one":
        return b
    if b == "one":
        return a
    return "x"


def mux4(sel, t, f):
    if sel == "zero":
        return f
    if sel == "one":
        return t
    return t if t == f else "x"


def xstep(state, in_data):
    reg = "x" if state[0] == "x" else in_data
    return (reg, False, False)


def xdet(state):
    reg, under, mux = state
    if under or mux:
        return "top"
    if reg == "zero":
        return ("cst", False)
    if reg == "one":
        return ("cst", True)
    return "top"


def x_top_obs_at(data, j):
    return ONE if xdet(data[j]) == "top" else ZERO


# ---- ICG / gated-clock FSM, transcribed from the contract (not the proof) ----

def clock_latch_next(clk, en, enQ, *, variant="correct"):
    if clk == "zero":
        if variant == "enable_no_taint" and en == "x":
            return enQ
        return en
    if clk == "one":
        return enQ
    if en == enQ:
        return en
    return "x"


def clock_gated_clk(clk, enQ, *, variant="correct"):
    if variant == "low_phase_no_mask":
        return enQ
    return and4(clk, enQ)


def clock_edge_kind(old_gated, new_gated, glitch):
    if glitch:
        return "unknown"
    if new_gated == "zero":
        return "none"
    if new_gated == "one":
        if old_gated == "zero":
            return "rise"
        if old_gated == "one":
            return "none"
        return "unknown"
    return "unknown"


def clock_to_skid_input(inp, W):
    """Definitional transport: known valid/ready .one, data carries din."""
    _clk, _en, _glitch, din = inp
    return tuple(("one", din[k], "one") for k in range(W))


def clock_data_next(state, inp, W, kind, *, variant="correct"):
    _enQ, _clkQ, data = state
    _clk, _en, _glitch, din = inp

    def normal(k):
        if kind == "none":
            return data[k]
        if kind == "rise":
            return xstep(data[k], din[k])
        return (mux4("x", din[k], data[k][0]), False, False)

    out = []
    for k in range(W):
        if variant == "sticky_clears" and data[k][0] == "x":
            # Sabotage: drop .x preservation, overwrite the old .x lane by din.
            out.append((din[k], False, False))
        elif variant == "unknown_edge_no_merge" and kind == "unknown":
            # Sabotage: overwrite old with new din instead of mux4 merge.
            out.append((din[k], False, False))
        else:
            out.append(normal(k))
    return tuple(out)


def clock_step(state, inp, W, *, variant="correct"):
    clk, en, glitch, _din = inp
    enQ, clkQ, data = state
    gclk = clock_gated_clk(clk, enQ, variant=variant)
    new_enQ = clock_latch_next(clk, en, enQ, variant=variant)
    new_clkQ = gclk
    kind = clock_edge_kind(clkQ, gclk, glitch)
    new_data = clock_data_next(state, inp, W, kind, variant=variant)
    return (new_enQ, new_clkQ, new_data)


def clock_init(W):
    return ("zero", "zero", (ZERO_STATE,) * W)


def clock_run(inp, t, W, *, variant="correct"):
    s = clock_init(W)
    for n in range(t):
        s = clock_step(s, inp(n), W, variant=variant)
    return s


def clock_eval(inp, t, W, *, variant="correct"):
    return clock_run(inp, t, W, variant=variant)[2]


def clock_run_after_prefix(prefix_inp, tail_inp, t, W, *, variant="correct"):
    """Run witness prefix cycles 0..2, then arbitrary tail from cycle 3."""
    s = clock_init(W)
    for n in range(3):
        s = clock_step(s, prefix_inp(n), W, variant=variant)
    for n in range(3, t):
        s = clock_step(s, tail_inp(n), W, variant=variant)
    return s


def clock_x_stream(j, W):
    """Cycle 0 low-phase unknown enable; cycle 1 high phase with target din
    .one and others .zero; cycles >= 2 all-known low phase with en .zero."""
    def inp(n: int):
        if n == 0:
            return ("zero", "x", False, ("zero",) * W)
        if n == 1:
            return ("one", "zero", False,
                    tuple("one" if k == j else "zero" for k in range(W)))
        return ("zero", "zero", False, ("zero",) * W)
    return inp


# ---- transported frozen X-free ideal ----

def frozen_x_free_stream_state(converted, j, d, W):
    """Frozen xFreeStreamSpec j d inp t as an XStateW tuple."""
    b = {"one": True, "zero": False}.get(converted[j][1], d)
    reg = "one" if b else "zero"
    return tuple(
        (reg, False, False) if k == j else ZERO_STATE for k in range(W)
    )


def clock_free_spec_obs(inp, t, j, W, d=False):
    converted = clock_to_skid_input(inp(t), W)
    state = frozen_x_free_stream_state(converted, j, d, W)
    return x_top_obs_at(state, j)


def all_inputs(W):
    for clk, en, glitch, din in product(
            FOUR, FOUR, (False, True), product(FOUR, repeat=W)):
        yield (clk, en, glitch, din)


def known_inputs(W):
    for clk, en, glitch, din in product(
            KNOWN, KNOWN, (False, True), product(KNOWN, repeat=W)):
        yield (clk, en, glitch, din)


def main() -> int:
    c = Checker("x-clock-gate")

    # --- frozen one-bit tables ---
    for a, b in product(FOUR, repeat=2):
        # Frozen and4 table: 0 & * = 0; 1 & b = b; a & 1 = a; else .x.
        if a == "zero" or b == "zero":
            want = "zero"
        elif a == "one":
            want = b
        elif b == "one":
            want = a
        else:
            want = "x"
        c.equal(and4(a, b), want, f"and4({a}, {b}) transcribed")
    for sel, t, f in product(FOUR, repeat=3):
        want = f if sel == "zero" else t if sel == "one" else (t if t == f else "x")
        c.equal(mux4(sel, t, f), want, f"mux4({sel}, {t}, {f}) transcribed")
    for reg in FOUR:
        for under in (False, True):
            for mux in (False, True):
                st = (reg, under, mux)
                for data in FOUR:
                    want_reg = "x" if reg == "x" else data
                    c.equal(xstep(st, data), (want_reg, False, False),
                            f"xStep reg={reg} data={data} absorbing")
                if under or mux:
                    c.equal(xdet(st), "top", f"xDet flags -> top ({reg},{under},{mux})")
                elif reg == "zero":
                    c.equal(xdet(st), ("cst", False), "xDet zero -> cst false")
                elif reg == "one":
                    c.equal(xdet(st), ("cst", True), "xDet one -> cst true")
                else:
                    c.equal(xdet(st), "top", f"xDet {reg} -> top")

    # --- witness stream across W = 2 and W = 3, every target j ---
    for W in (2, 3):
        for j in range(W):
            stream = clock_x_stream(j, W)

            # All functional din values at every cycle are known.
            all_known = all(
                all(v in KNOWN for v in stream(n)[3]) for n in range(0, 12)
            )
            c.check(all_known, f"W={W} j={j}: witness din all known at cycles 0..11")
            c.equal(stream(0)[1], "x", f"W={W} j={j}: cycle-0 en is .x boundary sample")
            c.check(stream(0)[0] == "zero" and stream(0)[2] is False,
                    f"W={W} j={j}: cycle-0 known low clock, no glitch")
            c.check(stream(1)[0] == "one" and stream(1)[2] is False,
                    f"W={W} j={j}: cycle-1 known high clock, no glitch")
            c.check(all(stream(n)[0] == "zero" and stream(n)[1] == "zero"
                        and stream(n)[2] is False for n in range(2, 12)),
                    f"W={W} j={j}: cycles >= 2 known low, en .zero, no glitch")

            # run 1 (cycle 0): low-phase transparent latch takes unknown en;
            # gated clock stays known low; data stays known .zero.
            s1 = clock_run(stream, 1, W)
            c.equal(s1[0], "x",
                    f"W={W} j={j}: run 1 enQ latches cycle-0 unknown enable")
            c.equal(s1[1], "zero",
                    f"W={W} j={j}: run 1 clkQ stays known low (and4 mask)")
            c.equal(s1[2], (ZERO_STATE,) * W,
                    f"W={W} j={j}: run 1 data all known .zero")

            # run 2 (cycle 1): unknown gclk = and4 .one .x = .x, ambiguous merge
            # taints only target j; latch high-phase holds .x; clkQ records .x.
            s2 = clock_run(stream, 2, W)
            c.equal(s2[0], "x",
                    f"W={W} j={j}: run 2 enQ holds .x in high phase")
            c.equal(s2[1], "x",
                    f"W={W} j={j}: run 2 clkQ records unknown gated clock")
            c.equal(s2[2][j][0], "x",
                    f"W={W} j={j}: run 2 target lane tainted known -> .x")
            c.equal(s2[2][j], X_STATE,
                    f"W={W} j={j}: run 2 target full state is canonical .x")
            for k in range(W):
                if k != j:
                    c.equal(s2[2][k], ZERO_STATE,
                            f"W={W} j={j}: run 2 clean neighbour {k} stays known .zero")

            # run 3 (cycle 2): known low phase clears enQ to known .zero,
            # gated clock known low, no edge, target .x persists.
            s3 = clock_run(stream, 3, W)
            c.equal(s3[0], "zero",
                    f"W={W} j={j}: run 3 enQ clears to known .zero")
            c.equal(s3[1], "zero",
                    f"W={W} j={j}: run 3 clkQ known low")
            c.equal(s3[2][j][0], "x",
                    f"W={W} j={j}: run 3 target .x persists")
            for k in range(W):
                if k != j:
                    c.equal(s3[2][k], ZERO_STATE,
                            f"W={W} j={j}: run 3 clean lane {k} stays .zero")

            # target persists at every 3 + l; clean neighbours stay clean.
            for l in (0, 1, 2, 3, 7, 11, 49, 97):
                st = clock_run(stream, 3 + l, W)
                c.equal(st[2][j][0], "x",
                        f"W={W} j={j}: witness target .x at cycle 3+{l}")
                for k in range(W):
                    if k != j:
                        c.equal(st[2][k], ZERO_STATE,
                                f"W={W} j={j}: witness clean lane {k} .zero at 3+{l}")

            # --- persistence from tainted state under adversarial tails ---
            def adversarial_tails(W=W):
                # Known low clock with en/glitch variations and unknown clocks,
                # glitches, and enQ returning known before/after unknowns.
                yield lambda n: ("zero", "zero", False, ("zero",) * W)
                yield lambda n: ("one", "zero", False, ("one",) * W)
                yield lambda n: ("zero", "one", False, ("one",) * W)
                yield lambda n: ("x", "zero", False, ("zero",) * W)
                yield lambda n: ("z", "one", False, ("x",) * W)
                yield lambda n: ("zero", "x", True, ("zero",) * W)
                yield lambda n: ("one", "one", True, ("one",) * W)

                def pattern(n):
                    seq = [
                        ("zero", "zero", False, ("zero",) * W),
                        ("one", "zero", False, ("one",) * W),
                        ("x", "zero", True, ("one",) * W),
                        ("zero", "one", False, ("zero",) * W),
                        ("z", "one", True, ("x",) * W),
                        ("one", "zero", False, ("x",) * W),
                    ]
                    return seq[n % len(seq)]
                yield pattern
                rng = random.Random(990 + j)
                for _ in range(6):
                    table = [
                        (rng.choice(FOUR), rng.choice(FOUR), rng.choice((False, True)),
                         tuple(rng.choice(FOUR) for _ in range(W)))
                        for _ in range(103)
                    ]
                    yield lambda n, table=table: table[n]

            tails = list(adversarial_tails())
            c.check(len(tails) >= 12,
                    f"W={W} j={j}: adversarial tail battery has {len(tails)} streams")
            for sidx, tail in enumerate(tails):
                ok_x = True
                for t in range(3, 101):
                    ch = clock_run_after_prefix(stream, tail, t, W)[2]
                    if ch[j][0] != "x":
                        ok_x = False
                        break
                c.check(ok_x,
                        f"W={W} j={j}: target .x persists at cycles 3..100 under tail {sidx}")

            # --- observation gap exactly 1 against transported frozen ideal ---
            for l in (0, 1, 2, 3, 7, 11, 49, 97):
                circuit = x_top_obs_at(clock_eval(stream, 3 + l, W), j)
                ideal = clock_free_spec_obs(stream, 3, j, W, d=False)
                c.equal(circuit, ONE,
                        f"W={W} j={j}: circuit observation 1 at cycle 3+{l}")
                c.equal(ideal, ZERO,
                        f"W={W} j={j}: transported ideal observation 0 at cycle 3")
                gap = abs(circuit - ideal)
                c.equal(gap, ONE,
                        f"W={W} j={j}: observation gap exactly 1 at shift {l}")
                for eps in (Fraction(1, 2), Fraction(9, 10)):
                    c.lt(eps, gap,
                         f"W={W} j={j}: eps {eps} < gap 1 blocks LatencyRefines at shift {l}")
            c.lt(Fraction(99, 100), ONE, "99/100 < 1")
            c.le(ONE, ONE, "eps = 1 is not refuted by gap-1 witness")

            # --- unbounded persistence checkpoints ---
            for B in (0, 1, 5, 50, 200):
                k = B + 1
                c.check(B < k, f"W={W} j={j}: unbounded B={B} < k={k}")
                c.equal(clock_eval(stream, 3 + k, W)[j][0], "x",
                        f"W={W} j={j}: target .x at 3+{k} beyond bound {B}")

    # --- ICG latch leaves ---
    for clk in ("zero",):
        for en in FOUR:
            for enQ in FOUR:
                got = clock_latch_next(clk, en, enQ)
                c.equal(got, en, f"latch transparent low clk={clk} en={en} enQ={enQ}")
                if en == "x" and enQ in KNOWN:
                    c.equal(got, "x", f"latch low unknown enable taints enQ={enQ}")
    for clk in ("one",):
        for en in FOUR:
            for enQ in FOUR:
                got = clock_latch_next(clk, en, enQ)
                c.equal(got, enQ, f"latch hold high clk={clk} en={en} enQ={enQ}")
    for clk in ("x", "z"):
        for en in ("zero", "one"):
            for enQ in ("zero", "one"):
                got = clock_latch_next(clk, en, enQ)
                want = en if en == enQ else "x"
                c.equal(got, want, f"latch unknown-phase merge clk={clk} en={en} enQ={enQ}")
    for clk in ("x", "z"):
        got = clock_latch_next(clk, "zero", "one")
        c.equal(got, "x", f"latch unknown phase conflicting zero/one -> .x ({clk})")

    # --- low-phase and4 masking no over-taint (step level) ---
    for W in (2, 3):
        for j in range(W):
            for old_reg in ("zero", "one"):
                for din_lane in KNOWN:
                    for glitch in (False,):
                        state = ("x", "zero",
                                 tuple((old_reg if k == j else "zero", False, False)
                                       for k in range(W)))
                        inp = ("zero", "zero", glitch,
                               tuple((din_lane if k == j else "zero") for k in range(W)))
                        gclk = clock_gated_clk(inp[0], state[0])
                        kind = clock_edge_kind(state[1], gclk, inp[2])
                        c.equal(gclk, "zero",
                                f"W={W} j={j}: low clk masks unknown enQ to .zero gclk")
                        c.equal(kind, "none",
                                f"W={W} j={j}: low clk no glitch gives edge none")
                        nxt = clock_step(state, inp, W)
                        c.equal(nxt[2][j], state[2][j],
                                f"W={W} j={j}: low clk holds known lane {old_reg}")
                        c.check(nxt[2][j][0] != "x",
                                f"W={W} j={j}: low clk does not over-taint known lane")

    # --- glitch taint and merge differing-lane-only separation ---
    for W in (2, 3):
        for j in range(W):
            state = ("zero", "zero",
                     tuple((("one" if k == j else "zero"), False, False)
                           for k in range(W)))
            inp = ("zero", "zero", True,
                   tuple(("zero" if k == j else "zero") for k in range(W)))
            nxt = clock_step(state, inp, W)
            c.equal(nxt[2][j][0], "x",
                    f"W={W} j={j}: glitch taints old .one new .zero lane to .x")
            # Unknown gclk leaf: clk=.one, enQ=.x -> glitch-free unknown edge.
            state_ug = ("x", "zero",
                        tuple((("one" if k == j else "zero"), False, False)
                              for k in range(W)))
            inp_ug = ("one", "zero", False, ("zero",) * W)
            c.equal(clock_gated_clk(inp_ug[0], state_ug[0]), "x",
                    f"W={W} j={j}: and4 .one .x = .x")
            nxt_ug = clock_step(state_ug, inp_ug, W)
            c.equal(nxt_ug[2][j][0], "x",
                    f"W={W} j={j}: unknown gclk taints clean .one lane to .x")
        # Target/clean-neighbour merge separation on explicit unknown edge.
        for j in range(W):
            for k in range(W):
                if j == k:
                    continue
                state = ("zero", "zero",
                         tuple((("one" if c_idx in (j, k) else "zero"), False, False)
                               for c_idx in range(W)))
                inp = ("zero", "zero", True,
                       tuple(("zero" if c_idx == j else
                              ("one" if c_idx == k else "zero"))
                             for c_idx in range(W)))
                kind = clock_edge_kind(state[1], clock_gated_clk(inp[0], state[0]), inp[2])
                c.equal(kind, "unknown",
                        f"W={W} j={j} k={k}: glitch edge is unknown")
                nxt = clock_step(state, inp, W)
                c.equal(nxt[2][j][0], "x",
                        f"W={W} j={j} k={k}: differing lane j taints to .x")
                c.equal(nxt[2][k], ONE_STATE,
                        f"W={W} j={j} k={k}: equal neighbour k stays known .one")

    # --- mode/data separation and high-phase hold ---
    for W in (2, 3):
        for j in range(W):
            state = ("zero", "zero",
                     tuple((("x" if k == j else "zero"), False, False)
                           for k in range(W)))
            for en in KNOWN:
                inp = ("zero", en, False, ("zero",) * W)
                nxt = clock_step(state, inp, W)
                c.equal(nxt[0], en,
                        f"W={W} j={j}: known low-phase en={en} clears latch to known")
                c.check(nxt[0] in KNOWN,
                        f"W={W} j={j}: next latch known after low-phase clear")
                c.equal(nxt[2][j][0], "x",
                        f"W={W} j={j}: already-.x lane stays .x across clear")
        # High phase holds known enQ and edge is never unknown without glitch.
        for enQ in KNOWN:
            for clkQ in KNOWN:
                for en in FOUR:
                    state = (enQ, clkQ,
                             ((ZERO_STATE,) * W))
                    inp = ("one", en, False, ("zero",) * W)
                    nxt = clock_step(state, inp, W)
                    c.equal(nxt[0], enQ,
                            f"W={W} enQ={enQ}: high phase holds latch despite en={en}")
                    c.check(nxt[0] in KNOWN,
                            f"W={W} enQ={enQ}: held latch remains known")
                    kind = clock_edge_kind(state[1],
                                           clock_gated_clk(inp[0], state[0]), inp[2])
                    c.check(kind != "unknown",
                            f"W={W} enQ={enQ} clkQ={clkQ}: known high phase edge not unknown")

    # --- exhaustive W=2 reachability from tainted witness state ---
    W = 2
    j = 0
    stream = clock_x_stream(j, W)
    start = clock_run(stream, 3, W)  # cycle-2-clear state, target tainted
    seen = {start}
    stack = [start]
    alphabet = list(all_inputs(W))
    while stack:
        s = stack.pop()
        for inp in alphabet:
            nxt = clock_step(s, inp, W)
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    c.check(all(s[2][j][0] == "x" for s in seen),
            f"W=2: target 0 stays .x in every state reachable after cycle 2 "
            f"under all inputs ({len(seen)} states explored)")

    # --- transport adapter equals frozen xFreeStreamSpec pointwise ---
    for W in (2, 3):
        for j in range(W):
            stream = clock_x_stream(j, W)
            for t in range(0, 8):
                converted = clock_to_skid_input(stream(t), W)
                frozen = frozen_x_free_stream_state(converted, j, False, W)
                c.equal(x_top_obs_at(frozen, j), ZERO,
                        f"W={W} j={j}: transported ideal at cycle {t} observes 0")

    # --- sabotage sensitivity: a cross-check that cannot fail is decoration ---
    # 1. enable_no_taint: low phase suppresses unknown-enable taint.
    W = 2
    clean = ("zero", "zero", (ZERO_STATE,) * W)
    low_unknown_en = ("zero", "x", False, ("zero",) * W)
    correct = clock_step(clean, low_unknown_en, W)
    sab = clock_step(clean, low_unknown_en, W, variant="enable_no_taint")
    c.equal(correct[0], "x", "correct model: low unknown enable taints latch known -> .x")
    c.check(sab[0] != "x",
            "sabotage enable_no_taint: contract property fails (latch not tainted)")
    c.equal(sab[0], "zero",
            "sabotage enable_no_taint: mutant keeps old .zero latch")

    # 2. unknown_edge_no_merge: glitch overwrites old .one with new .zero.
    state_one = ("zero", "zero",
                 ((ONE_STATE, ZERO_STATE)))
    glitch_inp = ("zero", "zero", True, ("zero", "zero"))
    correct = clock_step(state_one, glitch_inp, W)
    sab = clock_step(state_one, glitch_inp, W, variant="unknown_edge_no_merge")
    c.equal(correct[2][0][0], "x", "correct model: glitch taints lane 0 to .x")
    c.check(sab[2][0][0] != "x",
            "sabotage unknown_edge_no_merge: contract property fails (lane not .x)")
    c.equal(sab[2][0][0], "zero",
            "sabotage unknown_edge_no_merge: mutant returns new din .zero")

    # 3. sticky_clears: witness target .x fails to persist past cycle 3.
    wit = clock_x_stream(0, W)
    correct_hist = [clock_run(wit, t, W)[2][0][0] for t in range(3, 8)]
    sab_hist = [clock_run(wit, t, W, variant="sticky_clears")[2][0][0]
                for t in range(3, 8)]
    c.check(all(v == "x" for v in correct_hist),
            "correct model: witness target .x persists cycles 3..7")
    c.check(any(v != "x" for v in sab_hist),
            "sabotage sticky_clears: contract persistence property fails")
    c.equal(sab_hist[0], "zero",
            "sabotage sticky_clears: mutant clears target .x on cycle-2 low phase")
    # Direct mode/data-separation leaf also fails under sabotage.
    sep_state = ("zero", "zero", (X_STATE, ZERO_STATE))
    clear_inp = ("zero", "zero", False, ("zero", "zero"))
    c.equal(clock_step(sep_state, clear_inp, W)[2][0][0], "x",
            "correct model: already-.x lane persists across known clear")
    c.check(clock_step(sep_state, clear_inp, W, variant="sticky_clears")[2][0][0] != "x",
            "sabotage sticky_clears: already-.x lane cleared by known din")

    # 4. low_phase_no_mask: clk=.zero no longer masks unknown enQ, over-taints.
    mask_state = ("x", "zero", (ONE_STATE, ZERO_STATE))
    mask_inp = ("zero", "zero", False, ("zero", "zero"))
    correct = clock_step(mask_state, mask_inp, W)
    sab = clock_step(mask_state, mask_inp, W, variant="low_phase_no_mask")
    c.equal(clock_edge_kind(mask_state[1],
                            clock_gated_clk(mask_inp[0], mask_state[0]), mask_inp[2]),
            "none", "correct model: low-phase masking yields no edge")
    c.equal(correct[2][0], ONE_STATE,
            "correct model: low-phase masking holds known lane 0 unchanged")
    c.equal(clock_gated_clk(mask_inp[0], mask_state[0], variant="low_phase_no_mask"), "x",
            "sabotage low_phase_no_mask: gated clock becomes unknown .x")
    c.check(sab[2][0][0] != correct[2][0][0],
            "sabotage low_phase_no_mask: contract masking property fails (over-taint)")
    c.equal(sab[2][0][0], "x",
            "sabotage low_phase_no_mask: mutant over-taints known lane to .x")

    # --- init baseline ---
    for W in (2, 3):
        c.equal(clock_init(W), ("zero", "zero", (ZERO_STATE,) * W),
                f"W={W}: clockInit enQ/clkQ .zero and all data lanes known .zero")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

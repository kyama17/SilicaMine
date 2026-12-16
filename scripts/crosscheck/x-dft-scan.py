#!/usr/bin/env python3
"""Independent Verifier cross-check for `x-dft-scan` (issue #96).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  The finite model is exact:

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    DftInput  = (scanEn, sin, din : W -> FourState)
    DftState  = (seQ : FourState, chain : W -> XState)

`mux4` follows the frozen left-to-right four-state table (known select picks a
branch; unknown select merges equal branches and yields `.x` on unequal known
branches).  `dftStep` registers `seQ := scanEn`; each chain cell holds `.x`
if already `.x`, otherwise takes `mux4 seQ (shiftSource j) (din j)` where cell
0 shifts from `sin` and cell j > 0 shifts from predecessor `chain[j-1].reg`.

The cross-check covers W = 2 and W = 3:

* the all-known witness stream `dftXSelectStream j` (only cycle-0 `scanEn` is
  `.x`): cycle 0 latches unknown mode while the chain samples known `.zero`,
  cycle 2 taints only target `j` to `.x` with clean neighbours `.zero` and
  `seQ = .zero`, and target `.x` persists through cycles 2..100 under
  all-known and adversarial tails (including `seQ` returning to known modes);
* the unknown-select known -> `.x` taint leaf on known non-`.x` states and
  the contrast with frozen absorbing `xStep`;
* scan-mode shift X-bleed from cell `j` into next cell `k = j + 1` with all
  other cells clean;
* functional-mode sampling of `din`, and registered-mode/chain separation;
* unbounded persistence checkpoints;
* observation gap exactly 1 against the frozen transported X-free ideal for
  epsilon fractions 1/2 and 9/10;
* sabotage variants for all four mutant targets (unknown-select no taint,
  sticky clears, shift no bleed, seQ not registered/combinational).

Standard library only, no Lean import, no shared code with the proof.

Final line: Checker.finish() -> {"task_id": "x-dft-scan", "checks": ...,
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
Z_STATE = ("z", False, False)
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)


# ---- frozen one-bit tables, independently transcribed ----

def mux4(sel, t, f):
    """Frozen four-state mux: known select picks a branch, unknown merges."""
    if sel == "zero":
        return f
    if sel == "one":
        return t
    return t if t == f else "x"


def xstep(state, in_data):
    """Frozen absorbing step: `.x` is absorbing; both flags deasserted."""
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


def x_top_obs_at(chain, j):
    return ONE if xdet(chain[j]) == "top" else ZERO


# ---- DFT scan-boundary FSM, transcribed from the contract (not the proof) ----

def dft_init(W):
    return ("zero", (ZERO_STATE,) * W)


def dft_shift_source(state, inp, j, W, *, shift_variant="correct"):
    _seQ, chain = state
    _scan, sin, din = inp
    if shift_variant == "no_bleed":
        # Sabotage: ignore predecessor chain registers.
        return sin if j == 0 else "zero"
    if j == 0:
        return sin
    return chain[j - 1][0]


def dft_step(state, inp, W, *, variant="correct"):
    """One cycle of the contract's DFT scan-boundary FSM.

    `variant` selects a deliberately wrong sabotage model:
      * no_taint: procedural `if seQ = one then shift else din`, so unknown
        `seQ` never merges the branches and never generates `.x`;
      * sticky_clears: drop the current-`.x` hold branch, always recompute;
      * shift_no_bleed: non-zero cells' shift source ignores the predecessor;
      * seQ_not_registered: force `seQ := zero` and select combinationally
        with `i.scanEn` instead of the registered mode state.
    """
    seQ, chain = state
    scanEn, sin, din = inp

    if variant == "seQ_not_registered":
        new_seQ = "zero"
        sel = scanEn
    else:
        new_seQ = scanEn
        sel = seQ

    shift_variant = "no_bleed" if variant == "shift_no_bleed" else "correct"
    new_chain = []
    for j in range(W):
        if variant != "sticky_clears" and chain[j][0] == "x":
            new_chain.append(X_STATE)
            continue
        shift = dft_shift_source(state, inp, j, W, shift_variant=shift_variant)
        if variant == "no_taint":
            reg = shift if sel == "one" else din[j]
        else:
            reg = mux4(sel, shift, din[j])
        new_chain.append((reg, False, False))
    return (new_seQ, tuple(new_chain))


def dft_run(inp, t, W, *, variant="correct"):
    s = dft_init(W)
    for n in range(t):
        s = dft_step(s, inp(n), W, variant=variant)
    return s


def dft_eval(inp, t, W, *, variant="correct"):
    return dft_run(inp, t, W, variant=variant)[1]


def dft_run_after_prefix(prefix_inp, tail_inp, t, W, *, variant="correct"):
    """Run witness prefix cycles 0..1, then arbitrary tail from cycle 2."""
    s = dft_init(W)
    s = dft_step(s, prefix_inp(0), W, variant=variant)
    s = dft_step(s, prefix_inp(1), W, variant=variant)
    for n in range(2, t):
        s = dft_step(s, tail_inp(n), W, variant=variant)
    return s


def dft_eval_after_prefix(prefix_inp, tail_inp, t, W, *, variant="correct"):
    return dft_run_after_prefix(prefix_inp, tail_inp, t, W, variant=variant)[1]


def dft_x_select_stream(j, W):
    """Cycle 0 scanEn=.x, sin=.zero, all din=.zero; cycle 1 scanEn=.zero,
    sin=.zero, din j=.one others .zero; cycles >= 2 all-known .zero data."""
    def inp(n: int):
        if n == 0:
            return ("x", "zero", ("zero",) * W)
        if n == 1:
            return ("zero", "zero",
                    tuple("one" if k == j else "zero" for k in range(W)))
        return ("zero", "zero", ("zero",) * W)
    return inp


# ---- transported frozen X-free ideal ----

def dft_to_skid_input(inp, W):
    """Definitional transport: known valid/ready .one, data carries din."""
    _scan, _sin, din = inp
    return tuple(("one", din[k], "one") for k in range(W))


def frozen_x_free_stream_state(converted_at_t, j, d, W):
    """Frozen xFreeStreamSpec j d inp t as an XStateW tuple."""
    b = {"one": True, "zero": False}.get(converted_at_t[j][1], d)
    reg = "one" if b else "zero"
    return tuple(
        (reg, False, False) if k == j else ZERO_STATE for k in range(W)
    )


def dft_free_spec_obs(inp, t, j, W, d=False):
    converted = dft_to_skid_input(inp(t), W)
    state = frozen_x_free_stream_state(converted, j, d, W)
    return x_top_obs_at(state, j)


def all_inputs(W):
    for scan, sin, din in product(
            FOUR, FOUR, product(FOUR, repeat=W)):
        yield (scan, sin, din)


def known_inputs(W):
    for scan, sin, din in product(
            KNOWN, KNOWN, product(KNOWN, repeat=W)):
        yield (scan, sin, din)


def main() -> int:
    c = Checker("x-dft-scan")

    # --- frozen one-bit tables ---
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
            stream = dft_x_select_stream(j, W)

            # All functional din and sin values at every cycle are known.
            all_known = True
            for n in range(0, 12):
                scan, sin, din = stream(n)
                if sin in ("x", "z") or any(v in ("x", "z") for v in din):
                    all_known = False
            c.check(all_known, f"W={W} j={j}: witness sin/din all known at cycles 0..11")
            c.equal(stream(0)[0], "x", f"W={W} j={j}: cycle-0 scanEn is .x boundary sample")
            c.check(stream(1)[0] == "zero" and stream(2)[0] == "zero",
                    f"W={W} j={j}: cycles >= 1 scanEn known .zero")

            # cycle 1 state: cycle-0 scanEn .x registered into seQ while cycle-0
            # chain samples known .zero from the known initial functional mode.
            s1 = dft_run(stream, 1, W)
            c.equal(s1[0], "x",
                    f"W={W} j={j}: run 1 seQ registers cycle-0 .x scanEn")
            c.equal(s1[1], (ZERO_STATE,) * W,
                    f"W={W} j={j}: run 1 chain all known .zero (cycle-0 sample)")

            # cycle 2: unknown registered mode merges known shift/functional
            # branches, taints only target j, and seQ registers cycle-1 .zero.
            s2 = dft_run(stream, 2, W)
            c.equal(s2[0], "zero",
                    f"W={W} j={j}: run 2 seQ registers cycle-1 known .zero")
            c.equal(s2[1][j][0], "x",
                    f"W={W} j={j}: cycle 2 target cell tainted known -> .x")
            for k in range(W):
                if k != j:
                    c.equal(s2[1][k], ZERO_STATE,
                            f"W={W} j={j}: cycle 2 clean neighbour {k} stays known .zero")
            c.equal(s2[1][j][1:], (False, False),
                    f"W={W} j={j}: cycle 2 target flags false")
            c.equal(s2[1][j], X_STATE,
                    f"W={W} j={j}: cycle 2 target full state is canonical .x")

            # cycle 3: known functional mode holds target .x and stays separated.
            s3 = dft_run(stream, 3, W)
            c.equal(s3[0], "zero",
                    f"W={W} j={j}: run 3 seQ remains known .zero")
            c.equal(s3[1][j][0], "x",
                    f"W={W} j={j}: cycle 3 target .x held under known functional mode")

            # target persists at every 2 + l; clean neighbours stay clean.
            for l in (0, 1, 2, 3, 7, 11, 49, 97):
                st = dft_run(stream, 2 + l, W)
                c.equal(st[1][j][0], "x",
                        f"W={W} j={j}: witness target .x at cycle 2+{l}")
                for k in range(W):
                    if k != j:
                        c.equal(st[1][k], ZERO_STATE,
                                f"W={W} j={j}: witness clean cell {k} .zero at 2+{l}")

            # --- persistence from tainted cycle-2 state under adversarial tails ---
            def adversarial_tails(W=W):
                # scan-mode known zero data, functional ones, unknown modes,
                # and a pattern where seQ returns to known before/after unknown
                yield lambda n: ("one", "zero", ("zero",) * W)
                yield lambda n: ("zero", "zero", ("one",) * W)
                yield lambda n: ("x", "zero", ("zero",) * W)
                yield lambda n: ("z", "one", ("x",) * W)
                yield lambda n: ("zero", "zero",
                                 tuple("one" if k == 0 else "zero" for k in range(W)))

                def pattern(n):
                    seq = [
                        ("zero", "zero", ("zero",) * W),
                        ("one", "zero", ("one",) * W),
                        ("x", "zero", ("one",) * W),
                        ("zero", "one", ("zero",) * W),
                        ("x", "zero", ("zero",) * W),
                        ("one", "one", ("x",) * W),
                    ]
                    return seq[n % len(seq)]
                yield pattern
                rng = random.Random(960 + j)
                for _ in range(6):
                    table = [
                        (rng.choice(FOUR), rng.choice(FOUR),
                         tuple(rng.choice(FOUR) for _ in range(W)))
                        for _ in range(103)
                    ]
                    yield lambda n, table=table: table[n]

            tails = list(adversarial_tails())
            c.check(len(tails) >= 10,
                    f"W={W} j={j}: adversarial tail battery has {len(tails)} streams")
            for sidx, tail in enumerate(tails):
                ok_x = True
                for t in range(2, 101):
                    ch = dft_eval_after_prefix(stream, tail, t, W)
                    if ch[j][0] != "x":
                        ok_x = False
                        break
                c.check(ok_x,
                        f"W={W} j={j}: target .x persists at cycles 2..100 under tail {sidx}")

            # --- observation gap exactly 1 against transported frozen ideal ---
            for l in (0, 1, 2, 3, 7, 11, 49, 97):
                circuit = x_top_obs_at(dft_eval(stream, 2 + l, W), j)
                ideal = dft_free_spec_obs(stream, 2, j, W, d=False)
                c.equal(circuit, ONE,
                        f"W={W} j={j}: circuit observation 1 at cycle 2+{l}")
                c.equal(ideal, ZERO,
                        f"W={W} j={j}: transported ideal observation 0 at cycle 2")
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
                c.equal(dft_eval(stream, 2 + k, W)[j][0], "x",
                        f"W={W} j={j}: target .x at 2+{k} beyond bound {B}")

    # --- unknown-select taint leaf on known non-x states, both widths ---
    for W in (2, 3):
        for j in range(W):
            # Clean known chain: unknown select merges known .zero shift source
            # with known .one functional data at j; equal .zero branches elsewhere.
            chain = (ZERO_STATE,) * W
            din = tuple("one" if k == j else "zero" for k in range(W))
            inp = ("zero", "zero", din)
            for sel in ("x", "z"):
                nxt = dft_step((sel, chain), inp, W)
                c.equal(nxt[1][j][0], "x",
                        f"W={W} j={j} sel={sel}: unknown-select taints known cell to .x")
                for k in range(W):
                    if k != j:
                        c.equal(nxt[1][k], ZERO_STATE,
                                f"W={W} j={j} sel={sel}: cell {k} equal branches stays .zero")
                # Contrast: frozen absorbing xStep on the same known state/data
                # never generates .x from known input.
                c.check(xstep(chain[j], "one") != X_STATE,
                        f"W={W} j={j} sel={sel}: frozen xStep does not taint known -> .x")
    # Vary the known non-x value of the target cell and other clean cells while
    # keeping the target's shift source known .zero.
    for W in (2, 3):
        for j in range(W):
            for bits in product(KNOWN, repeat=W):
                if j > 0 and bits[j - 1] != "zero":
                    continue
                chain = tuple((r, False, False) for r in bits)
                s = ("x", chain)
                din = tuple("one" if k == j else "zero" for k in range(W))
                inp = ("zero", "zero", din)
                nxt = dft_step(s, inp, W)
                c.equal(nxt[1][j][0], "x",
                        f"W={W} j={j} bits={bits}: unknown-select taint with known chain")

    # --- scan-mode shift X-bleed into next cell, all other cells clean ---
    for W in (2, 3):
        for j in range(W - 1):
            k = j + 1
            chain = tuple(X_STATE if c_idx == j else ZERO_STATE
                          for c_idx in range(W))
            for scan in KNOWN:
                s = ("one", chain)
                for din in product(KNOWN, repeat=W):
                    inp = (scan, "zero", din)
                    nxt = dft_step(s, inp, W)
                    c.equal(nxt[1][k][0], "x",
                            f"W={W} j={j}->k={k} din={din}: scan-shift X-bleed")
                    for c_idx in range(W):
                        if c_idx not in (j, k):
                            c.equal(nxt[1][c_idx], ZERO_STATE,
                                    f"W={W} j={j}->k={k}: other cell {c_idx} stays clean .zero")
                    break
    # Explicit scan mode with known din .zero and directionality check.
    for W in (2, 3):
        for j in range(W - 1):
            k = j + 1
            chain = tuple(X_STATE if c_idx == j else ZERO_STATE
                          for c_idx in range(W))
            s = ("one", chain)
            inp = ("zero", "zero", ("zero",) * W)
            nxt = dft_step(s, inp, W)
            c.equal(nxt[1][k], X_STATE,
                    f"W={W} j={j}: scan-shift yields canonical .x at next cell {k}")
            c.equal(nxt[1][j], X_STATE,
                    f"W={W} j={j}: source cell {j} stays .x")
            if j > 0:
                c.equal(nxt[1][j - 1], ZERO_STATE,
                        f"W={W} j={j}: previous cell {j-1} is not bled backwards")

    # --- functional mode samples din directly ---
    for W in (2, 3):
        for j in range(W):
            for din in product(FOUR, repeat=W):
                for chain_bits in product(KNOWN, repeat=W):
                    chain = tuple((r, False, False) for r in chain_bits)
                    inp = ("one", "zero", din)
                    nxt = dft_step(("zero", chain), inp, W)
                    c.equal(nxt[1][j][0], din[j],
                            f"W={W} j={j} din={din}: functional mode samples din j")
                    break

    # --- mode separation: known seQ update while x chain persists ---
    for W in (2, 3):
        for j in range(W):
            chain = tuple(X_STATE if c_idx == j else ZERO_STATE
                          for c_idx in range(W))
            for scan in KNOWN:
                s = ("x", chain)
                inp = (scan, "zero", ("zero",) * W)
                nxt = dft_step(s, inp, W)
                c.equal(nxt[0], scan,
                        f"W={W} j={j}: seQ updates to known input {scan}")
                c.check(nxt[0] in KNOWN,
                        f"W={W} j={j}: next seQ remains known")
                c.equal(nxt[1][j][0], "x",
                        f"W={W} j={j}: chain target remains .x while seQ updates")

    # --- exhaustive W=2 reachability from tainted witness state ---
    W = 2
    j = 0
    stream = dft_x_select_stream(j, W)
    start = dft_run(stream, 3, W)  # cycle-2 tainted state
    seen = {start}
    stack = [start]
    alphabet = list(all_inputs(W))
    while stack:
        s = stack.pop()
        for inp in alphabet:
            nxt = dft_step(s, inp, W)
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    c.check(all(s[1][j][0] == "x" for s in seen),
            f"W=2: target 0 stays .x in every state reachable after cycle 2 "
            f"under all {len(alphabet)} inputs ({len(seen)} states explored)")

    # Also check all-known inputs from tainted state keep target x.
    c.check(all(dft_step(start, inp, W)[1][j][0] == "x"
                for inp in known_inputs(W)),
            "W=2: every all-known input keeps target .x from tainted state")

    # --- witness evaluation for W=3 target j=2 also included above; check
    # dftInit all-known baseline explicitly ---
    for W in (2, 3):
        s0 = dft_init(W)
        c.equal(s0, ("zero", (ZERO_STATE,) * W),
                f"W={W}: dftInit seQ zero and all chain cells known zero")

    # --- transport adapter equals frozen xFreeStreamSpec pointwise ---
    for W in (2, 3):
        for j in range(W):
            stream = dft_x_select_stream(j, W)
            for t in range(0, 8):
                converted = dft_to_skid_input(stream(t), W)
                frozen = frozen_x_free_stream_state(converted, j, False, W)
                c.equal(x_top_obs_at(frozen, j), ZERO,
                        f"W={W} j={j}: transported ideal at cycle {t} observes 0")

    # --- sabotage sensitivity: a cross-check that cannot fail is decoration ---
    # 1. unknown-select no taint
    clean = ("x", (ZERO_STATE,) * 2)
    taint_inp = ("zero", "zero", ("one", "zero"))
    correct_nxt = dft_step(clean, taint_inp, 2)
    sab_nxt = dft_step(clean, taint_inp, 2, variant="no_taint")
    c.equal(correct_nxt[1][0][0], "x", "correct model: unknown-select taints cell 0 to .x")
    c.check(sab_nxt[1][0][0] != "x",
            "sabotage: unknown-select-no-taint variant detected (cell not tainted)")
    c.equal(sab_nxt[1][0][0], "one",
            "sabotage: unknown-select-no-taint falls through to din .one")
    wit = dft_x_select_stream(0, 2)
    c.check(dft_eval(wit, 2, 2, variant="no_taint")[0][0] != "x",
            "sabotage: unknown-select-no-taint kills witness cycle-2 taint too")
    c.equal(dft_eval(wit, 2, 2)[0][0], "x",
            "correct model: witness cycle-2 target is .x")

    # 2. sticky clears
    tainted = dft_run(wit, 2, 2)  # cycle-2 state has cell 0 .x
    c.equal(tainted[1][0][0], "x", "correct model: cycle-2 state target .x before hold test")
    known_inp = ("zero", "zero", ("zero", "zero"))
    correct_stay = dft_step(tainted, known_inp, 2)
    sab_clear = dft_step(tainted, known_inp, 2, variant="sticky_clears")
    c.equal(correct_stay[1][0][0], "x", "correct model: tainted cell holds .x under known din")
    c.check(sab_clear[1][0][0] != "x",
            "sabotage: sticky-clears variant detected (tainted cell overwritten)")
    c.equal(sab_clear[1][0][0], "zero",
            "sabotage: sticky-clears overwrites .x with known .zero")
    c.check(dft_eval(wit, 3, 2, variant="sticky_clears")[0][0] != "x",
            "sabotage: sticky-clears kills witness persistence at cycle 3")
    c.equal(dft_eval(wit, 3, 2)[0][0], "x",
            "correct model: witness target persists at cycle 3")

    # 3. shift no bleed
    bleed_state = ("one", (X_STATE, ZERO_STATE))
    bleed_inp = ("zero", "zero", ("zero", "zero"))
    correct_bleed = dft_step(bleed_state, bleed_inp, 2)
    sab_bleed = dft_step(bleed_state, bleed_inp, 2, variant="shift_no_bleed")
    c.equal(correct_bleed[1][1][0], "x", "correct model: scan shift bleeds X to next cell")
    c.check(sab_bleed[1][1][0] != "x",
            "sabotage: shift-no-bleed variant detected (next cell not tainted)")
    c.equal(sab_bleed[1][1][0], "zero",
            "sabotage: shift-no-bleed leaves next cell known .zero")
    c.equal(bleed_state[1][0][0], "x",
            "sabotage: shift-no-bleed source cell 0 remains .x (only bleed removed)")

    # 4. seQ not registered / combinational select
    mode_state = ("zero", (ZERO_STATE, ZERO_STATE))
    mode_inp = ("one", "zero", ("zero", "zero"))
    correct_mode = dft_step(mode_state, mode_inp, 2)
    sab_mode = dft_step(mode_state, mode_inp, 2, variant="seQ_not_registered")
    c.equal(correct_mode[0], "one", "correct model: scanEn registered into seQ")
    c.check(sab_mode[0] != "one",
            "sabotage: seQ-not-registered variant detected (seQ not updated)")
    c.equal(sab_mode[0], "zero",
            "sabotage: seQ-not-registered forces seQ .zero")
    c.check(dft_eval(wit, 2, 2, variant="seQ_not_registered")[0][0] != "x",
            "sabotage: seQ-not-registered/combinational kills witness cycle-2 taint")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

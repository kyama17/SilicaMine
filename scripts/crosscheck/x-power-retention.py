#!/usr/bin/env python3
"""Independent Verifier cross-check for `x-power-retention` (issue #90).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  The model is finite and
exact:

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    PowerMode = {active, save, off, restore}
    PowerCmd  = {run, save, off, restore}
    PowerState = (mode, shadowValid, retMask, live, shadow)

At W = 2 we re-implement the mode-gated save -> off -> restore power-domain
FSM: active+run applies frozen absorbing `xStep`, active+save snapshots live
registers into shadow and records the per-cell retention mask, save+off
taints non-retained cells from known data to `.x` while preserving retained
cells cell-for-cell, off+restore reloads only retained cells from shadow and
leaves lost cells `.x`, restore+run returns to active with `xStep`.

We verify on `powerLostStream 0` (all-known data, no input `.x`) that cycle 0
runs `.one`, cycle 1 saves, cycle 2 off taints lost cell 0 known `.one` -> `.x`
while retaining cell 1 `.one`, cycle 3 restore reloads cell 1 `.one` from
shadow while cell 0 stays `.x`, cycles 4..100 keep cell 0 `.x` under arbitrary
and adversarial command/data streams, the transported X-free ideal observes 0
at cycle 4 so the gap is exactly 1 and exceeds eps = 1/2 and 9/10, unbounded
persistence checkpoints hold, and sabotage variants (off-no-taint,
off-taints-retained, save-no-shadow) are detected.

Standard library only, no Lean import, no shared code with the proof.

Final line: Checker.finish() -> {"task_id": "x-power-retention", "checks": ...,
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
ZERO_STATE = ("zero", False, False)
ONE_STATE = ("one", False, False)
X_STATE = ("x", False, False)
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
W = 2
MODES = ("active", "save", "off", "restore")
CMDS = ("run", "save", "off", "restore")


# ---- frozen one-bit tables, independently transcribed ----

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


def x_top_obs_at(live, j) -> Fraction:
    return ONE if xdet(live[j]) == "top" else ZERO


# ---- power-domain FSM, transcribed from the contract (not the proof) ----

def power_init():
    return (
        "active",
        False,
        (False,) * W,
        (ZERO_STATE,) * W,
        ("zero",) * W,
    )


def power_retained(state, j):
    _mode, valid, mask, _live, _shadow = state
    return valid and mask[j]


def power_step(state, inp, *, variant="correct"):
    """One cycle of the contract's multi-phase power-domain FSM.

    inp = (cmd, keep, din) with keep a length-W bool tuple and din a
    length-W FourState tuple.  `variant` selects a deliberately wrong
    sabotage model: no_taint (off leaves live unchanged), whole_array (off
    taints retained cells too), no_shadow (save does not snapshot live into
    shadow).
    """
    mode, valid, mask, live, shadow = state
    cmd, keep, din = inp

    if mode == "active" and cmd == "run":
        return (mode, valid, mask,
                tuple(xstep(live[j], din[j]) for j in range(W)), shadow)
    if mode == "active" and cmd == "save":
        new_shadow = shadow if variant == "no_shadow" else tuple(live[j][0] for j in range(W))
        return ("save", True, keep, live, new_shadow)
    if mode == "save" and cmd == "off":
        if variant == "no_taint":
            new_live = live
        elif variant == "whole_array":
            new_live = (X_STATE,) * W
        else:
            new_live = tuple(
                live[j] if power_retained(state, j) else X_STATE
                for j in range(W)
            )
        return ("off", valid, mask, new_live, shadow)
    if mode == "off" and cmd == "restore":
        new_live = tuple(
            (shadow[j], False, False) if power_retained(state, j) else live[j]
            for j in range(W)
        )
        return ("restore", valid, mask, new_live, shadow)
    if mode == "restore" and cmd == "run":
        return ("active", valid, mask,
                tuple(xstep(live[j], din[j]) for j in range(W)), shadow)
    return state


def power_run(inp, t: int, *, variant="correct"):
    """Known-zero init; cycle t steps power_step with the input at cycle t."""
    s = power_init()
    for n in range(t):
        s = power_step(s, inp(n), variant=variant)
    return s


def power_eval(inp, t: int, *, variant="correct"):
    return power_run(inp, t, variant=variant)[3]


def power_eval_after_witness(prefix, tail, t: int):
    """State at cycle t >= 4: run the save/off/restore prefix for cycles
    0..3, then apply the arbitrary/adversarial `tail` stream from cycle 4."""
    s = power_run(prefix, 4)
    for n in range(4, t):
        s = power_step(s, tail(n))
    return s[3]


def power_lost_stream(j: int):
    """Cycle 0 run .one; 1 save retaining all except j; 2 off; 3 restore;
    cycles >= 4 run .one (all-known data, no input .x)."""
    def inp(n: int):
        if n == 0:
            return ("run", (False,) * W, ("one",) * W)
        if n == 1:
            return ("save", tuple(k != j for k in range(W)), ("one",) * W)
        if n == 2:
            return ("off", (False,) * W, ("one",) * W)
        if n == 3:
            return ("restore", (False,) * W, ("one",) * W)
        return ("run", (False,) * W, ("one",) * W)
    return inp


# ---- transported frozen X-free ideal ----

def power_to_skid_input(inp):
    """Component k carries din at every cell with known valid/ready .one."""
    _cmd, _keep, din = inp
    return tuple(("one", din[k], "one") for k in range(W))


def transported_spec_state(inp, t: int, j: int, d: bool = False):
    """Frozen xFreeStreamSpec on the converted stream, at cycle t."""
    converted = power_to_skid_input(inp(t))
    data = converted[j][1]
    b = True if data == "one" else False if data == "zero" else d
    reg = "one" if b else "zero"
    return tuple(
        (reg, False, False) if k == j else ZERO_STATE for k in range(W)
    )


def spec_obs(inp, t: int, j: int, d: bool = False) -> Fraction:
    return x_top_obs_at(transported_spec_state(inp, t, j, d), j)


def all_states():
    for mode, valid, mask_bits, regs, shadows in product(
        MODES,
        (False, True),
        product((False, True), repeat=W),
        product(FOUR, repeat=W),
        product(("zero", "one", "x", "z"), repeat=W),
    ):
        # Keep the exhaustive state grid tractable: live states use the
        # canonical register with cleared flags (flags are not used by the
        # power FSM itself; xStep clears them).
        live = tuple((r, False, False) for r in regs)
        yield (mode, valid, mask_bits, live, shadows)


def all_cmd_keep_din():
    for cmd, keep, din in product(CMDS, product((False, True), repeat=W),
                                  product(("zero", "one", "x", "z"), repeat=W)):
        yield (cmd, keep, din)


def main() -> int:
    c = Checker("x-power-retention")
    stream0 = power_lost_stream(0)

    # --- frozen xStep tables ---
    for reg in FOUR:
        for under in (False, True):
            for mux in (False, True):
                st = (reg, under, mux)
                for data in FOUR:
                    want = "x" if reg == "x" else data
                    c.equal(xstep(st, data), (want, False, False),
                            f"xStep: reg {reg}, flags {(under, mux)}, data {data}")

    # --- cycle-by-cycle all-known save -> off -> restore trajectory ---
    at0 = power_run(stream0, 1)
    c.equal(at0[0], "active", "cycle 0: mode active")
    c.equal(at0[3], (ONE_STATE, ONE_STATE),
            "cycle 0 run .one: live known one in both cells")

    at1 = power_run(stream0, 2)
    c.equal(at1[0], "save", "cycle 1 save: mode save")
    c.equal(at1[1], True, "cycle 1 save: shadowValid true")
    c.equal(at1[2], (False, True),
            "cycle 1 save: per-cell retention mask retains only neighbour 1")
    c.equal(at1[4], ("one", "one"),
            "cycle 1 save: shadow snapshots live registers (both .one)")
    c.equal(at1[3], (ONE_STATE, ONE_STATE),
            "cycle 1 save: live untouched")

    at2 = power_run(stream0, 3)
    c.equal(at2[0], "off", "cycle 2 off: mode off")
    c.equal(at2[3][0][0], "x",
            "cycle 2 off: non-retained cell 0 tainted known .one -> .x")
    c.equal(at2[3][1], ONE_STATE,
            "cycle 2 off: retained neighbour cell 1 preserved .one cell-for-cell")

    at3 = power_run(stream0, 4)
    c.equal(at3[0], "restore", "cycle 3 restore: mode restore")
    c.equal(at3[3][0][0], "x",
            "cycle 3 restore: lost non-retained cell 0 stays .x")
    c.equal(at3[3][1], ONE_STATE,
            "cycle 3 restore: retained neighbour cell 1 reloaded .one from shadow")
    c.equal(at3[4], ("one", "one"),
            "cycle 3 restore: shadow preserved")

    # --- cycle-2 off taint leaf and cycle-4 witness from frozen theorems ---
    c.equal(power_eval(stream0, 4)[0][0], "x",
            "cycle 4 eval: lost cell 0 is .x")
    c.equal(power_eval(stream0, 4)[1], ONE_STATE,
            "cycle 4 eval: retained neighbour cell 1 is known .one")
    c.equal(power_run(stream0, 4)[0], "restore",
            "cycle 4 state mode is restore (the run transitions to active only on next command)")

    # --- persistence: step-level invariant and exhaustive reachable set ---
    def sticky_ok(state, inp):
        live = state[3]
        nxt = power_step(state, inp)
        return all((live[j][0] != "x") or (nxt[3][j][0] == "x")
                   for j in range(W))

    def power_inv(state):
        """The contract's mode/shadow/live invariant along a run."""
        mode, valid, mask, live, shadow = state
        if mode == "active":
            return True
        if mode == "save":
            return all(shadow[j] == live[j][0] for j in range(W))
        # off / restore: any live .x cell has no valid backup or shadow .x
        return all(
            live[j][0] != "x" or (not power_retained(state, j)) or shadow[j] == "x"
            for j in range(W)
        )

    def step_preserves_inv(s, i):
        nxt = power_step(s, i)
        return (not power_inv(s)) or power_inv(nxt)

    c.check(all(step_preserves_inv(s, i) for s in all_states() for i in all_cmd_keep_din()),
            "power_step: mode/shadow/live invariant is preserved over all "
            "modes x retention masks x live/shadow values x commands x data")

    # Sample the invariant states that carry a lost .x cell in every phase
    # and check direct one-step persistence for every mode x command.
    sample_states = []
    for mode, valid in product(MODES, (False, True)):
        for mask1 in (False, True):
            mask = (False, mask1)
            for other_live in ("zero", "one", "x"):
                live = ((X_STATE if mode in ("off", "restore") else ONE_STATE),
                        (other_live, False, False))
                for sh0 in ("zero", "one", "x", "z"):
                    s = (mode, valid, mask, live, ("x", sh0))
                    if mode == "save":
                        s = (mode, valid, mask,
                             (("x", False, False), (other_live, False, False)),
                             ("x", other_live))
                    if power_inv(s):
                        sample_states.append(s)
    c.check(sample_states and
            all(sticky_ok(s, i) for s in sample_states for i in all_cmd_keep_din()),
            "power_step: an .x live cell stays .x across every mode x command "
            "and per-cell retention/data input on all sampled invariant states")

    # Reachable-state exploration after cycle 3 under every possible input.
    initial = power_run(stream0, 4)
    seen = {initial}
    stack = [initial]
    alphabet = list(all_cmd_keep_din())
    while stack:
        s = stack.pop()
        for i in alphabet:
            nxt = power_step(s, i)
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    c.check(all(s[3][0][0] == "x" for s in seen),
            "power_step: cell 0 remains .x in every state reachable after cycle 3 "
            f"under all {len(alphabet)} W=2 inputs ({len(seen)} states explored)")

    # --- cycles 4..100 under adversarial streams ---
    def adversarial_streams():
        # constant, periodic, and seeded pseudorandom command/data streams
        for cmd in CMDS:
            for keep in product((False, True), repeat=W):
                yield lambda n, cmd=cmd, keep=keep: (cmd, keep, ("one",) * W)
        # stale-save / restore sequences and random streams with all four values
        rng = random.Random(90)
        for _ in range(8):
            table = [(rng.choice(CMDS),
                      tuple(rng.choice((False, True)) for _ in range(W)),
                      tuple(rng.choice(FOUR) for _ in range(W)))
                     for _ in range(101)]
            yield lambda n, table=table: table[n]
        # explicit adversarial patterns: save without retention, repeated
        # restore/off, and restore of a saved shadow containing known data
        def pattern(n: int):
            seq = [("run", (False, False), ("one", "one")),
                   ("save", (False, False), ("one", "one")),
                   ("off", (False, True), ("one", "one")),
                   ("restore", (True, True), ("one", "one")),
                   ("restore", (False, True), ("zero", "zero")),
                   ("off", (True, True), ("one", "one")),
                   ("off", (False, False), ("one", "one"))]
            return seq[n % len(seq)]
        yield pattern

    streams = list(adversarial_streams())
    c.check(len(streams) >= 20, f"adversarial stream battery has {len(streams)} streams")
    for sidx, inp in enumerate(streams):
        ok = True
        for t in range(4, 101):
            if power_eval_after_witness(stream0, inp, t)[0][0] != "x":
                ok = False
                break
        c.check(ok, f"persistence: cell 0 stays .x at cycles 4..100 on adversarial stream {sidx}")
    for l in (0, 1, 2, 3, 7, 11, 49, 97):
        c.equal(power_eval(stream0, 4 + l)[0][0], "x",
                f"witness stream: cell 0 reg = x at cycle 4 + {l}")
        c.equal(power_eval(stream0, 4 + l)[1], ONE_STATE,
                f"witness stream: retained cell 1 stays known .one at cycle 4 + {l}")

    # --- observation gap exactly 1 against the transported ideal ---
    for l in (0, 1, 2, 3, 7, 11, 49, 97):
        circuit = x_top_obs_at(power_eval(stream0, 4 + l), 0)
        ideal = spec_obs(stream0, 4, 0, False)
        c.equal(circuit, ONE, f"circuit observation at 4 + {l} is 1")
        c.equal(ideal, ZERO, "transported ideal observation at cycle 4 is 0")
        gap = abs(circuit - ideal)
        c.equal(gap, ONE, f"observation gap is exactly 1 at shift {l}")
        for eps in (Fraction(1, 2), Fraction(9, 10)):
            c.lt(eps, gap, f"eps {eps} < gap 1 => LatencyRefines fails at shift {l}")
    c.lt(Fraction(99, 100), ONE, "99/100 < 1")
    c.le(ONE, ONE, "eps = 1 is NOT refuted by the gap-1 witness")

    # --- retained neighbour and unretained target separation at off ---
    c.check(power_retained(at1, 1) and not power_retained(at1, 0),
            "save establishes retention-valid cell 1 and non-retained cell 0")
    c.equal(at2[3][1], at1[3][1], "off preserves retained cell 1 cell-for-cell")
    c.check(at2[3][0] != at1[3][0], "off changes non-retained cell 0 to .x")

    # --- unbounded persistence checkpoints ---
    for B in (0, 1, 5, 50, 200):
        k = B + 1
        c.check(B < k, f"unbounded: B={B} < k={k}")
        c.equal(power_eval(power_lost_stream(0), 4 + k)[0][0], "x",
                f"unbounded: lost cell 0 = x at cycle 4 + {k} beyond bound {B}")

    # --- transport adapter equals the frozen spec on the converted stream ---
    c.check(all(
        spec_obs(stream0, t, 0, False) == ZERO
        and transported_spec_state(stream0, t, 0, False)[0]
            == ("one", False, False)
        if power_to_skid_input(stream0(t))[0][1] == "one"
        else spec_obs(stream0, t, 0, False) == ZERO
        for t in range(0, 6)),
        "powerFreeStreamSpec: transported ideal reports observation 0 at cell 0")
    c.equal(spec_obs(power_lost_stream(1), 4, 1, False), ZERO,
            "powerFreeStreamSpec: known .one at cycle 4 observes 0 for any cell")

    # --- sabotage sensitivity: a cross-check that cannot fail is decoration ---
    no_taint = power_run(stream0, 3, variant="no_taint")
    c.check(no_taint[3][0][0] != "x",
            "sabotage: off-no-taint variant detected (lost cell never taints)")
    c.equal(no_taint[3][0][0], "one",
            "sabotage: off-no-taint leaves lost cell as known .one at cycle 2")

    whole = power_run(stream0, 3, variant="whole_array")
    c.check(whole[3][1] != ONE_STATE,
            "sabotage: off-taints-retained variant detected (neighbour tainted)")
    c.equal(whole[3][1], X_STATE,
            "sabotage: off-taints-retained sets retained neighbour to .x at off")
    c.equal(power_run(stream0, 3)[3][1], ONE_STATE,
            "correct model: retained neighbour stays .one at off")

    no_shadow = power_run(stream0, 4, variant="no_shadow")
    c.check(no_shadow[3][1] != ONE_STATE,
            "sabotage: save-no-shadow variant detected (restore reloads stale data)")
    c.equal(no_shadow[3][1][0], "zero",
            "sabotage: save-no-shadow restores retained neighbour to stale .zero")
    c.equal(no_shadow[4], ("zero", "zero"),
            "sabotage: save-no-shadow shadow remains stale .zero")
    c.equal(power_run(stream0, 4)[3][1], ONE_STATE,
            "correct model: restore reloads retained neighbour .one from shadow")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

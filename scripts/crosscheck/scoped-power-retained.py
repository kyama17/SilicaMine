#!/usr/bin/env python3
"""Independent Verifier cross-check for `scoped-power-retained` (issue #114).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  Standard library only, no
Lean import.  The model is finite and exact (all observations and budgets are
`fractions.Fraction`):

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    PowerState= (mode, shadowValid, retMask, live, shadow)
    powerStep = frozen #90 multi-phase mode x command transition
                (4 modes x 4 commands = 16 entries)
    powerCircuit = powerInit / powerStep / out = live
    xTopObs   = 1 iff xDet (state[j]) = top, else 0
    ideal     = frozen xFreeStreamSpec transported along powerToSkidInput

We re-implement the protocol predicates and witness streams, verify P
membership/negation, the exact 16-entry powerStep mode x command table, the
all-known active-run positive witness, PowerTargetInv multi-cycle preservation
(including an exhaustive W = 2 one-step sweep over invariant states and
protocol inputs), save/off/restore retained-target knownness plus non-retained
taint persistence, both clause isolation/stream sharpness/protocol
counterexamples (keep via powerLostStream, known-din via powerUnknownDinStream
admission and eps = 1/2 refusal), interface conservativity/error monotonicity,
correct contravariant protocol monotonicity, reversed-orientation refutation at
eps = 0 < 1 (P = retained, Q = known-din-only), sharpness consistency across
P subset Q, W = 2 multi-phase non-vacuity (target retained .one, neighbor lost
.x, mode restore at eval cycle 4, circuit (0,1) vs ideal (0,0)), concrete
observer .cst false vs .cst true mismatch with both xTopObs = 0, and #85
reset-seeded separation at eps = 0.  Sabotage variants (drop known-din, drop
keep, wrong target cell, off no-taint, off retained taint, save-no-shadow,
reversed protocol monotonicity direction, substitute known data-value observer)
must fail the claimed property and be detected.

Final line: Checker.finish() -> {"task_id": "scoped-power-retained",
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
MODES = ("active", "save", "off", "restore")
CMDS = ("run", "save", "off", "restore")
BOOLS = (False, True)
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
HALF = Fraction(1, 2)
NINE_TENTHS = Fraction(9, 10)
ZERO_CELL = ("zero", False, False)
ONE_CELL = ("one", False, False)
X_CELL = ("x", False, False)
RESET_CELL = ("x", True, False)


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
# Frozen #90 power-domain step / circuit / transported ideal, from the contract
# ---------------------------------------------------------------------------

def power_init(W):
    return (
        "active",
        False,
        tuple(False for _ in range(W)),
        tuple(ZERO_CELL for _ in range(W)),
        tuple("zero" for _ in range(W)),
    )


def power_retained(state, j):
    """Frozen powerRetained: shadowValid = true and retMask j = true."""
    _mode, valid, mask, _live, _shadow = state
    return valid is True and mask[j] is True


def power_step(state, inp, W, *, variant="correct"):
    """One powerStep transition.  `variant` selects wrong sabotage models.

      off_no_taint         save/off preserves non-retained live cells
      off_retained_taint   save/off taints retained cells and preserves others
      save_no_shadow       active/save does not install shadowValid/shadow
    """
    mode, valid, mask, live, shadow = state
    cmd, keep, din = inp
    if mode == "active" and cmd == "run":
        new_live = tuple(xstep(live[k], din[k]) for k in range(W))
        return (mode, valid, mask, new_live, shadow)
    if mode == "active" and cmd == "save":
        if variant == "save_no_shadow":
            return ("save", False, tuple(keep), live, shadow)
        return (
            "save",
            True,
            tuple(keep),
            live,
            tuple(live[k][0] for k in range(W)),
        )
    if mode == "save" and cmd == "off":
        if variant == "off_no_taint":
            return ("off", valid, mask, live, shadow)
        if variant == "off_retained_taint":
            new_live = tuple(
                X_CELL if power_retained(state, k) else live[k]
                for k in range(W)
            )
            return ("off", valid, mask, new_live, shadow)
        new_live = tuple(
            live[k] if power_retained(state, k) else X_CELL
            for k in range(W)
        )
        return ("off", valid, mask, new_live, shadow)
    if mode == "off" and cmd == "restore":
        new_live = tuple(
            (shadow[k], False, False) if power_retained(state, k) else live[k]
            for k in range(W)
        )
        return ("restore", valid, mask, new_live, shadow)
    if mode == "restore" and cmd == "run":
        new_live = tuple(xstep(live[k], din[k]) for k in range(W))
        return ("active", valid, mask, new_live, shadow)
    return state


def power_run(inp_stream, t, W, *, variant="correct"):
    state = power_init(W)
    for n in range(t):
        state = power_step(state, inp_stream(n), W, variant=variant)
    return state


def power_eval(inp_stream, t, W, *, variant="correct"):
    """powerCircuit out s = s.live."""
    return power_run(inp_stream, t, W, variant=variant)[3]


def power_eval_cell(inp_stream, t, j, W, *, variant="correct"):
    return power_eval(inp_stream, t, W, variant=variant)[j]


def ideal_state(inp_stream, t, j, d, W):
    """powerFreeStreamSpec j d at cycle t: xFreeStreamSpec on converted input."""
    data = inp_stream(t)[2][j]
    b = True if data == "one" else False if data == "zero" else d
    cell = ("one" if b else "zero", False, False)
    return tuple(cell if k == j else ZERO_CELL for k in range(W))


def spec_obs(inp_stream, t, j, W, *, obs_cell=None, d=False, kind="top"):
    oc = j if obs_cell is None else obs_cell
    return obs_value(kind, ideal_state(inp_stream, t, j, d, W), oc)


# ---------------------------------------------------------------------------
# Concrete streams and protocol predicates (frozen contract definitions)
# ---------------------------------------------------------------------------

def active_known_stream(W):
    one = tuple("one" for _ in range(W))
    keep = tuple(False for _ in range(W))
    inp = ("run", keep, one)
    return lambda n: inp


def lost_stream(j, W):
    one = tuple("one" for _ in range(W))
    keep_false = tuple(False for _ in range(W))

    def stream(n):
        if n == 0:
            return ("run", keep_false, one)
        if n == 1:
            return ("save", tuple(k != j for k in range(W)), one)
        if n == 2:
            return ("off", keep_false, one)
        if n == 3:
            return ("restore", keep_false, one)
        return ("run", keep_false, one)

    return stream


def unknown_din_stream(j, W):
    one = tuple("one" for _ in range(W))
    keep_false = tuple(False for _ in range(W))
    din0 = tuple("x" if k == j else "one" for k in range(W))

    def stream(n):
        if n == 0:
            return ("run", keep_false, din0)
        return ("run", keep_false, one)

    return stream


def data_mismatch_stream(j, W):
    one = tuple("one" for _ in range(W))
    keep_false = tuple(False for _ in range(W))
    din0 = tuple("zero" if k == j else "one" for k in range(W))

    def stream(n):
        if n == 0:
            return ("run", keep_false, din0)
        return ("run", keep_false, one)

    return stream


def retained_target_stream(j, W):
    one = tuple("one" for _ in range(W))
    keep_false = tuple(False for _ in range(W))

    def stream(n):
        if n == 0:
            return ("run", keep_false, one)
        if n == 1:
            return ("save", tuple(k == j for k in range(W)), one)
        if n == 2:
            return ("off", keep_false, one)
        if n == 3:
            return ("restore", keep_false, one)
        return ("run", keep_false, one)

    return stream


def stream_width(stream):
    return len(stream(0)[1])


def din_known(stream, K=12):
    W = stream_width(stream)
    return all(
        stream(t)[2][k] in KNOWN
        for t in range(K)
        for k in range(W)
    )


def save_keeps(stream, j, K=12):
    return all(
        stream(t)[0] != "save" or stream(t)[1][j] is True
        for t in range(K)
    )


def P_unrestricted(_stream):
    return True


def P_din_known(stream):
    return din_known(stream)


def P_save_keeps(j):
    return lambda stream: save_keeps(stream, j)


def P_without_keep(stream):
    return din_known(stream)


def P_without_known_din(j):
    return lambda stream: save_keeps(stream, j)


def P_known_din_only(j):
    _ = j
    return lambda stream: din_known(stream)


def P_retained(j):
    return lambda stream: din_known(stream) and save_keeps(stream, j)


# ---------------------------------------------------------------------------
# Finite scoped-refinement semantics for interface-law checks
# ---------------------------------------------------------------------------

def stream_good(stream, j, W, *, eps, l, cycles, kind="top",
                variant="correct", obs_cell=None, spec_j=None):
    oc = j if obs_cell is None else obs_cell
    sj = j if spec_j is None else spec_j
    for t in cycles:
        circ = obs_value(kind, power_run(stream, t + l, W, variant=variant)[3], oc)
        ideal = spec_obs(stream, t, sj, W, obs_cell=oc, kind=kind)
        if abs(circ - ideal) > eps:
            return False
    return True


def scoped_holds(P, streams, j, W, *, eps, l, cycles, kind="top",
                 variant="correct"):
    return all(
        stream_good(s, j, W, eps=eps, l=l, cycles=cycles, kind=kind,
                    variant=variant)
        for s in streams if P(s)
    )


def latency_refines_holds(streams, j, W, *, eps, l, cycles, kind="top",
                          variant="correct"):
    return scoped_holds(P_unrestricted, streams, j, W, eps=eps, l=l,
                        cycles=cycles, kind=kind, variant=variant)


# ---------------------------------------------------------------------------
# PowerTargetInv
# ---------------------------------------------------------------------------

def power_target_inv(state, j):
    mode, valid, mask, live, shadow = state
    reg, under_rst, mux_x = live[j]
    return (
        reg in KNOWN
        and under_rst is False
        and mux_x is False
        and shadow[j] in KNOWN
        and (not valid or bool(mask[j]))
        and (mode != "save" or bool(valid))
    )


def all_protocol_inputs(W, j):
    for cmd in CMDS:
        for keep in product(BOOLS, repeat=W):
            for din in product(KNOWN, repeat=W):
                if cmd == "save" and not keep[j]:
                    continue
                yield (cmd, keep, din)


def all_invariant_states(W, j):
    masks = list(product(BOOLS, repeat=W))
    lives = list(product((ZERO_CELL, ONE_CELL), repeat=W))
    shadows = list(product(KNOWN, repeat=W))
    for mode in MODES:
        for valid in BOOLS:
            for mask in masks:
                for live in lives:
                    for shadow in shadows:
                        st = (mode, valid, mask, live, shadow)
                        if power_target_inv(st, j):
                            yield st


def reset_run(t, W):
    """Frozen #85 xResetInitCircuit run under the all-known active input."""
    state = tuple(RESET_CELL for _ in range(W))
    for _ in range(t):
        state = tuple(xstep(state[k], "one") for k in range(W))
    return state


def main() -> int:
    c = Checker("scoped-power-retained")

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
    # 2. Exact 16-entry powerStep mode x command transition table
    # ------------------------------------------------------------------
    mask0 = (True, False)
    live0 = (ONE_CELL, ZERO_CELL)
    shadow0 = ("zero", "one")

    def base_state(mode):
        return (mode, True, mask0, live0, shadow0)

    def make_inp(cmd):
        return (cmd, (False, True), ("zero", "one"))

    active_run_tail = ("active", True, mask0, (ZERO_CELL, ONE_CELL), shadow0)
    unchanged = {
        ("active", "off"): ("active", True, mask0, live0, shadow0),
        ("active", "restore"): ("active", True, mask0, live0, shadow0),
        ("save", "run"): ("save", True, mask0, live0, shadow0),
        ("save", "save"): ("save", True, mask0, live0, shadow0),
        ("save", "restore"): ("save", True, mask0, live0, shadow0),
        ("off", "run"): ("off", True, mask0, live0, shadow0),
        ("off", "save"): ("off", True, mask0, live0, shadow0),
        ("off", "off"): ("off", True, mask0, live0, shadow0),
        ("restore", "save"): ("restore", True, mask0, live0, shadow0),
        ("restore", "off"): ("restore", True, mask0, live0, shadow0),
        ("restore", "restore"): ("restore", True, mask0, live0, shadow0),
    }
    expected_table = dict(unchanged)
    expected_table.update({
        ("active", "run"): active_run_tail,
        ("active", "save"): (
            "save", True, (False, True), live0, ("one", "zero")),
        ("save", "off"): (
            "off", True, mask0, (ONE_CELL, X_CELL), shadow0),
        ("off", "restore"): (
            "restore", True, mask0, (ZERO_CELL, ZERO_CELL), shadow0),
        ("restore", "run"): active_run_tail,
    })
    table_ok = True
    for mode in MODES:
        for cmd in CMDS:
            got = power_step(base_state(mode), make_inp(cmd), 2)
            want = expected_table[(mode, cmd)]
            if got != want:
                table_ok = False
    c.check(table_ok and len(expected_table) == 16,
            "powerStep exact 16-entry mode x command transition table "
            "(4 modes x 4 commands, concrete W=2 state)")

    # ------------------------------------------------------------------
    # 3. P membership / negation witnesses and clause isolation
    # ------------------------------------------------------------------
    for W in (2, 3):
        for j in range(W):
            act = active_known_stream(W)
            mis = data_mismatch_stream(j, W)
            ret = retained_target_stream(j, W)
            los = lost_stream(j, W)
            unk = unknown_din_stream(j, W)
            c.check(P_retained(j)(act) and P_din_known(act)
                    and P_save_keeps(j)(act),
                    f"P witness: powerActiveKnownStream W={W}, j={j} in P")
            c.check(P_retained(j)(mis),
                    f"P witness: powerDataMismatchStream W={W}, j={j} in P")
            c.check(P_retained(j)(ret),
                    f"P witness: powerRetainedTargetStream W={W}, j={j} in P")
            c.check(P_without_keep(los) and not P_save_keeps(j)(los)
                    and not P_retained(j)(los)
                    and P_known_din_only(j)(los)
                    and not P_without_known_din(j)(los),
                    f"isolation: powerLostStream W={W}, j={j} satisfies "
                    "known-din, violates keep-on-save")
            l1 = los(1)
            c.equal((l1[0], l1[1][j]), ("save", False),
                    f"lost stream cycle 1 fields (cmd, keep j) W={W}, j={j}")
            c.check(P_save_keeps(j)(unk) and not P_din_known(unk)
                    and not P_retained(j)(unk)
                    and P_without_known_din(j)(unk)
                    and not P_without_keep(unk)
                    and not P_known_din_only(j)(unk),
                    f"isolation: powerUnknownDinStream W={W}, j={j} satisfies "
                    "keep vacuously, violates known-din")
            u0 = unk(0)
            c.equal((u0[0], u0[2][j]), ("run", "x"),
                    f"unknown-din stream cycle 0 fields (cmd, din j) "
                    f"W={W}, j={j}")
            c.check(all(unk(n)[0] == "run" and all(d in KNOWN for d in unk(n)[2])
                        for n in range(1, 12)),
                    f"unknown-din later cycles all-known active run "
                    f"W={W}, j={j}")

    # ------------------------------------------------------------------
    # 4. Positive witness, PowerTargetInv preservation and zero-error recovery
    # ------------------------------------------------------------------
    cycles = range(0, 8)
    for W in (2, 3):
        for j in range(W):
            clean_streams = [
                ("active_known", active_known_stream(W)),
                ("data_mismatch", data_mismatch_stream(j, W)),
                ("retained_target", retained_target_stream(j, W)),
            ]
            for name, s in clean_streams:
                c.check(P_retained(j)(s),
                        f"clean stream {name} satisfies P W={W}, j={j}")
                inv_ok = all(power_target_inv(power_run(s, n, W), j)
                             for n in range(0, 10))
                c.check(inv_ok,
                        f"PowerTargetInv multi-cycle preservation {name} "
                        f"cycles 0..9 W={W}, j={j}")
                pos_ok = True
                for l in (0, 1, 2, 5):
                    for t in cycles:
                        circ = x_top_obs(power_run(s, t + l, W)[3], j)
                        ideal = spec_obs(s, t, j, W)
                        if circ != ZERO or ideal != ZERO:
                            pos_ok = False
                        if abs(circ - ideal) > ZERO:
                            pos_ok = False
                c.check(pos_ok,
                        f"positive zero-error scoped recovery {name} "
                        f"W={W}, j={j}")

    # Exhaustive W = 2 one-step PowerTargetInv preservation over all invariant
    # states and all protocol-satisfying inputs at target j = 0.
    one_step_ok = True
    tested = 0
    inputs = list(all_protocol_inputs(2, 0))
    for st in all_invariant_states(2, 0):
        for inp in inputs:
            tested += 1
            nxt = power_step(st, inp, 2)
            if not power_target_inv(nxt, 0):
                one_step_ok = False
    c.check(one_step_ok and tested > 10000,
            f"PowerTargetInv one-step preservation exhaustive W=2, j=0 "
            f"({tested} invariant-state x protocol-input steps)")

    # ------------------------------------------------------------------
    # 5. Save/off/restore retained-target knownness and non-retained taint
    # ------------------------------------------------------------------
    for W in (2, 3):
        for j in range(W):
            ret = retained_target_stream(j, W)
            st4 = power_run(ret, 4, W)
            mode4, _valid, _mask, live4, _shadow = st4
            c.equal(mode4, "restore",
                    f"retained-target mode restore at run cycle 4 "
                    f"W={W}, j={j}")
            c.equal(live4[j], ONE_CELL,
                    f"retained target cell known .one at cycle 4 "
                    f"W={W}, j={j}")
            neighbors = [live4[k] for k in range(W) if k != j]
            c.check(all(cell == X_CELL for cell in neighbors),
                    f"non-retained neighbor cells lost .x at cycle 4 "
                    f"W={W}, j={j}")
            for l in (0, 1, 2, 3, 5):
                st = power_run(ret, 4 + l, W)
                c.equal(st[3][j], ONE_CELL,
                        f"retained target stays known .one at 4+{l} "
                        f"W={W}, j={j}")
                neighbors_l = [st[3][k] for k in range(W) if k != j]
                c.check(all(cell == X_CELL for cell in neighbors_l),
                        f"non-retained taint persists at 4+{l} via "
                        f"power_x_sticky_persistence W={W}, j={j}")
                c.equal(x_top_obs(st[3], j), ZERO,
                        f"retained target circuit top obs 0 at 4+{l} "
                        f"W={W}, j={j}")
                for k in range(W):
                    if k != j:
                        c.equal(x_top_obs(st[3], k), ONE,
                                f"lost neighbor k={k} circuit top obs 1 at "
                                f"4+{l} W={W}, j={j}")
                        c.equal(spec_obs(ret, 4 + l, j, W, obs_cell=k), ZERO,
                                f"lost neighbor k={k} ideal top obs 0 "
                                f"W={W}, j={j}")

    # Explicit W = 2, j = 0 non-vacuity projections: circuit (0,1) vs ideal (0,0)
    rt0 = retained_target_stream(0, 2)
    st4 = power_run(rt0, 4, 2)
    c.equal(st4[0], "restore", "W=2 j=0 non-vacuity mode restore at cycle 4")
    c.equal(power_eval_cell(rt0, 4, 0, 2), ONE_CELL,
            "W=2 j=0 non-vacuity cell 0 known .one at eval cycle 4")
    c.equal(power_eval_cell(rt0, 4, 1, 2), X_CELL,
            "W=2 j=0 non-vacuity neighbor cell 1 lost .x at eval cycle 4")
    c.equal((x_top_obs(power_eval(rt0, 4, 2), 0),
             x_top_obs(power_eval(rt0, 4, 2), 1)),
            (ZERO, ONE),
            "W=2 j=0 non-vacuity circuit top observations (0, 1)")
    c.equal((spec_obs(rt0, 4, 0, 2, obs_cell=0),
             spec_obs(rt0, 4, 0, 2, obs_cell=1)),
            (ZERO, ZERO),
            "W=2 j=0 non-vacuity ideal top observations (0, 0)")

    # ------------------------------------------------------------------
    # 6. Keep-clause witness: powerLostStream taint, sharpness, counterexample
    # ------------------------------------------------------------------
    for W in (2, 3):
        for j in range(W):
            los = lost_stream(j, W)
            for l in (0, 1, 2, 3, 7):
                st = power_run(los, 4 + l, W)
                c.equal(st[3][j][0], "x",
                        f"lost stream target taint .x at 4+{l} W={W}, j={j}")
                circ = x_top_obs(st[3], j)
                ideal = spec_obs(los, 4, j, W)
                c.equal(circ, ONE,
                        f"lost stream circuit obs 1 at 4+{l} W={W}, j={j}")
                c.equal(ideal, ZERO,
                        f"lost stream ideal obs 0 at cycle 4 W={W}, j={j}")
                gap = abs(circ - ideal)
                c.equal(gap, ONE,
                        f"lost stream gap exactly 1 l={l} W={W}, j={j}")
                c.check(HALF < gap and NINE_TENTHS < gap,
                        f"lost stream eps=1/2, 9/10 < gap W={W}, j={j}")
            c.check(not scoped_holds(P_without_keep, [los], j, W,
                                     eps=HALF, l=0, cycles=cycles),
                    f"keep-omission protocol refuses lost at eps=1/2 "
                    f"W={W}, j={j}")
            c.check(not scoped_holds(P_without_keep, [los], j, W,
                                     eps=NINE_TENTHS, l=2, cycles=cycles),
                    f"keep-omission protocol refuses lost at eps=9/10, l=2 "
                    f"W={W}, j={j}")

    # ------------------------------------------------------------------
    # 7. Known-din-clause witness: powerUnknownDinStream taint, sharpness
    # ------------------------------------------------------------------
    for W in (2, 3):
        for j in range(W):
            unk = unknown_din_stream(j, W)
            at1 = power_run(unk, 1, W)
            c.equal(at1[3][j][0], "x",
                    f"unknown-din taints target .x at cycle 1 W={W}, j={j}")
            neighbors = [at1[3][k] for k in range(W) if k != j]
            c.check(all(cell == ONE_CELL for cell in neighbors),
                    f"unknown-din target-only taint; known .one neighbors "
                    f"W={W}, j={j}")
            for l in (0, 1, 2, 3, 7):
                st = power_run(unk, 1 + l, W)
                c.equal(st[3][j][0], "x",
                        f"unknown-din taint persists .x at 1+{l} "
                        f"W={W}, j={j}")
                circ = x_top_obs(st[3], j)
                ideal = spec_obs(unk, 1, j, W)
                c.equal(circ, ONE,
                        f"unknown-din circuit obs 1 at 1+{l} W={W}, j={j}")
                c.equal(ideal, ZERO,
                        f"unknown-din ideal obs 0 at cycle 1 W={W}, j={j}")
                gap = abs(circ - ideal)
                c.equal(gap, ONE,
                        f"unknown-din gap exactly 1 l={l} W={W}, j={j}")
                c.lt(HALF, gap,
                     f"unknown-din eps=1/2 < gap W={W}, j={j}")
            c.check(not scoped_holds(P_without_known_din(j), [unk], j, W,
                                     eps=HALF, l=0, cycles=cycles),
                    f"known-din-omission protocol refuses unknown-din at "
                    f"eps=1/2 W={W}, j={j}")
            c.check(not scoped_holds(P_without_known_din(j), [unk], j, W,
                                     eps=NINE_TENTHS, l=3, cycles=cycles),
                    f"known-din-omission protocol refuses unknown-din at "
                    f"eps=9/10, l=3 W={W}, j={j}")

    # ------------------------------------------------------------------
    # 8. Stream sharpness and inclusion consistency across P subset Q
    # ------------------------------------------------------------------
    witness_streams = [
        active_known_stream(2),
        data_mismatch_stream(0, 2),
        retained_target_stream(0, 2),
        lost_stream(0, 2),
        unknown_din_stream(0, 2),
        active_known_stream(3),
        lost_stream(1, 3),
    ]
    sharp_ok = True
    for P in (P_without_keep, P_unrestricted, P_known_din_only(0)):
        if P(lost_stream(0, 2)) and scoped_holds(
                P, witness_streams, 0, 2, eps=HALF, l=0, cycles=cycles):
            sharp_ok = False
    for P in (P_without_known_din(0), P_unrestricted):
        if P(unknown_din_stream(0, 2)) and scoped_holds(
                P, witness_streams, 0, 2, eps=HALF, l=0, cycles=cycles):
            sharp_ok = False
    c.check(sharp_ok,
            "stream sharpness: predicates admitting lost or unknown-din fail "
            "the scoped claim at eps=1/2")

    incl_ok = True
    for P, Q, bad in (
        (P_without_keep, P_unrestricted, lost_stream(0, 2)),
        (P_known_din_only(0), P_unrestricted, lost_stream(0, 2)),
        (P_without_known_din(0), P_unrestricted, unknown_din_stream(0, 2)),
    ):
        subset = all((not P(s)) or Q(s) for s in witness_streams)
        if not (subset and P(bad) and Q(bad)):
            incl_ok = False
        if scoped_holds(Q, witness_streams, 0, 2, eps=HALF, l=0,
                        cycles=cycles):
            incl_ok = False
    c.check(incl_ok,
            "sharpness inclusion consistency P subset Q: widened Q still "
            "refuses bad witnesses at eps=1/2")

    # ------------------------------------------------------------------
    # 9. Interface laws: conservativity, transport, error mono, contravariance
    # ------------------------------------------------------------------
    for W in (2, 3):
        for j in range(W):
            streams = [
                active_known_stream(W),
                data_mismatch_stream(j, W),
                retained_target_stream(j, W),
                lost_stream(j, W),
                unknown_din_stream(j, W),
            ]
            for eps in (ZERO, HALF, Fraction(2, 1)):
                for l in (0, 1):
                    lhs = scoped_holds(P_unrestricted, streams, j, W,
                                       eps=eps, l=l, cycles=cycles)
                    rhs = latency_refines_holds(streams, j, W,
                                                eps=eps, l=l, cycles=cycles)
                    c.equal(lhs, rhs,
                            f"conservativity PowerUnrestrictedProtocol iff "
                            f"LatencyRefines eps={eps}, l={l}, W={W}, j={j}")
            clean = [active_known_stream(W), data_mismatch_stream(j, W),
                     retained_target_stream(j, W)]
            # transport: LatencyRefines => any scoped P is finite checked by
            # implication on sampled streams (if universal holds then scoped).
            lat_holds = latency_refines_holds(streams, j, W, eps=ONE, l=0,
                                               cycles=cycles)
            scoped_one = scoped_holds(P_retained(j), streams, j, W,
                                      eps=ONE, l=0, cycles=cycles)
            c.check((not lat_holds) or scoped_one,
                    f"transport LatencyRefines -> scoped P W={W}, j={j}")
            mono_ok = all(
                (not scoped_holds(P_retained(j), clean, j, W,
                                  eps=ZERO, l=0, cycles=cycles))
                or scoped_holds(P_retained(j), clean, j, W,
                                eps=eps2, l=0, cycles=cycles)
                for eps2 in (ZERO, HALF, ONE, Fraction(2, 1))
            )
            c.check(mono_ok,
                    f"error monotonicity: exact bound transports to larger eps "
                    f"W={W}, j={j}")

    # Contravariant monotonicity over all finite protocol masks of sampled
    # streams at W=2, j=0; check Q subset P => (Scoped P => Scoped Q).
    masks_streams = [
        active_known_stream(2),
        data_mismatch_stream(0, 2),
        retained_target_stream(0, 2),
        lost_stream(0, 2),
        unknown_din_stream(0, 2),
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

    # Reversed orientation (#112 erratum) refutation at eps = 0 < 1 using
    # P = PowerRetainedReadProtocol 0 and Q = PowerKnownDinOnlyProtocol 0.
    P_ret0 = P_retained(0)
    Q_kdo0 = P_known_din_only(0)
    p_subset_q = all((not P_ret0(s)) or Q_kdo0(s) for s in masks_streams)
    p_pos_eps0 = scoped_holds(P_ret0, masks_streams, 0, 2,
                              eps=ZERO, l=0, cycles=cycles)
    q_neg_eps0 = not scoped_holds(Q_kdo0, masks_streams, 0, 2,
                                  eps=ZERO, l=0, cycles=cycles)
    c.check(p_subset_q and p_pos_eps0 and q_neg_eps0 and ZERO < ONE,
            "reversed orientation refuted at eps=0<1: P=retained subset "
            "Q=known-din-only, P positive at 0, Q negative at 0")

    # ------------------------------------------------------------------
    # 10. Concrete observer value mismatch
    # ------------------------------------------------------------------
    mis0 = data_mismatch_stream(0, 2)
    circ1 = power_run(mis0, 1, 2)[3]
    ideal1 = ideal_state(mis0, 1, 0, False, 2)
    c.equal(xdet(circ1[0]), ("cst", False),
            "observer mismatch W=2 j=0: circuit xDet = .cst false at cycle 1")
    c.equal(xdet(ideal1[0]), ("cst", True),
            "observer mismatch W=2 j=0: ideal xDet = .cst true at cycle 1")
    c.equal(x_top_obs(circ1, 0), ZERO,
            "observer mismatch: circuit xTopObs = 0")
    c.equal(x_top_obs(ideal1, 0), ZERO,
            "observer mismatch: ideal xTopObs = 0")
    c.check(x_value_obs(circ1, 0) == ZERO and x_value_obs(ideal1, 0) == ONE,
            "observer mismatch: known data values 0 vs 1 differ under P")

    # ------------------------------------------------------------------
    # 11. #85 reset-seeded boundary separation at eps = 0
    # ------------------------------------------------------------------
    for W in (2, 3):
        for j in range(W):
            act = active_known_stream(W)
            c.check(P_retained(j)(act),
                    f"#85 separation: active known stream in P W={W}, j={j}")
            for l in (0, 1, 2, 3):
                rst = reset_run(1 + l, W)
                c.equal(rst[j][0], "x",
                        f"#85 separation: xResetInitCircuit keeps .x at "
                        f"1+{l} W={W}, j={j}")
                circ = x_top_obs(rst, j)
                ideal = spec_obs(act, 1, j, W)
                c.equal(circ, ONE,
                        f"#85 separation: reset circuit obs 1 at 1+{l} "
                        f"W={W}, j={j}")
                c.equal(ideal, ZERO,
                        f"#85 separation: ideal obs 0 at cycle 1 "
                        f"W={W}, j={j}")
                c.check(abs(circ - ideal) > ZERO,
                        f"#85 separation: eps=0 refused at 1+{l} "
                        f"W={W}, j={j}")
            c.check(all(x_top_obs(power_run(act, n, W)[3], j) == ZERO
                        for n in range(0, 8)),
                    f"#85 separation: powerCircuit stays observed 0 under "
                    f"same active stream W={W}, j={j}")

    # ------------------------------------------------------------------
    # 12. Sabotage variants MUST fail the claimed property and be detected
    # ------------------------------------------------------------------
    # (a) protocol drops known-din
    W, j = 2, 0
    unk0 = unknown_din_stream(j, W)
    mut_p = P_save_keeps(j)
    c.check(mut_p(unk0) and not P_retained(j)(unk0)
            and not scoped_holds(mut_p, [unk0], j, W, eps=ZERO, l=0,
                                 cycles=cycles),
            "sabotage drop known-din: admits unknown-din and breaks "
            "zero-error positive recovery (detected)")

    # (b) protocol drops keep
    los0 = lost_stream(j, W)
    mut_p = P_din_known
    c.check(mut_p(los0) and not P_retained(j)(los0)
            and not scoped_holds(mut_p, [los0], j, W, eps=ZERO, l=0,
                                 cycles=cycles),
            "sabotage drop keep: admits lost stream and breaks zero-error "
            "positive recovery (detected)")

    # (c) wrong target cell (neighbor cell 1 instead of retained cell 0)
    ret0 = retained_target_stream(j, W)
    c.check(P_retained(j)(ret0)
            and stream_good(ret0, j, W, eps=ZERO, l=0, cycles=cycles)
            and not stream_good(ret0, j, W, eps=ZERO, l=0, cycles=cycles,
                                obs_cell=1, spec_j=0),
            "sabotage wrong target cell: neighbor cell 1 is lost (obs gap 1) "
            "under the protocol retaining cell 0 (detected)")

    # (d) powerStep off branch no-taint
    st_mut = power_run(ret0, 4, W, variant="off_no_taint")
    st_lost = power_run(los0, 4, W, variant="off_no_taint")
    c.check(st_mut[3][1] != X_CELL and st_lost[3][0][0] != "x",
            "sabotage off no-taint: non-retained neighbor not lost and lost "
            "witness no longer tainted .x (detected)")

    # (e) powerStep off branch retained-cell taint inversion
    st_off_ok = power_run(ret0, 3, W)
    st_off_mut = power_run(ret0, 3, W, variant="off_retained_taint")
    c.check(st_off_ok[3][0] == ONE_CELL and st_off_mut[3][0][0] == "x"
            and st_off_mut[3][1] != X_CELL,
            "sabotage off retained taint inversion: retained target tainted "
            "and non-retained neighbor not lost (detected)")

    # (f) active/save does not install valid shadow
    st_save_mut = power_run(ret0, 4, W, variant="save_no_shadow")
    c.check(st_save_mut[3][0][0] != "one"
            and not stream_good(ret0, j, W, eps=ZERO, l=0, cycles=cycles,
                                variant="save_no_shadow"),
            "sabotage save-no-shadow: retained target not recovered and "
            "positive zero-error recovery breaks (detected)")

    # (g) reversed protocol monotonicity direction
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

    # (h) substitute known 0/1 data-value observer
    c.check(x_value_obs(circ1, 0) == ZERO and x_value_obs(ideal1, 0) == ONE
            and not stream_good(mis0, j, W, eps=ZERO, l=0, cycles=cycles,
                                kind="value"),
            "sabotage known-data-value observer: data-mismatch stream has "
            "value gap 1 > 0, positive zero-error claim fails (detected)")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

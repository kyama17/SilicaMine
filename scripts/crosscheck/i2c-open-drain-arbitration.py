#!/usr/bin/env python3
"""Independent Verifier cross-check for `i2c-open-drain-arbitration` (issue #124).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  Standard library only, no
Lean import.

Model (all Boolean, exact):

    I2cActive N     = Fin N → Prop
    I2cBusHigh      active drives := ∀ i, active i → drives i = true
    I2cNextActive   active drives i :=
        active i ∧ (drives i = false ∨ I2cBusHigh active drives)
    I2cActiveRun    frame 0 := fun _ => True
                    frame (t+1) i := I2cNextActive (I2cActiveRun frame t)
                                       (fun j => frame j t) i
    I2cWireHigh     frame t := I2cBusHigh (I2cActiveRun frame t)
                                 (fun i => frame i t)
    prefixCode      frame i 0 = 0
                    frame i (t+1) = 2 * prefixCode frame i t +
                                      (if frame i t then 1 else 0)
    PrefixLe        frame i j t := prefixCode frame i t ≤ prefixCode frame j t

The crosscheck enumerates small `N ∈ {2, 3, 4}` over multiple finite frame
schedules (all-equal/all-high, all-low, alternating, dominant/recessive sweeps,
same-prefix tie, pairwise-distinct index bits), bounded to horizon `L = 6`, and
recomputes:

* active sets and one-step dropout transition,
* lexicographic prefix characterization `active t i ↔ ∀ j, PrefixLe i j t`
  (`PrefixLe` via binary `prefixCode`, false < true, earliest bit MSB),
* active monotonicity, prefix agreement, dropout of distinct frames,
  nonempty survivor for `N > 0`, equal-prefix co-survival tie, and uniqueness
  modulo equal prefixes,
* eventual unique survivor for pairwise-distinct frames (with the exact
  first-separation bound `T = max_{i<j}(first_diff(i,j)+1)`, checked for every
  `T ≤ t ≤ L`),
* wire high/low, one-step kept/survivor witness equality, all-survivor wire
  iff, and the prefix-minimal survivor matching the wire bit,
* explicit headline instantiation at every bounded cycle,
* the concrete `N = 2` `i2cFrameDemo` low-wire dropout and
  `i2cFrameHighDemo` high-wire witnesses,
* the `N = 0` vacuous edge (empty quantifiers, no active master, vacuous bus
  high, nonempty-survivor antecedent false) as an explicit edge check only.

Sabotage variants (bus-high drive inversion, dominant/recessive inversion,
dropped `I2cBusHigh` disjunct, dropped active conjunct, initial active all
false, wrong `PrefixLe` order true < false, flipped `≤`, wrong wired-OR wire
definition) MUST fail the claimed property suite and be detected.

Final line: Checker.finish() -> {"task_id": "i2c-open-drain-arbitration",
"checks": ..., "failures": [], "pass": true}.
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

L = 6
DEFAULT_VARIANT = {
    "bus": "correct",
    "next": "correct",
    "init": "all_active",
    "prefix_order": "correct",
    "wire": "correct",
}


def merged(variant: dict | None) -> dict:
    out = dict(DEFAULT_VARIANT)
    if variant:
        out.update(variant)
    return out


# ---------------------------------------------------------------------------
# Contract model, re-implemented from the frozen definitions
# ---------------------------------------------------------------------------

def bus_high(active, drives, variant=None) -> bool:
    v = merged(variant)
    active_idx = [i for i, a in enumerate(active) if a]
    if v["bus"] == "invert":
        return all(drives[i] is False for i in active_idx)
    return all(drives[i] is True for i in active_idx)


def next_active(active, drives, variant=None):
    v = merged(variant)
    bh = bus_high(active, drives, v)
    out = []
    for i, (a, d) in enumerate(zip(active, drives)):
        if v["next"] == "invert_dominant":
            out.append(bool(a and (d is True or bh)))
        elif v["next"] == "drop_bus_high":
            out.append(bool(a and (d is False)))
        elif v["next"] == "drop_active":
            out.append(bool((d is False) or bh))
        else:
            out.append(bool(a and ((d is False) or bh)))
    return tuple(out)


def active_run(N: int, frames, length: int, variant=None):
    v = merged(variant)
    if v["init"] == "all_false":
        cur = (False,) * N
    else:
        cur = (True,) * N
    out = [cur]
    for t in range(length):
        drives = tuple(frames[i][t] for i in range(N))
        cur = next_active(cur, drives, v)
        out.append(cur)
    return out


def prefix_codes(frames, t: int, variant=None):
    v = merged(variant)
    codes = []
    for row in frames:
        c = 0
        for u in range(t):
            bit = row[u]
            if v["prefix_order"] == "true_below_false":
                digit = 0 if bit else 1  # true = 0 < false = 1 (wrong order)
            else:
                digit = 1 if bit else 0  # false = 0 < true = 1 (contract)
            c = 2 * c + digit
        codes.append(c)
    return codes


def prefix_le(codes, i: int, j: int, variant=None) -> bool:
    v = merged(variant)
    if v["prefix_order"] == "reversed":
        return codes[i] >= codes[j]
    return codes[i] <= codes[j]


def wire_high(N: int, frames, active, t: int, variant=None) -> bool:
    v = merged(variant)
    drives = [frames[i][t] for i in range(N)]
    if v["wire"] == "wired_or":
        return any(drives[i] is True for i in range(N) if active[t][i])
    return bus_high(active[t], drives, v)


# ---------------------------------------------------------------------------
# Finite schedules
# ---------------------------------------------------------------------------

def make_schedule(name: str, N: int, length: int = L):
    """Return `N` rows of `length` Boolean bits for the named schedule."""
    rows = []
    for i in range(N):
        row = []
        for t in range(length):
            if name == "all_high":
                bit = True
            elif name == "all_low":
                bit = False
            elif name == "all_equal_alternating":
                bit = (t % 2 == 0)
            elif name == "alternating_masters":
                bit = ((i + t) % 2 == 0)
            elif name == "dominant_recessive_sweep":
                # Exactly master (t % N) drives dominant-low each cycle.
                bit = not (i == (t % N))
            elif name == "same_prefix_tie":
                # All masters share the first two high bits, then diverge.
                bit = True if t < 2 else (((i + t) % 2) == 0)
            elif name == "pairwise_distinct_index_bits":
                bit = (((i >> t) & 1) == 1)
            elif name == "equal_frame_pattern":
                pattern = [True, False, True, True, False, False]
                bit = pattern[t % len(pattern)]
            else:
                raise ValueError(f"unknown schedule {name}")
            row.append(bool(bit))
        rows.append(row)
    return rows


SCHEDULE_NAMES = [
    "all_high",
    "all_low",
    "all_equal_alternating",
    "alternating_masters",
    "dominant_recessive_sweep",
    "same_prefix_tie",
    "pairwise_distinct_index_bits",
    "equal_frame_pattern",
]


def i2c_frame_demo(length: int = 4):
    """N = 2 low-wire dropout witness: master 0 always false; master 1 true
    at bit 0 then false."""
    return [[False] * length, [True] + [False] * (length - 1)]


def i2c_frame_high_demo(length: int = 4):
    """N = 2 high-wire witness: both true at bit 0; master 0 false from bit 1,
    master 1 true thereafter."""
    master0 = [True] + [False] * (length - 1)
    master1 = [True] * length
    return [master0, master1]


# ---------------------------------------------------------------------------
# Property evaluation on one finite schedule under a (possibly sabotaged) model
# ---------------------------------------------------------------------------

def evaluate_schedule(N: int, frames, length: int = L, variant=None) -> dict[str, bool]:
    v = merged(variant)
    active = active_run(N, frames, length, v)

    def bit(i: int, t: int) -> bool:
        return frames[i][t]

    # One-step transition/dropout recomputation.
    transition_ok = True
    for t in range(length):
        drives = [bit(i, t) for i in range(N)]
        nxt = next_active(active[t], drives, v)
        if nxt != active[t + 1]:
            transition_ok = False

    # Lexicographic-prefix characterization active t i ↔ ∀ j, PrefixLe i j t.
    prefix_iff_ok = True
    for t in range(length + 1):
        codes = prefix_codes(frames, t, v)
        for i in range(N):
            rhs = all(prefix_le(codes, i, j, v) for j in range(N))
            if bool(active[t][i]) != bool(rhs):
                prefix_iff_ok = False

    # Active monotonicity.
    monotone_ok = True
    for s in range(length + 1):
        for t in range(s, length + 1):
            for i in range(N):
                if active[t][i] and not active[s][i]:
                    monotone_ok = False

    # Nonempty survivor (N > 0); for N = 0 the edge is checked separately.
    if N > 0:
        nonempty_ok = all(any(active[t]) for t in range(length + 1))
    else:
        nonempty_ok = True

    # Prefix agreement of simultaneous survivors over all earlier bits.
    agree_ok = True
    for t in range(length + 1):
        for i in range(N):
            for j in range(N):
                if active[t][i] and active[t][j]:
                    for u in range(t):
                        if bit(i, u) != bit(j, u):
                            agree_ok = False

    # Dropout of frames differing at some bounded bit.
    distinct_loses_ok = True
    for i in range(N):
        for j in range(i + 1, N):
            diff = None
            for u in range(length):
                if bit(i, u) != bit(j, u):
                    diff = u
                    break
            if diff is not None:
                if not any(
                    not (active[t][i] and active[t][j])
                    for t in range(diff + 1, length + 1)
                ):
                    distinct_loses_ok = False

    # Unique survivor modulo equal prefixes and equal-prefix co-survival.
    unique_ok = True
    tie_ok = True
    for t in range(length + 1):
        if N == 0:
            continue
        codes = prefix_codes(frames, t, v)
        mn = min(codes)
        mins = [i for i, c in enumerate(codes) if c == mn]
        act = [i for i in range(N) if active[t][i]]
        if len(mins) == 1 and act != mins:
            unique_ok = False
        # If every prefix is equal at t, all masters must co-survive.
        if len(set(codes)) == 1 and act != list(range(N)):
            tie_ok = False

    # Wire correspondence (wire defined for t = 0 .. length - 1).
    wire_iff_ok = True
    survivor_wire_ok = True
    kept_matches_ok = True
    prefix_min_wire_ok = True
    wire_bus_direct_ok = True
    for t in range(length):
        w = wire_high(N, frames, active, t, v)
        drives = [bit(i, t) for i in range(N)]
        # Direct wired-AND definition of the wire; for a wired-OR sabotage this
        # compares against the contract's bus-high value.
        if w != bus_high(active[t], drives, v):
            wire_bus_direct_ok = False
        all_survivors_high = all(
            bit(i, t) for i in range(N) if active[t + 1][i]
        )
        if w != all_survivors_high:
            wire_iff_ok = False
        bh = bus_high(active[t], drives, v)
        for i in range(N):
            if active[t + 1][i]:
                if w != bit(i, t):
                    survivor_wire_ok = False
                if (bit(i, t) is True) != bh:
                    kept_matches_ok = False
        if N > 0:
            next_codes = prefix_codes(frames, t + 1, v)
            mn_next = min(next_codes)
            mins_next = [
                i for i, c in enumerate(next_codes) if c == mn_next
            ]
            if not any(w == bit(i, t) for i in mins_next):
                prefix_min_wire_ok = False

    # Explicit headline instantiation (all four clauses at bounded cycles).
    headline_ok = prefix_iff_ok
    if N > 0:
        headline_ok = headline_ok and nonempty_ok
        headline_ok = headline_ok and prefix_min_wire_ok
    headline_ok = headline_ok and wire_iff_ok

    # Eventual unique survivor for pairwise-distinct frames.
    pairwise_distinct = False
    eventual_ok = True
    if N > 0:
        pairwise_distinct = all(
            frames[i] != frames[j]
            for i in range(N)
            for j in range(i + 1, N)
        )
    if pairwise_distinct:
        T = 0
        for i in range(N):
            for j in range(i + 1, N):
                diff = next(
                    u for u in range(length) if bit(i, u) != bit(j, u)
                )
                T = max(T, diff + 1)
        for t in range(T, length + 1):
            act = [i for i in range(N) if active[t][i]]
            if len(act) != 1:
                eventual_ok = False

    out = {
        "transition_recomputation": transition_ok,
        "active_iff_prefix_le": prefix_iff_ok,
        "active_monotone": monotone_ok,
        "nonempty_active": nonempty_ok,
        "active_agree": agree_ok,
        "distinct_loses": distinct_loses_ok,
        "unique_survivor_modulo_equal_prefix": unique_ok,
        "equal_prefix_tie_co_survival": tie_ok,
        "wire_direct_bus_high": wire_bus_direct_ok,
        "wire_iff_all_survivors_high": wire_iff_ok,
        "kept_matches_wire": kept_matches_ok,
        "wire_eq_survivor": survivor_wire_ok,
        "wire_eq_prefix_min": prefix_min_wire_ok,
        "headline_instantiation": headline_ok,
    }
    if pairwise_distinct:
        out["eventual_unique_survivor"] = eventual_ok
    return out


# ---------------------------------------------------------------------------
# Main checks
# ---------------------------------------------------------------------------

def main() -> int:
    c = Checker("i2c-open-drain-arbitration")
    fixtures: list[tuple[int, list[list[bool]], str, int]] = []

    # (1) Generic schedules for N in {2, 3, 4}.
    for N in (2, 3, 4):
        for name in SCHEDULE_NAMES:
            frames = make_schedule(name, N)
            fixtures.append((N, frames, name, L))
            props = evaluate_schedule(N, frames, L)
            for prop, ok in props.items():
                c.check(ok, f"N={N} schedule={name} {prop}")

    # Explicitly verify that at least one pairwise-distinct schedule actually
    # exercises the eventual unique survivor bound nontrivially.
    for N in (2, 3, 4):
        frames = make_schedule("pairwise_distinct_index_bits", N)
        rows = frames
        pairwise = all(rows[i] != rows[j] for i in range(N) for j in range(i + 1, N))
        c.check(pairwise, f"N={N} pairwise_distinct_index_bits frames are distinct")
        props = evaluate_schedule(N, frames, L)
        c.check(
            props.get("eventual_unique_survivor", False),
            f"N={N} eventual_unique_survivor exercised on distinct frames",
        )

    # Explicit same-prefix tie instance: N = 2 same_prefix_tie has equal first
    # two bits, both masters co-survive, then master 0/1 diverge.
    tie_frames = make_schedule("same_prefix_tie", 2)
    tie_active = active_run(2, tie_frames, L)
    tie_codes_2 = prefix_codes(tie_frames, 2)
    c.equal(tie_codes_2[0], tie_codes_2[1], "same_prefix_tie N=2 equal t=2 prefix codes")
    c.check(
        tie_active[2][0] and tie_active[2][1],
        "same_prefix_tie N=2 both masters co-survive at t=2",
    )
    c.check(
        tie_active[3][0] != tie_active[3][1],
        "same_prefix_tie N=2 masters diverge after the tied prefix",
    )

    # Explicit all-high tie: N = 2 at t = 2 both survive with equal codes.
    high2_frames = make_schedule("all_high", 2)
    high2_active = active_run(2, high2_frames, L)
    high2_codes = prefix_codes(high2_frames, 2)
    c.equal(high2_codes[0], high2_codes[1], "all_high N=2 equal t=2 prefix codes")
    c.check(
        high2_active[2] == (True, True),
        "all_high N=2 both masters active at t=2",
    )

    # (2) Concrete N=2 low-wire dropout witness i2cFrameDemo.
    demo = i2c_frame_demo(4)
    demo_active = active_run(2, demo, 4)
    demo_codes_1 = prefix_codes(demo, 1)
    c.check(
        all(
            demo_active[1][i]
            == all(prefix_le(demo_codes_1, i, j) for j in range(2))
            for i in range(2)
        ),
        "i2cFrameDemo cycle-1 explicit prefix characterization",
    )
    c.check(any(demo_active[1]), "i2cFrameDemo cycle-1 active set nonempty")
    c.check(not demo_active[1][1], "i2cFrameDemo master 1 drops out at cycle 1")
    c.check(demo_active[1][0], "i2cFrameDemo master 0 survives at cycle 1")
    c.check(
        not wire_high(2, demo, demo_active, 0),
        "i2cFrameDemo cycle-0 wire is low",
    )
    # Explicit generic headline and prefix-min wire witness instantiation.
    demo_props = evaluate_schedule(2, demo, 4)
    c.check(
        demo_props["headline_instantiation"],
        "i2cFrameDemo explicit headline instantiation (bounded cycles)",
    )
    c.check(
        demo_props["wire_eq_prefix_min"],
        "i2cFrameDemo explicit prefix-min wire witness",
    )
    # Concrete unique survivor at cycle 1: master 0 is the unique prefix-min.
    c.check(
        demo_codes_1[0] < demo_codes_1[1] and demo_active[1] == (True, False),
        "i2cFrameDemo cycle-1 unique prefix-min survivor is master 0",
    )

    # (3) Concrete N=2 high-wire witness i2cFrameHighDemo.
    high = i2c_frame_high_demo(4)
    high_active = active_run(2, high, 4)
    c.check(wire_high(2, high, high_active, 0), "i2cFrameHighDemo cycle-0 wire is high")
    c.check(
        high_active[1][0] and high_active[1][1],
        "i2cFrameHighDemo both masters survive cycle 1 after all-high bit 0",
    )
    c.check(
        not wire_high(2, high, high_active, 1),
        "i2cFrameHighDemo cycle-1 wire is low",
    )
    c.check(
        not high_active[2][1],
        "i2cFrameHighDemo master 1 drops out at cycle 2",
    )
    c.check(
        high_active[2][0],
        "i2cFrameHighDemo master 0 survives at cycle 2",
    )
    high_props = evaluate_schedule(2, high, 4)
    c.check(
        high_props["headline_instantiation"],
        "i2cFrameHighDemo explicit headline instantiation (bounded cycles)",
    )
    c.check(
        high_props["wire_eq_prefix_min"],
        "i2cFrameHighDemo explicit prefix-min wire witness",
    )

    # (4) Concrete 0 < N nonempty instance and nontrivial cycle prefix-min
    # witness (N = 3, cycle 4).
    n3_frames = make_schedule("all_low", 3)
    n3_active = active_run(3, n3_frames, L)
    c.check(
        0 < 3 and all(any(n3_active[t]) for t in range(L + 1)),
        "N=3 > 0 nonempty survivor at every bounded cycle",
    )
    n3_codes = prefix_codes(n3_frames, 3)
    c.check(
        all(prefix_le(n3_codes, 0, j) for j in range(3))
        and wire_high(3, n3_frames, n3_active, 2)
        == n3_frames[0][2],
        "N=3 concrete prefix-min survivor at cycle t=2 / prefix t+1=3",
    )

    # (5) N = 0 vacuous edge, checked explicitly (not positive evidence).
    zero_active = active_run(0, [], 4)
    c.check(
        all(zero_active[t] == () for t in range(5)),
        "N=0 all active sets are empty tuples",
    )
    c.check(
        all(not any(zero_active[t]) for t in range(5)),
        "N=0 no active master exists (nonempty antecedent 0 < N false)",
    )
    c.check(
        not (0 < 0),
        "N=0 nonempty-survivor hypothesis 0 < N is false (vacuous edge)",
    )
    c.check(
        all(wire_high(0, [], zero_active, t) is True for t in range(4)),
        "N=0 bus high / wire is vacuously true over empty active set",
    )
    zero_frames: list[list[bool]] = []
    c.check(
        all(
            wire_high(0, zero_frames, zero_active, t)
            == all(
                zero_frames[i][t]
                for i in range(0)
                if zero_active[t + 1][i]
            )
            for t in range(4)
        ),
        "N=0 all-survivor wire iff is vacuously true on both sides",
    )
    c.check(
        not any(i for i in range(0)),
        "N=0 no prefix-min witness master exists (existential vacuous/false)",
    )

    # (6) Sabotage detection: each wrong model/order/wire variant MUST fail the
    # claimed property suite on at least one fixture.
    sabotage_cases = [
        (
            "bus_high_inverts_drive_check",
            "mutant_bus_high_inverts_drive_check",
            {"bus": "invert"},
            "wire_iff_all_survivors_high",
        ),
        (
            "next_active_inverts_dominant",
            "mutant_next_active_inverts_dominant",
            {"next": "invert_dominant"},
            "active_iff_prefix_le",
        ),
        (
            "next_active_drops_bus_high",
            "mutant_next_active_drops_bus_high",
            {"next": "drop_bus_high"},
            "nonempty_active",
        ),
        (
            "next_active_drops_active_conjunct",
            "mutant_next_active_drops_active_conjunct",
            {"next": "drop_active"},
            "active_monotone",
        ),
        (
            "active_run_init_false",
            "mutant_active_run_init_false",
            {"init": "all_false"},
            "nonempty_active",
        ),
        (
            "prefix_le_wrong_order_true_below_false",
            "mutant_prefix_le_wrong_order_true_below_false",
            {"prefix_order": "true_below_false"},
            "active_iff_prefix_le",
        ),
        (
            "prefix_le_le_flipped",
            "mutant_prefix_le_le_flipped",
            {"prefix_order": "reversed"},
            "active_iff_prefix_le",
        ),
        (
            "wire_wrong_definition",
            "mutant_wire_wrong_wired_or",
            {"wire": "wired_or"},
            "wire_iff_all_survivors_high",
        ),
    ]
    for label, mutant_name, variant, expected_failed_property in sabotage_cases:
        detected = False
        expected_failed = False
        for N, frames, _name, length in fixtures:
            props = evaluate_schedule(N, frames, length, variant)
            if not all(props.values()):
                detected = True
            if not props.get(expected_failed_property, True):
                expected_failed = True
            if detected and expected_failed:
                break
        # Also check the concrete demos for the mutations where a witness is
        # the contract's direct kill.
        if not (detected and expected_failed):
            for N, frames in ((2, demo), (2, high)):
                props = evaluate_schedule(N, frames, 4, variant)
                if not all(props.values()):
                    detected = True
                if not props.get(expected_failed_property, True):
                    expected_failed = True
        c.check(detected, f"sabotage {label} ({mutant_name}) detected: changes property outcome")
        c.check(
            expected_failed,
            f"sabotage {label} fails targeted claimed property {expected_failed_property}",
        )

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

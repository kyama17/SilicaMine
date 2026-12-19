#!/usr/bin/env python3
"""Independent Verifier cross-check for `async-four-phase-handshake` (issue #125).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  Standard library only, no
Lean import.

Model (all Boolean, exact):
    state  = (req, ack, data, rxData)
    events = setData False, setData True, raiseReq, capture, lowerReq, lowerAck
    HsStep guards:
      setData b : req = False and ack = False -> data := b
      raiseReq  : req = False and ack = False -> req := True
      capture   : req = True  and ack = False -> ack := True, rxData := data
      lowerReq  : req = True  and ack = True  -> req := False
      lowerAck  : req = False and ack = True  -> ack := False
    hsInit = (False, False, False, False)
    HsInv s := s.ack = True -> s.rxData = s.data
    HsPhase: (F,F)->0, (T,F)->1, (T,T)->2, (F,T)->3
    HsPhaseStep: setData 0->0, raiseReq 0->1, capture 1->2,
                 lowerReq 2->3, lowerAck 3->0
    HsActiveTrace: every step source satisfies req = True or ack = True
    HsWeakStep/HsWeakTrace: identical to HsStep/HsTrace except setData is
                            unguarded.

The script enumerates all 16 states x 6 concrete events, BFS/DFS-reaches the
state graph from hsInit (exactly 12 reachable = 12 HsInv states; the 4 bad
`ack = True and rxData != data` states are unreachable), enumerates all finite
traces up to length 6 for invariant/active/phase checks, checks trace append
closure, determinism, setData guard rejection, phase/event correspondence,
active-trace payload stability, concrete witness traces (all 12 reachable
states, 5-event complete transaction, non-empty ack=True endpoint, empty
trace), and the explicit weakened-setData counterexample.  Sabotage variants
(guard removals/weakening, capture assignment inversion/guard omission,
nondeterministic second capture target, lowering guard swap, phase order swap,
bad init/reachability, weakened invariant, mutated witness endpoint) MUST fail
the claimed property suite and be detected.

Final line: Checker.finish() -> {"task_id": "async-four-phase-handshake",
"checks": ..., "failures": [], "pass": true}.
"""

from __future__ import annotations

import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

MAX_TRACE_LEN = 6
APPEND_PREFIX_LEN = 2
APPEND_SUFFIX_LEN = 2

EVENTS = [
    "setData:false",
    "setData:true",
    "raiseReq",
    "capture",
    "lowerReq",
    "lowerAck",
]

DEFAULT_VARIANT = {
    "setdata": "correct",   # correct | removed | req_only
    "capture": "correct",   # correct | invert_assign | omit_ack_guard | two_targets
    "lower": "correct",     # correct | swap
    "phase": "correct",     # correct | swap23
    "inv": "correct",       # correct | weakened
    "init": "correct",      # correct | bad
    "witness": "correct",   # correct | endpoint_mutated
}


def merged(variant: dict | None) -> dict:
    out = dict(DEFAULT_VARIANT)
    if variant:
        out.update(variant)
    return out


# ---------------------------------------------------------------------------
# Contract model, re-implemented from the frozen definitions
# ---------------------------------------------------------------------------

def all_states() -> list[tuple[bool, bool, bool, bool]]:
    return [
        (req, ack, data, rx)
        for req in (False, True)
        for ack in (False, True)
        for data in (False, True)
        for rx in (False, True)
    ]


def init_state(variant: dict | None = None) -> tuple[bool, bool, bool, bool]:
    v = merged(variant)
    if v["init"] == "bad":
        return (True, True, True, False)
    return (False, False, False, False)


def is_inv(s: tuple[bool, bool, bool, bool], variant: dict | None = None) -> bool:
    v = merged(variant)
    if v["inv"] == "weakened":
        return True
    req, ack, data, rx = s
    return (not ack) or (rx == data)


def phase(s: tuple[bool, bool, bool, bool], variant: dict | None = None) -> int:
    v = merged(variant)
    req, ack, _data, _rx = s
    if v["phase"] == "swap23":
        if req:
            return 3 if ack else 1
        return 2 if ack else 0
    if req:
        return 2 if ack else 1
    return 3 if ack else 0


def phase_step(event: str, p: int, q: int) -> bool:
    if event.startswith("setData"):
        return p == 0 and q == 0
    if event == "raiseReq":
        return p == 0 and q == 1
    if event == "capture":
        return p == 1 and q == 2
    if event == "lowerReq":
        return p == 2 and q == 3
    if event == "lowerAck":
        return p == 3 and q == 0
    raise ValueError(event)


def phase_class_ok(event: str, p: int) -> bool:
    if p == 0:
        return event.startswith("setData") or event == "raiseReq"
    if p == 1:
        return event == "capture"
    if p == 2:
        return event == "lowerReq"
    if p == 3:
        return event == "lowerAck"
    return False


def step_targets(
    s: tuple[bool, bool, bool, bool],
    event: str,
    variant: dict | None = None,
) -> tuple[tuple[bool, bool, bool, bool], ...]:
    """Return all enabled targets for one concrete state and event."""
    v = merged(variant)
    req, ack, data, rx = s
    if event.startswith("setData"):
        b = event.split(":")[1] == "true"
        mode = v["setdata"]
        if mode == "correct":
            enabled = (not req) and (not ack)
        elif mode == "removed":
            enabled = True
        elif mode == "req_only":
            enabled = not req
        else:
            raise ValueError(mode)
        return ((req, ack, b, rx),) if enabled else ()
    if event == "raiseReq":
        if (not req) and (not ack):
            return ((True, ack, data, rx),)
        return ()
    if event == "capture":
        cmode = v["capture"]
        if cmode == "omit_ack_guard":
            enabled = req
        else:
            enabled = req and (not ack)
        if not enabled:
            return ()
        normal = (req, True, data, data)
        flipped = (req, True, data, not data)
        if cmode == "invert_assign":
            return (flipped,)
        if cmode == "two_targets":
            return (normal, flipped)
        return (normal,)
    if event == "lowerReq":
        lmode = v["lower"]
        if lmode == "swap":
            enabled = (not req) and ack
        else:
            enabled = req and ack
        return ((False, ack, data, rx),) if enabled else ()
    if event == "lowerAck":
        lmode = v["lower"]
        if lmode == "swap":
            enabled = req and ack
        else:
            enabled = (not req) and ack
        return ((req, False, data, rx),) if enabled else ()
    raise ValueError(event)


def weak_targets(
    s: tuple[bool, bool, bool, bool],
    event: str,
) -> tuple[tuple[bool, bool, bool, bool], ...]:
    """Frozen HsWeakStep: identical to HsStep except unguarded setData."""
    req, ack, data, rx = s
    if event.startswith("setData"):
        b = event.split(":")[1] == "true"
        return ((req, ack, b, rx),)
    return step_targets(s, event, DEFAULT_VARIANT)


def outcomes(
    start: tuple[bool, bool, bool, bool],
    events,
    step_fun,
) -> set[tuple[bool, bool, bool, bool]]:
    states = {start}
    for event in events:
        nxt: set[tuple[bool, bool, bool, bool]] = set()
        for s in states:
            nxt.update(step_fun(s, event))
        states = nxt
        if not states:
            break
    return states


def step_fun_for(variant: dict | None):
    v = merged(variant)
    return lambda s, event: step_targets(s, event, v)


def reached_states(
    start: tuple[bool, bool, bool, bool],
    variant: dict | None = None,
) -> set[tuple[bool, bool, bool, bool]]:
    sf = step_fun_for(variant)
    seen = {start}
    frontier = [start]
    while frontier:
        cur = frontier.pop()
        for event in EVENTS:
            for t in sf(cur, event):
                if t not in seen:
                    seen.add(t)
                    frontier.append(t)
    return seen


def all_traces(
    start: tuple[bool, bool, bool, bool],
    max_len: int,
    variant: dict | None = None,
    active_only: bool = False,
) -> list[tuple[tuple[str, ...], tuple[tuple[bool, bool, bool, bool], ...], tuple[bool, bool, bool, bool]]]:
    """Enumerate all valid traces from start up to max_len.

    Each record is (events, path_states, end_state), where `path_states`
    starts with `start` and records the state after every step.  With
    `active_only`, extension is permitted only when the current step source
    satisfies req = True or ack = True.
    """
    sf = step_fun_for(variant)
    records = [((), (start,), start)]
    frontier = [((), (start,), start)]
    for _ in range(max_len):
        new = []
        for evs, path, st in frontier:
            if active_only and not (st[0] or st[1]):
                continue
            for event in EVENTS:
                for t in sorted(sf(st, event)):
                    new.append((evs + (event,), path + (t,), t))
        records.extend(new)
        frontier = new
    return records


# ---------------------------------------------------------------------------
# Concrete contract witnesses
# ---------------------------------------------------------------------------

TWELVE_WITNESSES = [
    ("init", (), (False, False, False, False)),
    ("setData true", ("setData:true",), (False, False, True, False)),
    ("raiseReq", ("raiseReq",), (True, False, False, False)),
    ("setData true; raiseReq", ("setData:true", "raiseReq"), (True, False, True, False)),
    ("capture true", ("setData:true", "raiseReq", "capture"), (True, True, True, True)),
    ("capture false", ("raiseReq", "capture"), (True, True, False, False)),
    ("lowerReq false", ("raiseReq", "capture", "lowerReq"), (False, True, False, False)),
    (
        "lowerReq true",
        ("setData:true", "raiseReq", "capture", "lowerReq"),
        (False, True, True, True),
    ),
    (
        "complete transaction",
        ("setData:true", "raiseReq", "capture", "lowerReq", "lowerAck"),
        (False, False, True, True),
    ),
    (
        "setData false after delivery",
        (
            "setData:true",
            "raiseReq",
            "capture",
            "lowerReq",
            "lowerAck",
            "setData:false",
        ),
        (False, False, False, True),
    ),
    (
        "pending false payload captured true",
        (
            "setData:true",
            "raiseReq",
            "capture",
            "lowerReq",
            "lowerAck",
            "setData:false",
            "raiseReq",
        ),
        (True, False, False, True),
    ),
    (
        "pending true payload captured true",
        (
            "setData:true",
            "raiseReq",
            "capture",
            "lowerReq",
            "lowerAck",
            "raiseReq",
        ),
        (True, False, True, True),
    ),
]

COMPLETE_TRANSACTION = (
    ("setData:true", "raiseReq", "capture", "lowerReq", "lowerAck"),
    (False, False, True, True),
)

ENDPOINT_TRACE = ("setData:true", "raiseReq", "capture")


def witness_endpoint(variant: dict | None = None) -> tuple[bool, bool, bool, bool]:
    v = merged(variant)
    if v["witness"] == "endpoint_mutated":
        return (True, True, True, False)
    return (True, True, True, True)


BAD_STATES = [
    s for s in all_states() if s[1] is True and s[3] != s[2]
]


# ---------------------------------------------------------------------------
# Property suite on one (possibly sabotaged) model
# ---------------------------------------------------------------------------

def evaluate(variant: dict | None = None) -> dict[str, bool]:
    v = merged(variant)
    sf = step_fun_for(v)
    init = init_state(v)
    states = all_states()

    # 1. Census: 16 states and 6 concrete events.
    census_ok = len(states) == 16 and len(set(states)) == 16 and len(EVENTS) == 6

    # 2. One-step invariant preservation over all invariant states.
    inv_one_step_ok = True
    for s in states:
        if is_inv(s, v):
            for event in EVENTS:
                for t in sf(s, event):
                    if not is_inv(t, v):
                        inv_one_step_ok = False

    # 3. Every finite trace from init up to length MAX_TRACE_LEN preserves inv.
    traces = all_traces(init, MAX_TRACE_LEN, v)
    short_trace_inv_ok = all(is_inv(end, v) for _evs, _path, end in traces)

    # 4. BFS reachable set equals invariant states, exactly 12 states.
    reach = reached_states(init, v)
    inv_states = {s for s in states if is_inv(s, v)}
    reach_eq_inv_ok = (
        len(reach) == 12
        and reach == inv_states
        and len(inv_states) == 12
    )

    # 5. The four contract bad states (ack=True, rxData != data) unreachable.
    bad_unreachable_ok = (
        len(BAD_STATES) == 4
        and all(s not in reach for s in BAD_STATES)
    )

    # 6. Explicit constructive traces reach all 12 states.
    twelve_ok = True
    for _label, events, target in TWELVE_WITNESSES:
        if target not in outcomes(init, events, sf):
            twelve_ok = False

    # 7. Determinism for every (state, event): at most one target.
    determinism_ok = True
    for s in states:
        for event in EVENTS:
            if len(sf(s, event)) > 1:
                determinism_ok = False

    # 8. setData guard rejection: enabled iff req=False and ack=False; in
    # particular no setData from any req=True or ack=True state.
    setdata_guard_ok = True
    for s in states:
        for event in ("setData:false", "setData:true"):
            ts = sf(s, event)
            if s[0] or s[1]:
                if ts:
                    setdata_guard_ok = False
            else:
                if not ts:
                    setdata_guard_ok = False
    for s in states:
        if s[0] is True and sf(s, "setData:true"):
            setdata_guard_ok = False
        if s[1] is True and sf(s, "setData:false"):
            setdata_guard_ok = False

    # 9. Phase mapping and event-class correspondence for every enabled step.
    phase_correspondence_ok = True
    for s in states:
        p = phase(s, v)
        for event in EVENTS:
            for t in sf(s, event):
                q = phase(t, v)
                if not phase_step(event, p, q):
                    phase_correspondence_ok = False
                if not phase_class_ok(event, p):
                    phase_correspondence_ok = False

    # 10. Active-trace payload stability: one-step + all active traces from
    # all states up to MAX_TRACE_LEN preserve `data`.
    active_ok = True
    for s in states:
        for event in EVENTS:
            for t in sf(s, event):
                if (s[0] or s[1]) and t[2] != s[2]:
                    active_ok = False
    for s in states:
        for _evs, path, end in all_traces(s, MAX_TRACE_LEN, v, active_only=True):
            if end[2] != s[2]:
                active_ok = False
            for src, dst in zip(path, path[1:]):
                if (src[0] or src[1]) and dst[2] != src[2]:
                    active_ok = False

    # 11. Trace append closure over all states and short prefixes/suffixes.
    append_ok = True
    for s in states:
        pre = all_traces(s, APPEND_PREFIX_LEN, v)
        for evs1, _path1, mid in pre:
            post = all_traces(mid, APPEND_SUFFIX_LEN, v)
            for evs2, _path2, end in post:
                if end not in outcomes(s, evs1 + evs2, sf):
                    append_ok = False

    # 12. Empty-trace / quiescent edge.
    empty_ok = (
        outcomes(init, (), sf) == {init}
        and init[0] is False
        and init[1] is False
        and is_inv(init, v)
    )

    # 13. Complete 5-event transaction witness ending quiescent with payload
    # true and rxData true.
    ct_events, ct_target = COMPLETE_TRANSACTION
    ct_outs = outcomes(init, ct_events, sf)
    complete_tx_ok = (
        ct_target in ct_outs
        and ct_target[0] is False
        and ct_target[1] is False
        and ct_target[2] is True
        and ct_target[3] is True
    )

    # 14. Non-empty concrete ack=True endpoint witness (non-vacuous equality).
    ep = witness_endpoint(v)
    ep_outs = outcomes(init, ENDPOINT_TRACE, sf)
    endpoint_ok = (
        len(ENDPOINT_TRACE) > 0
        and ep in ep_outs
        and ep[1] is True
        and ep[2] is True
        and ep[3] is True
        and ep[3] == ep[2]
        and is_inv(ep, v)
    )

    # 15. Weakened relation counterexample: only setData guard is removed;
    # [raiseReq, capture, setData true] reaches ack=True, rxData != data.
    weak_events = ("raiseReq", "capture", "setData:true")
    weak_target = (True, True, True, False)
    weak_outs = outcomes(init, weak_events, weak_targets)
    weak_counterexample_ok = (
        weak_target in weak_outs
        and weak_target[1] is True
        and weak_target[3] != weak_target[2]
        and not is_inv(weak_target, DEFAULT_VARIANT)
    )
    # The weakened relation matches HsStep on all non-setData events and
    # enables setData even from active states.
    weak_relation_ok = True
    for s in states:
        for event in EVENTS:
            if not event.startswith("setData"):
                if weak_targets(s, event) != step_targets(s, event, DEFAULT_VARIANT):
                    weak_relation_ok = False
        if not weak_targets(s, "setData:true"):
            weak_relation_ok = False

    return {
        "census_16_states_6_events": census_ok,
        "invariant_one_step_preservation": inv_one_step_ok,
        "trace_invariant_short_interleavings": short_trace_inv_ok,
        "exact_reachability_12": reach_eq_inv_ok,
        "bad_states_unreachable": bad_unreachable_ok,
        "twelve_explicit_witnesses": twelve_ok,
        "determinism": determinism_ok,
        "setdata_guard_rejection": setdata_guard_ok,
        "phase_correspondence": phase_correspondence_ok,
        "active_trace_data_stability": active_ok,
        "trace_append_closure": append_ok,
        "empty_trace_edge": empty_ok,
        "complete_transaction_witness": complete_tx_ok,
        "ack_endpoint_witness": endpoint_ok,
        "weakened_counterexample": weak_counterexample_ok,
        "weak_relation_only_setdata_guard": weak_relation_ok,
    }


# ---------------------------------------------------------------------------
# Main checks
# ---------------------------------------------------------------------------

def main() -> int:
    c = Checker("async-four-phase-handshake")

    # Enumerate all 16 states and 6 concrete events exactly.
    states = all_states()
    c.equal(len(states), 16, "16 Boolean states enumerated")
    c.equal(len(set(states)), 16, "16 states distinct")
    c.equal(len(EVENTS), 6, "6 concrete events enumerated")
    c.equal(
        init_state(),
        (False, False, False, False),
        "hsInit is quiescent (false,false,false,false)",
    )

    # Baseline contract model property suite: every property holds.
    base = evaluate()
    for name, ok in base.items():
        c.check(ok, f"baseline {name}")

    # Directed state/event census: exact guards for every (state, event).
    c.check(
        all(
            bool(step_targets(s, e)[0] if step_targets(s, e) else None)
            is ((not s[0]) and (not s[1]))
            for s in states
            for e in ("setData:false", "setData:true")
        ),
        "setData enabled iff quiescent for all 16 states",
    )
    c.check(
        all(
            (bool(step_targets(s, "raiseReq")) == ((not s[0]) and (not s[1])))
            for s in states
        ),
        "raiseReq enabled iff quiescent",
    )
    c.check(
        all(
            (bool(step_targets(s, "capture")) == (s[0] and (not s[1])))
            for s in states
        ),
        "capture enabled iff req=True and ack=False",
    )
    c.check(
        all(
            (bool(step_targets(s, "lowerReq")) == (s[0] and s[1]))
            for s in states
        ),
        "lowerReq enabled iff req=True and ack=True",
    )
    c.check(
        all(
            (bool(step_targets(s, "lowerAck")) == ((not s[0]) and s[1]))
            for s in states
        ),
        "lowerAck enabled iff req=False and ack=True",
    )

    # BFS reachable set: exactly 12 states equal to invariant states; 4 bad
    # states unreachable.
    reach = reached_states(init_state())
    c.equal(len(reach), 12, "BFS reachable state count is exactly 12")
    c.equal(
        reach,
        {s for s in states if is_inv(s)},
        "reachable states equal HsInv states",
    )
    c.equal(len(BAD_STATES), 4, "exactly 4 bad states ack=true and rxData!=data")
    for bad in BAD_STATES:
        c.check(bad not in reach, f"bad state {bad} unreachable")

    # Explicit 12 reachable state witnesses plus non-vacuous ack=True endpoint
    # and complete 5-event transaction.
    c.equal(len(TWELVE_WITNESSES), 12, "12 explicit reachable state witnesses")
    c.equal(len({t for _lab, _ev, t in TWELVE_WITNESSES}), 12, "12 witness targets distinct")
    c.equal(
        {t for _lab, _ev, t in TWELVE_WITNESSES},
        reach,
        "12 explicit witnesses cover exactly all reachable states",
    )
    for label, events, target in TWELVE_WITNESSES:
        c.check(target in outcomes(init_state(), events, step_fun_for(None)),
                f"explicit witness {label} reaches {target}")
    c.check(
        (False, False, True, True) in outcomes(
            init_state(), COMPLETE_TRANSACTION[0], step_fun_for(None)
        ),
        "complete 5-event transaction reaches (false,false,true,true)",
    )
    c.check(
        len(ENDPOINT_TRACE) == 3
        and (True, True, True, True) in outcomes(
            init_state(), ENDPOINT_TRACE, step_fun_for(None)
        ),
        "ack=true endpoint [setData true, raiseReq, capture] reaches (true,true,true,true)",
    )
    endpoint_state = (True, True, True, True)
    c.check(
        endpoint_state[1] is True
        and endpoint_state[2] is True
        and endpoint_state[3] is True
        and endpoint_state[3] == endpoint_state[2],
        "endpoint HsInv antecedent inhabited and equality non-vacuous (rxData=data=true)",
    )

    # Explicit weakened counterexample (only setData guard removed).
    weak_target = (True, True, True, False)
    c.check(
        weak_target in outcomes(
            (False, False, False, False),
            ("raiseReq", "capture", "setData:true"),
            weak_targets,
        ),
        "weakened trace reaches (true,true,true,false)",
    )
    c.check(
        weak_target[1] is True and weak_target[3] != weak_target[2],
        "weakened counterexample violates capture safety",
    )

    # Headline clause extraction / instantiation on concrete model values.
    c.check(
        base["trace_invariant_short_interleavings"]
        and base["exact_reachability_12"]
        and base["phase_correspondence"]
        and base["determinism"]
        and base["active_trace_data_stability"]
        and base["trace_append_closure"]
        and base["weakened_counterexample"]
        and base["ack_endpoint_witness"],
        "all eight headline conjunct clauses hold on baseline model",
    )

    # Sabotage detection: each deliberately broken model/claim MUST fail the
    # property suite and the targeted contract property.
    sabotage_cases = [
        (
            "setData_guard_removed",
            {"setdata": "removed"},
            "setdata_guard_rejection",
        ),
        (
            "setData_guard_req_only",
            {"setdata": "req_only"},
            "phase_correspondence",
        ),
        (
            "capture_assignment_inverted",
            {"capture": "invert_assign"},
            "ack_endpoint_witness",
        ),
        (
            "capture_ack_guard_missing",
            {"capture": "omit_ack_guard"},
            "phase_correspondence",
        ),
        (
            "lowerReq_lowerAck_guard_swap",
            {"lower": "swap"},
            "phase_correspondence",
        ),
        (
            "phase_order_swapped",
            {"phase": "swap23"},
            "phase_correspondence",
        ),
        (
            "determinism_two_capture_targets",
            {"capture": "two_targets"},
            "determinism",
        ),
        (
            "reachability_init_bad",
            {"init": "bad"},
            "exact_reachability_12",
        ),
        (
            "invariant_weakened",
            {"inv": "weakened"},
            "exact_reachability_12",
        ),
        (
            "witness_endpoint_mutated",
            {"witness": "endpoint_mutated"},
            "ack_endpoint_witness",
        ),
    ]
    for label, variant, expected_failed_property in sabotage_cases:
        props = evaluate(variant)
        c.check(
            not all(props.values()),
            f"sabotage {label} detected: changes property suite outcome",
        )
        c.check(
            not props.get(expected_failed_property, True),
            f"sabotage {label} fails targeted property {expected_failed_property}",
        )

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

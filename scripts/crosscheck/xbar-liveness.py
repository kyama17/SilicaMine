#!/usr/bin/env python3
"""Independent Verifier cross-check for `xbar-liveness` (issue #147).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  Standard library only, no
Lean import.

Independent exact model (Boolean/Nat, transaction-level single-slave crossbar):

    scan_from(n, req, p, k): if k = 0 then None; else let i = p mod n;
        if req(i) then Some i else scan_from(n, req, p+1, k-1)
    find_grant(n, p, req) = scan_from(n, req, p, n)
    state = {busy, owner, ownerReq, ptr, resp, respOwner}
    xbar_init = idle zero state
    xbar_step(N, s, inp):
      busy:
        slaveResp true  -> busy := false, resp := true, respOwner := s.owner
        slaveResp false -> resp := false (owner/pointer locked)
      idle:
        findGrant(N, s.ptr, inp.req):
          some j -> busy := true, owner := j, ownerReq := inp.req(j),
                    ptr := (j + 1) % N, resp := false, respOwner := j
          none   -> resp := false (owner/pointer unchanged)
    mresp(s, i) = s.resp and (i == s.respOwner)
    xbar_run(N, stream, t) = apply stream[0..t-1] from xbar_init

The script checks:
  * the concrete N = 2 fair witness stream (all requests true, slaveResp on
    odd cycles): fairness, busy cycle 1, master 0 served at cycle 2 and
    master 1 served at cycle 4;
  * arbitrary start time t0: persistent requests from t0 onward
    (XbarPersistentReq inp i t0), including streams requesting only from a
    positive t0 onward, with no service before t0 and eventual mresp at
    some t >= t0 under fair slaves;
  * the constant-false unfair stream: busy at cycle 1, no slaveResp ever,
    not fair, master 0 never served;
  * fair-slave periodic schedules (alternating, period 3, long period 7) and
    single-persistent-master schedules for N in {1, 2, 3, 4}, verifying
    that every persistent in-range master eventually receives mresp at some
    t >= t0 and that every busy cycle eventually responds;
  * the N = 0 excluded boundary and the no-request idle edge;
  * sabotage variants (busy ignores slaveResp, wrong response owner, pointer
    not advanced, fairness always true, witness wrong parity, delayed
    request ignores t0 / persists before t0) that must fail the claimed
    property suite and be detected.

Final line: Checker.finish() -> {"task_id": "xbar-liveness", "checks": ...,
"failures": [], "pass": true}.
"""

from __future__ import annotations

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

SABOTAGES = (
    "busy_ignores_slaveResp",
    "wrong_respOwner",
    "ptr_not_advanced",
    "fairness_always_true",
    "witness_wrong_parity",
    "ignore_t0_persistence",
)
STEP_SABOTAGES = {
    "busy_ignores_slaveResp",
    "wrong_respOwner",
    "ptr_not_advanced",
}


# ---------------------------------------------------------------------------
# Independent model, transcribed from the contract (not from Lean)
# ---------------------------------------------------------------------------

def scan_from(n: int, req: frozenset[int], p: int, k: int):
    """Cyclic scan of k positions starting at p modulo n (frozen scanFrom)."""
    if k == 0:
        return None
    idx = p % n if n > 0 else p
    if idx in req:
        return idx
    return scan_from(n, req, p + 1, k - 1)


def find_grant(n: int, p: int, req: frozenset[int]):
    """Combinational round-robin grant: scan n positions from p."""
    return scan_from(n, req, p, n)


def xbar_init() -> dict:
    return {
        "busy": False,
        "owner": 0,
        "ownerReq": False,
        "ptr": 0,
        "resp": False,
        "respOwner": 0,
    }


def xbar_step(n: int, s: dict, inp: tuple[frozenset[int], bool],
              variant: str | None = None) -> dict:
    req, slave_resp = inp
    step_variant = variant if variant in STEP_SABOTAGES else None
    if s["busy"]:
        if step_variant == "busy_ignores_slaveResp":
            # Bug: keeps busy and never presents a response.
            return {**s, "resp": False}
        if slave_resp:
            owner = (s["owner"] + 1) % n if n > 0 else s["owner"]
            resp_owner = owner if step_variant == "wrong_respOwner" else s["owner"]
            return {**s, "busy": False, "resp": True, "respOwner": resp_owner}
        return {**s, "resp": False}
    j = find_grant(n, s["ptr"], req)
    if j is None:
        return {**s, "resp": False}
    ptr_next = s["ptr"] if step_variant == "ptr_not_advanced" else (j + 1) % n
    return {
        "busy": True,
        "owner": j,
        "ownerReq": j in req,
        "ptr": ptr_next,
        "resp": False,
        "respOwner": j,
    }


def mresp(s: dict, i: int) -> bool:
    return bool(s["resp"]) and i == s["respOwner"]


def run_states(n: int, inp_fn, horizon: int,
               variant: str | None = None) -> list[dict]:
    """States at t = 0, 1, ..., horizon."""
    states = [xbar_init()]
    for t in range(horizon):
        req, slave_resp = inp_fn(t)
        states.append(xbar_step(n, states[-1], (req, slave_resp), variant))
    return states


def run_state(n: int, inp_fn, t: int, variant: str | None = None) -> dict:
    return run_states(n, inp_fn, t, variant)[t]


# ---------------------------------------------------------------------------
# Contract witness/edge input streams
# ---------------------------------------------------------------------------

def witness_input(t: int, wrong_parity: bool = False) -> tuple[frozenset[int], bool]:
    """N = 2 witness stream: all requests true, slaveResp on odd cycles."""
    parity = (t % 2 == 0) if wrong_parity else (t % 2 == 1)
    return (frozenset({0, 1}), parity)


def unfair_input(t: int) -> tuple[frozenset[int], bool]:
    """Unfair stream: all requests true, slaveResp always false."""
    return (frozenset({0, 1}), False)


def no_req_input(t: int) -> tuple[frozenset[int], bool]:
    """No-request idle stream with an alternating slaveResp."""
    return (frozenset(), t % 2 == 1)


def periodic_input(n: int, period: int, offset: int, masters: set[int]):
    req = frozenset(masters)

    def inp(t: int) -> tuple[frozenset[int], bool]:
        return (req, (t - offset) % period == 0)

    return inp


def delayed_input(n: int, t0_start: int, period: int, offset: int,
                  masters: set[int], variant: str | None = None):
    """Requests appear only from t0_start onward (empty before it).

    If the sabotage `ignore_t0_persistence` is active, the requests are
    instead asserted from cycle 0, violating the intended t0 semantics.
    """
    req = frozenset(masters)
    effective_t0 = 0 if variant == "ignore_t0_persistence" else t0_start

    def inp(t: int) -> tuple[frozenset[int], bool]:
        return (req if t >= effective_t0 else frozenset(),
                (t - offset) % period == 0)

    return inp


def persistent_from(inp_fn, i: int, t0: int, horizon: int = 32) -> bool:
    """Check `XbarPersistentReq inp i t0` over [t0, horizon)."""
    return all(i in inp_fn(t)[0] for t in range(t0, horizon))


def is_fair(n: int, inp_fn, variant: str | None = None,
            horizon: int = 48, search: int = 64) -> bool:
    """XbarFairSlave evaluation over a stream, with optional sabotage."""
    if variant == "fairness_always_true":
        return True
    states = run_states(n, inp_fn, horizon, variant)
    for t in range(horizon + 1):
        if states[t]["busy"]:
            found = any(inp_fn(u)[1] for u in range(t, t + search + 1))
            if not found:
                return False
    return True


# ---------------------------------------------------------------------------
# Claimed property suite
# ---------------------------------------------------------------------------

def evaluate_properties(variant: str | None = None) -> tuple[int, list[str]]:
    checks = 0
    failures: list[str] = []

    def check(ok: bool, label: str) -> None:
        nonlocal checks
        checks += 1
        if not ok and len(failures) < 30:
            failures.append(label)

    wrong_parity = variant == "witness_wrong_parity"

    def w_fn(t: int):
        return witness_input(t, wrong_parity=wrong_parity)

    # --- Concrete N = 2 fair witness ---
    w_states = run_states(2, w_fn, 16, variant)
    check(w_fn(1)[1] is True, "witness cycle1 slaveResp true")
    check(w_fn(2)[1] is False, "witness cycle2 slaveResp false")
    check(w_states[1]["busy"] is True, "witness cycle1 busy true")
    check(w_states[1]["owner"] == 0, "witness cycle1 owner 0")
    check(w_states[2]["busy"] is False, "witness cycle2 busy false")
    check(w_states[2]["resp"] is True, "witness cycle2 resp true")
    check(w_states[2]["respOwner"] == 0, "witness cycle2 respOwner 0")
    check(mresp(w_states[2], 0), "witness cycle2 mresp 0 true")
    check(not mresp(w_states[2], 1), "witness cycle2 mresp 1 false")
    check(w_states[4]["resp"] is True, "witness cycle4 resp true")
    check(w_states[4]["respOwner"] == 1, "witness cycle4 respOwner 1")
    check(mresp(w_states[4], 1), "witness cycle4 mresp 1 true")
    check(not mresp(w_states[4], 0), "witness cycle4 mresp 0 false")
    check(is_fair(2, w_fn, variant), "N=2 fair witness satisfies XbarFairSlave")

    # --- Arbitrary start time t0 on the concrete N = 2 fair witness ---
    for t0 in (0, 1, 3, 5, 7):
        for i in (0, 1):
            check(persistent_from(w_fn, i, t0),
                  f"witness persistent master {i} from t0={t0}")
            check(any(mresp(w_states[t], i)
                      for t in range(t0, len(w_states))),
                  f"witness service master {i} at some t>={t0}")

    # --- Concrete N = 2 unfair witness ---
    u_states = run_states(2, unfair_input, 24, variant)
    check(unfair_input(0)[1] is False, "unfair slaveResp false")
    check(u_states[1]["busy"] is True, "unfair busy at cycle 1")
    check(not is_fair(2, unfair_input, variant),
          "unfair stream does not satisfy XbarFairSlave")
    check(all(unfair_input(u)[1] is False for u in range(32)),
          "unfair has no future slaveResp")
    for t in range(25):
        check(not mresp(u_states[t], 0), f"unfair mresp 0 false at t={t}")
        check(u_states[t]["resp"] is False, f"unfair resp false at t={t}")

    # --- Fair schedules and persistent service for N in {1, 2, 3, 4} ---
    for n in (1, 2, 3, 4):
        all_masters = list(range(n))
        schedules = [
            ("all_alt", periodic_input(n, 2, 1, set(all_masters)),
             set(all_masters), 4 * n + 12),
            ("all_p3", periodic_input(n, 3, 2, set(all_masters)),
             set(all_masters), 8 * n + 20),
            ("all_p7", periodic_input(n, 7, 6, set(all_masters)),
             set(all_masters), 20 * n + 40),
        ]
        for i in all_masters:
            schedules.append(
                (f"single_{i}_alt", periodic_input(n, 2, 1, {i}), {i},
                 4 * n + 12)
            )
        for name, inp_fn, targets, horizon in schedules:
            tag = f"N={n} {name}"
            check(is_fair(n, inp_fn, variant, horizon=horizon),
                  f"{tag} fair slave stream")
            states = run_states(n, inp_fn, horizon + 10, variant)
            # Every persistent in-range master is eventually served at some
            # cycle t >= t0 for arbitrary start times t0.
            for i in sorted(targets):
                check(i in inp_fn(0)[0] and all(i in inp_fn(t)[0]
                      for t in range(min(horizon, 10))),
                      f"{tag} persistent request master {i}")
                served = any(mresp(states[t], i)
                             for t in range(len(states)))
                check(served, f"{tag} eventual mresp for master {i}")
                for t0 in (0, 1, 5):
                    check(persistent_from(inp_fn, i, t0),
                          f"{tag} persistent master {i} from t0={t0}")
                    check(any(mresp(states[t], i)
                              for t in range(t0, len(states))),
                          f"{tag} eventual mresp for master {i} at t>={t0}")
            # Busy transactions eventually respond within the finite window.
            busy_seen = False
            for t in range(horizon + 1):
                if states[t]["busy"]:
                    busy_seen = True
                    check(any(states[u]["resp"]
                              for u in range(t + 1, len(states))),
                          f"{tag} busy response from t={t}")
            if n > 0:
                check(busy_seen, f"{tag} has a non-empty busy period")
        # Concrete first service cycles for the alternating all-request
        # schedule: master i is served at t = 2 * (i + 1).
        alt_inp = periodic_input(n, 2, 1, set(all_masters))
        alt_states = run_states(n, alt_inp, 2 * n + 2, variant)
        for i in all_masters:
            t = 2 * (i + 1)
            check(mresp(alt_states[t], i),
                  f"N={n} alternating master {i} served at t={t}")

        # Requests that only appear from a positive start time t0 onward:
        # not persistent before t0, idle before t0, persistent from t0 and
        # every in-range master is eventually served at some t >= t0.
        for t0 in (1, 3, 5):
            for name, masters in (
                ("delayed_all", all_masters),
                ("delayed_single", [all_masters[0]]),
            ):
                d_inp = delayed_input(n, t0, 2, 1, set(masters), variant)
                d_horizon = 2 * t0 + 6 * n + 12
                d_states = run_states(n, d_inp, d_horizon, variant)
                tag = f"N={n} {name} t0={t0}"
                check(is_fair(n, d_inp, variant, horizon=d_horizon),
                      f"{tag} fair")
                for i in masters:
                    check(not persistent_from(d_inp, i, 0, horizon=t0),
                          f"{tag} not persistent before t0 for master {i}")
                    check(persistent_from(d_inp, i, t0, horizon=d_horizon),
                          f"{tag} persistent from t0 for master {i}")
                    check(not any(mresp(d_states[t], i)
                                  for t in range(t0)),
                          f"{tag} no mresp before t0 for master {i}")
                    check(any(mresp(d_states[t], i)
                              for t in range(t0, len(d_states))),
                          f"{tag} eventual mresp t>=t0 for master {i}")
                for t in range(t0):
                    check(d_states[t]["busy"] is False,
                          f"{tag} idle before t0 at t={t}")

    # --- No-request idle edge ---
    idle_states = run_states(2, no_req_input, 12, variant)
    for t, st in enumerate(idle_states):
        check(st["busy"] is False, f"no-request idle busy false t={t}")
        check(st["resp"] is False, f"no-request idle resp false t={t}")
        check(st["ptr"] == 0, f"no-request idle ptr stays 0 t={t}")
        check(not any(mresp(st, i) for i in range(4)),
              f"no-request idle no mresp t={t}")

    return checks, failures


def main() -> int:
    c = Checker("xbar-liveness")

    # Correct model passes the whole suite.
    checks, failures = evaluate_properties(None)
    c.checks += checks
    c.check(not failures, f"correct model property suite: {failures[:3]}")

    # N = 0 excluded boundary.
    c.check(not (0 < 0), "N=0 excluded by 0 < N hypothesis")
    for p in (0, 1, 5, 17):
        for req in (frozenset(), frozenset({0}), frozenset(range(4))):
            c.check(find_grant(0, p, req) is None,
                    f"N=0 find_grant({p}, {sorted(req)}) is none")
    all_req = frozenset(range(4))
    for inp in ((all_req, False), (all_req, True), (frozenset(), True)):
        st = run_state(0, lambda _t, inp=inp: inp, 6)
        c.check(st["busy"] is False, f"N=0 run idle inp={sorted(inp[0])},{inp[1]}")
        c.check(st["resp"] is False, f"N=0 no resp inp={sorted(inp[0])},{inp[1]}")

    # Sabotage variants must fail the claimed property suite (all detected).
    for name in SABOTAGES:
        s_checks, s_failures = evaluate_properties(name)
        c.checks += s_checks
        c.check(bool(s_failures), f"sabotage {name}: not detected")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

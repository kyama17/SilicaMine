#!/usr/bin/env python3
"""Independent Verifier cross-check for `axi4lite-crossbar-routing` (issue #126).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  Standard library only, no
Lean import.

Independent exact model (Boolean/Nat, transaction-level single-slave crossbar):

    scan_from(n, req, p, k): if k = 0 then None; else let i = p % n;
        if req(i) then Some i else scan_from(n, req, p+1, k-1)
    find_grant(n, p, req) = scan_from(n, req, p, n)
    state = {busy, owner, ownerReq, ptr, resp, respOwner}
    xbarInit = idle zero state
    xbarStep(N, s, inp):
      busy:
        slaveResp true  -> busy := false, resp := true, respOwner := s.owner
        slaveResp false -> resp := false (owner locked; requests ignored)
      idle:
        findGrant(N, s.ptr, inp.req):
          some j -> busy := true, owner := j, ownerReq := inp.req(j),
                    ptr := (j + 1) % N, resp := false, respOwner := j
          none   -> resp := false
    xbarOut(s): mresp(i) = s.resp && (i == s.respOwner)
    XbarInv(N, s): s.ptr < N
      && (s.busy -> s.owner < N && s.ownerReq)
      && (s.resp -> s.respOwner < N)
      && (s.resp -> not s.busy)
    xbarRun(N, inp, 0) = xbarInit
    xbarRun(N, inp, t+1) = xbarStep(N, xbarRun(N, inp, t), inp(t))

The script runs the claimed property suite for N in {1, 2, 3, 4} over
deterministic traces and fixed-seed request/slaveResp streams:
invariant preservation at every cycle; arbitrary-k busy owner lock /
non-preemption ignoring request activity; completed-transaction response
origin; response routed to the locked owner only after k busy cycles;
exactly-one / zero response routing; idle grant specification against the
independent findGrant; idle no-request step behaviour; and the concrete N = 2
witness assertions.  It also checks the N = 0 edge (XbarInv 0 xbarInit false,
findGrant 0 = none, no idle grant from xbarInit).

Sabotage variants (busy owner overwrite, wrong respOwner, response broadcast,
pointer without modulo, ignored slaveResp, dropped grant request check,
ownerReq false, response always false) MUST fail the claimed property suite
and be detected.

Final line: Checker.finish() -> {"task_id": "axi4lite-crossbar-routing",
"checks": ..., "failures": [], "pass": true}.
"""

from __future__ import annotations

from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from _common import Checker  # noqa: E402

SABOTAGES = (
    "owner_overwrite",
    "wrong_respOwner",
    "resp_broadcast",
    "ptr_no_modulo",
    "ignore_slaveResp",
    "drop_grant_request_check",
    "ownerReq_false",
    "resp_always_false",
)


# ---------------------------------------------------------------------------
# Independent model, transcribed from the contract (not from Lean)
# ---------------------------------------------------------------------------

def scan_from(n: int, req: frozenset[int], p: int, k: int):
    """Cyclic scan of k positions starting at p modulo n (Lean scanFrom)."""
    if k == 0:
        return None
    idx = p % n
    if idx in req:
        return idx
    return scan_from(n, req, p + 1, k - 1)


def find_grant(n: int, p: int, req: frozenset[int]):
    """Combinational grant: scan n positions from p (Lean findGrant)."""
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


def xbar_inv(n: int, s: dict) -> bool:
    return (
        s["ptr"] < n
        and ((not s["busy"]) or (s["owner"] < n and s["ownerReq"] is True))
        and ((not s["resp"]) or (s["respOwner"] < n))
        and ((not s["resp"]) or (s["busy"] is False))
    )


def xbar_step(n: int, s: dict, inp: tuple[frozenset[int], bool],
              variant: str | None = None) -> dict:
    req, slave_resp = inp
    if s["busy"]:
        if variant == "ignore_slaveResp":
            return {**s, "resp": False}
        if slave_resp:
            resp_owner = s["ptr"] if variant == "wrong_respOwner" else s["owner"]
            return {**s, "busy": False, "resp": True, "respOwner": resp_owner}
        new_state = {**s, "resp": False}
        if variant == "owner_overwrite":
            for i in range(n):
                if i in req:
                    new_state["owner"] = i
                    break
        return new_state
    if variant == "drop_grant_request_check" and n > 0:
        j = s["ptr"] % n
    else:
        j = find_grant(n, s["ptr"], req)
    if j is None:
        return {**s, "resp": False}
    ptr_next = j + 1 if variant == "ptr_no_modulo" else (j + 1) % n
    owner_req = False if variant == "ownerReq_false" else (j in req)
    return {
        "busy": True,
        "owner": j,
        "ownerReq": owner_req,
        "ptr": ptr_next,
        "resp": False,
        "respOwner": j,
    }


def mresp(s: dict, i: int, variant: str | None = None) -> bool:
    if variant == "resp_broadcast":
        return s["resp"]
    if variant == "resp_always_false":
        return False
    return s["resp"] and i == s["respOwner"]


def xbar_run(n: int, stream: list[tuple[frozenset[int], bool]], t: int,
             variant: str | None = None) -> dict:
    s = xbar_init()
    for u in range(t):
        s = xbar_step(n, s, stream[u], variant)
    return s


def run_states(n: int, stream: list[tuple[frozenset[int], bool]],
               variant: str | None = None) -> list[dict]:
    states = [xbar_init()]
    for inp in stream:
        states.append(xbar_step(n, states[-1], inp, variant))
    return states


def witness_input(t: int) -> tuple[frozenset[int], bool]:
    if t == 0:
        return (frozenset({0}), False)
    if t == 1:
        return (frozenset({1}), False)
    return (frozenset(), True)


def witness_stream(length: int = 4) -> list[tuple[frozenset[int], bool]]:
    return [witness_input(t) for t in range(length)]


# ---------------------------------------------------------------------------
# Deterministic and fixed-seed streams
# ---------------------------------------------------------------------------

def deterministic_streams(n: int) -> list[list[tuple[frozenset[int], bool]]]:
    length = 16
    # Grant / competing-request / response / idle cycle.
    s1 = []
    for t in range(length):
        mast = (t // 4) % n
        phase = t % 4
        if phase == 0:
            s1.append((frozenset({mast}), False))
        elif phase == 1:
            s1.append((frozenset(range(n)), False))
        elif phase == 2:
            s1.append((frozenset(range(n)), True))
        else:
            s1.append((frozenset(), True))
    # Long busy lock with no slaveResp, then response and mixed follow-up.
    s2 = []
    for t in range(length):
        if t < 8:
            s2.append((frozenset(range(n)), False))
        elif t == 8:
            s2.append((frozenset(range(n)), True))
        else:
            s2.append((frozenset({t % n}), t % 2 == 0))
    # Idle no-request stream with slaveResp toggling.
    s3 = [(frozenset(), t % 2 == 0) for t in range(length)]
    # Rotating one-hot requests with periodic slave responses.
    s4 = [(frozenset({t % n}), t % 3 == 2) for t in range(length)]
    return [s1, s2, s3, s4]


def random_streams(n: int) -> list[list[tuple[frozenset[int], bool]]]:
    out = []
    for seed in (126, 127, 2026):
        rng = random.Random(seed + 97 * n)
        stream = []
        for _ in range(24):
            req = frozenset(i for i in range(n) if rng.random() < 0.5)
            if rng.random() < 0.15:
                req = req | frozenset({n + 1})  # out-of-range noise
            stream.append((req, rng.random() < 0.25))
        out.append(stream)
    return out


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

    # Concrete N = 2 witness assertions.
    wstream = witness_stream(4)
    wstates = run_states(2, wstream, variant)
    check(1 in wstream[1][0], "witness cycle1 master1 request true")
    check(wstream[1][1] is False, "witness cycle1 slaveResp false")
    check(wstream[2][1] is True, "witness cycle2 slaveResp true")
    check(wstates[1]["owner"] == 0, "witness cycle1 owner 0")
    check(wstates[2]["busy"] is True, "witness cycle2 busy true")
    check(wstates[2]["owner"] == 0, "witness cycle2 owner 0")
    check(wstates[3]["busy"] is False, "witness cycle3 busy false")
    check(wstates[3]["resp"] is True, "witness cycle3 resp true")
    check(wstates[3]["respOwner"] == 0, "witness cycle3 respOwner 0")
    check(mresp(wstates[3], 0, variant) is True, "witness mresp 0 true")
    check(mresp(wstates[3], 1, variant) is False, "witness mresp 1 false")
    check(mresp(wstates[3], 2, variant) is False, "witness mresp 2 false")
    check(xbar_inv(2, wstates[3]), "witness XbarInv 2")
    for t, st in enumerate(wstates):
        check(xbar_inv(2, st), f"witness invariant at cycle {t}")

    for n in (1, 2, 3, 4):
        streams = deterministic_streams(n) + random_streams(n)
        for si, stream in enumerate(streams):
            length = len(stream)
            states = run_states(n, stream, variant)
            tag = f"N={n} stream={si}"

            # Invariant preservation at every cycle (init and each step).
            check(xbar_inv(n, states[0]), f"{tag} init invariant")
            for t in range(length):
                check(xbar_inv(n, states[t + 1]),
                      f"{tag} invariant at cycle {t + 1}")

            # Arbitrary-k busy owner lock / non-preemption, independent of req.
            for t in range(length):
                if states[t]["busy"]:
                    for k in range(0, length - t + 1):
                        if all(not stream[t + u][1] for u in range(k)):
                            st = states[t + k]
                            check(st["busy"] is True,
                                  f"{tag} lock busy t={t} k={k}")
                            check(st["owner"] == states[t]["owner"],
                                  f"{tag} lock owner t={t} k={k}")

            # Completed-transaction response origin.
            for t in range(1, length + 1):
                st = states[t]
                if st["resp"]:
                    prev = states[t - 1]
                    prev_inp = stream[t - 1]
                    check(prev["busy"] is True,
                          f"{tag} resp origin prev busy t={t}")
                    check(prev_inp[1] is True,
                          f"{tag} resp origin prev slaveResp t={t}")
                    check(st["respOwner"] == prev["owner"],
                          f"{tag} resp origin owner t={t}")
                    check(st["respOwner"] < n,
                          f"{tag} resp origin range t={t}")
                    check(st["busy"] is False,
                          f"{tag} resp origin busy false t={t}")

            # Combined non-preempt response routed to locked owner only.
            for t in range(length):
                if states[t]["busy"]:
                    for k in range(0, length - t):
                        if (all(not stream[t + u][1] for u in range(k))
                                and stream[t + k][1]):
                            st = states[t + k + 1]
                            locked = states[t]["owner"]
                            check(st["resp"] is True,
                                  f"{tag} nonpreempt resp t={t} k={k}")
                            check(st["respOwner"] == locked,
                                  f"{tag} nonpreempt owner t={t} k={k}")
                            check(st["respOwner"] < n,
                                  f"{tag} nonpreempt range t={t} k={k}")
                            check(st["busy"] is False,
                                  f"{tag} nonpreempt busy t={t} k={k}")
                            check(mresp(st, locked, variant) is True,
                                  f"{tag} nonpreempt mresp locked t={t} k={k}")
                            for i in range(n + 3):
                                if i != locked:
                                    check(mresp(st, i, variant) is False,
                                          f"{tag} nonpreempt mresp other "
                                          f"t={t} k={k} i={i}")

            # Exactly-one / zero response routing.
            for t in range(length + 1):
                st = states[t]
                if st["resp"]:
                    i = st["respOwner"]
                    check(i < n, f"{tag} exactly-one range t={t}")
                    check(mresp(st, i, variant) is True,
                          f"{tag} exactly-one target true t={t}")
                    for j in range(n + 3):
                        if j != i:
                            check(mresp(st, j, variant) is False,
                                  f"{tag} exactly-one other false t={t} j={j}")
                else:
                    for i in range(n + 3):
                        check(mresp(st, i, variant) is False,
                              f"{tag} no-resp all false t={t} i={i}")

            # Idle grant specification tied to independent findGrant.
            for t in range(length):
                st = states[t]
                req, _slave = stream[t]
                if st["busy"] is False:
                    in_range = [i for i in range(n) if i in req]
                    if st["ptr"] < n and in_range:
                        j = find_grant(n, st["ptr"], req)
                        check(j is not None,
                              f"{tag} grant some t={t}")
                        if j is not None:
                            nxt = states[t + 1]
                            check(j < n, f"{tag} grant range t={t}")
                            check(j in req, f"{tag} grant req true t={t}")
                            check(nxt["busy"] is True,
                                  f"{tag} grant busy t={t}")
                            check(nxt["owner"] == j,
                                  f"{tag} grant owner t={t}")
                            check(nxt["ownerReq"] is True,
                                  f"{tag} grant ownerReq t={t}")
                            check(nxt["ptr"] == (j + 1) % n,
                                  f"{tag} grant ptr mod t={t}")
                            check(nxt["resp"] is False,
                                  f"{tag} grant resp false t={t}")
                            check(nxt["respOwner"] == j,
                                  f"{tag} grant respOwner t={t}")
                    if all(i not in req for i in range(n)):
                        nxt = states[t + 1]
                        check(nxt["busy"] is False,
                              f"{tag} idle no-req busy false t={t}")
                        check(nxt["resp"] is False,
                              f"{tag} idle no-req resp false t={t}")
                        check(nxt["owner"] == st["owner"],
                              f"{tag} idle no-req owner t={t}")
                        check(nxt["ptr"] == st["ptr"],
                              f"{tag} idle no-req ptr t={t}")

    return checks, failures


def main() -> int:
    c = Checker("axi4lite-crossbar-routing")

    # Correct model must pass the whole suite.
    checks, failures = evaluate_properties(None)
    c.checks += checks
    c.check(not failures, f"correct model property suite: {failures[:3]}")

    # Concrete N = 0 edge (0 < N essential; vacuous boundary only).
    c.check(not xbar_inv(0, xbar_init()), "N=0 XbarInv 0 xbarInit false")
    for p in (0, 1, 5, 17):
        for req in (frozenset(), frozenset({0}), frozenset(range(4))):
            c.check(find_grant(0, p, req) is None,
                    f"N=0 find_grant({p}, {sorted(req)}) is none")
    filled = frozenset(range(4))
    for inp in ((filled, False), (filled, True), (frozenset(), True)):
        c.check(xbar_step(0, xbar_init(), inp)["busy"] is False,
                f"N=0 idle step no grant inp={sorted(inp[0])},{inp[1]}")
        c.check(xbar_run(0, [inp] * 6, 6)["busy"] is False,
                f"N=0 run stays idle inp={sorted(inp[0])},{inp[1]}")

    # Sabotage variants must fail the claimed property suite (all detected).
    for name in SABOTAGES:
        s_checks, s_failures = evaluate_properties(name)
        c.checks += s_checks
        c.check(bool(s_failures), f"sabotage {name}: not detected")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

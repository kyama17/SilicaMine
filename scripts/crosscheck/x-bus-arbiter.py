#!/usr/bin/env python3
"""Independent Verifier cross-check for `x-bus-arbiter` (issue #95).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  The model is finite and
exact:

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    BusInput  = (req[0..N-1], ready)
    BusState  = (reqLatch[0..N-1], grant[0..N-1], inFlight, ptr)

We re-implement the bus-arbitration / backpressure FSM for N = 2 and N = 3:
cyclic first-non-zero request scan starting at `ptr`, round-robin pointer
advance, latchGrant (known `.one` -> `.one`, other non-zero -> `.x`, others
known zero), in-flight hold/taint (`taintGrant` preserves `.x`, holds known
`.one` when the requester stays `.one`, taints known `.one` -> `.x` on
withdrawal/change) and retire only when ready = `.one` and no grant entry is
`.x`/`.z`.

We verify on the all-known witness streams `busAbortStream j` (no input `.x`
or `.z`): cycle 0 latches known `.one` grant j, cycle 1 backpressure
withdrawal taints known `.one` -> `.x` at cycle 2 with inFlight true and
reqLatch zero, the clean neighbour stays `.zero`, and `.x` persists at cycles
2..100 under all-known and adversarial (request-change / ready-one) streams.
We also verify backpressure hold with a stable granted request and
independent reqLatch update, stalled-withdrawal taint on arbitrary known-.one
states with ready != .one, the contrast that frozen absorbing `xStep` never
generates `.x` from known input, unbounded persistence checkpoints, the
observation gap exactly 1 against the frozen-transported ideal
`xFreeStreamSpec` for eps = 1/2 and 9/10, and four sabotage variants
corresponding to the four mutant targets that must be detected.

Standard library only, no Lean import, no shared code with the proof.

Final line: Checker.finish() -> {"task_id": "x-bus-arbiter", "checks": ...,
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


# ---- frozen one-bit tables, independently transcribed ----

def xstep(state, in_data):
    """Frozen absorbing step: `.x` is absorbing, but known input never -> .x."""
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


def x_top_obs(state) -> Fraction:
    return ONE if xdet(state) == "top" else ZERO


# ---- bus FSM model (N-generic) ----

def zero_grant(n: int):
    return tuple(ZERO_STATE for _ in range(n))


def scan_req(n: int, req, p: int, k: int):
    if k == 0:
        return None
    idx = p % n
    if idx < n:
        if req[idx] == "zero":
            return scan_req(n, req, p + 1, k - 1)
        return idx
    return None


def find_grant(n: int, p: int, req):
    return scan_req(n, req, p, n)


def next_ptr(n: int, p: int, sel):
    if sel is not None:
        return (sel + 1) % n
    return p % n


def latch_grant(n: int, sel, req):
    out = []
    for k in range(n):
        if sel is not None and k == sel:
            out.append(ONE_STATE if req[sel] == "one" else X_STATE)
        else:
            out.append(ZERO_STATE)
    return tuple(out)


def grant_unknown(g) -> bool:
    return any(s[0] in ("x", "z") for s in g)


def taint_grant(g, req):
    out = []
    for j, s in enumerate(g):
        reg = s[0]
        if reg == "x":
            out.append(s)
        elif reg == "one":
            out.append(s if req[j] == "one" else X_STATE)
        else:  # zero or z: unchanged
            out.append(s)
    return tuple(out)


def bus_init(n: int):
    return (tuple("zero" for _ in range(n)), zero_grant(n), False, 0)


def bus_step(n: int, s, i, sabotage: str | None = None):
    req_latch, grant, in_flight, ptr = s
    req, ready = i
    if in_flight:
        retire = ready == "one" and (sabotage == "retire_unknown" or not grant_unknown(grant))
        if retire:
            new_latch = req_latch if sabotage == "frozen_latch" else req
            return (new_latch, zero_grant(n), False, ptr)
        if sabotage == "no_taint":
            new_grant = grant
        elif sabotage == "overwrite":
            new_grant = zero_grant(n)
        else:
            new_grant = taint_grant(grant, req)
        new_latch = req_latch if sabotage == "frozen_latch" else req
        return (new_latch, new_grant, True, ptr)
    sel = find_grant(n, ptr, req)
    return (req, latch_grant(n, sel, req), sel is not None,
            next_ptr(n, ptr, sel) if sel is not None else ptr)


def bus_run(n: int, inp, t: int, sabotage: str | None = None):
    s = bus_init(n)
    for cycle in range(t):
        s = bus_step(n, s, inp(cycle), sabotage)
    return s


def bus_eval(n: int, inp, t: int, sabotage: str | None = None):
    return bus_run(n, inp, t, sabotage)[1]


# ---- witness streams and ideal spec ----

def bus_abort_stream(n: int, j: int):
    def inp(cycle: int):
        if cycle == 0:
            req = tuple("one" if k == j else "zero" for k in range(n))
            return (req, "one")
        if cycle == 1:
            return (tuple("zero" for _ in range(n)), "zero")
        req = tuple("one" if k == j else "zero" for k in range(n))
        return (req, "one")
    return inp


def all_known_stream(n: int, j: int, cycle: int) -> bool:
    req, ready = bus_abort_stream(n, j)(cycle)
    return all(v in ("zero", "one") for v in req) and ready in ("zero", "one")


def ideal_obs(n: int, j: int, d: bool, inp, t: int) -> Fraction:
    """Transported frozen xFreeStreamSpec: busToSkidInput inData := req[j]."""
    req, _ready = inp(t)
    data = req[j]
    b = True if data == "one" else False if data == "zero" else d
    reg = "one" if b else "zero"
    return x_top_obs((reg, False, False))


def main() -> int:
    ck = Checker("x-bus-arbiter")

    # 1. All-known witness streams: cycle 1 known .one -> cycle 2 .x, clean
    #    neighbour .zero, inFlight true, reqLatch zero, and persistence 2..100.
    for n in (2, 3):
        for j in range(n):
            inp = bus_abort_stream(n, j)
            for cycle in range(0, 101):
                ck.check(all_known_stream(n, j, cycle),
                         f"AbortStream N={n} j={j} cycle {cycle} is all-known")
            s1 = bus_run(n, inp, 1)
            ck.equal(s1[1][j][0], "one", f"AbortStream N={n} j={j} cycle1 grant one")
            for k in range(n):
                if k != j:
                    ck.equal(s1[1][k][0], "zero",
                             f"AbortStream N={n} j={j} cycle1 clean cell {k} zero")
            ck.equal(s1[2], True, f"AbortStream N={n} j={j} cycle1 inFlight")
            s2 = bus_run(n, inp, 2)
            ck.equal(s2[1][j][0], "x", f"AbortStream N={n} j={j} cycle2 grant x")
            for k in range(n):
                if k != j:
                    ck.equal(s2[1][k][0], "zero",
                             f"AbortStream N={n} j={j} cycle2 clean cell {k} zero")
            ck.equal(s2[2], True, f"AbortStream N={n} j={j} cycle2 inFlight")
            ck.equal(s2[0], tuple("zero" for _ in range(n)),
                     f"AbortStream N={n} j={j} cycle2 reqLatch zero")
            for t in range(2, 101):
                ck.equal(bus_eval(n, inp, t)[j][0], "x",
                         f"AbortStream N={n} j={j} persistence cycle {t}")

    # 2. Adversarial streams: persistence of .x at 2..100 even when requests
    #    change and ready is .one / zero / unknown; all observed from cycle 2.
    rng = random.Random(20261216)
    for n in (2, 3):
        for j in range(n):
            base = bus_abort_stream(n, j)

            def flip_stream(cycle: int, base=base, n=n, j=j):
                if cycle < 2:
                    return base(cycle)
                req = tuple("one" if k == j else "zero" for k in range(n))
                ready = "one" if cycle % 2 == 0 else "zero"
                return (req, ready)

            def adversarial_stream(cycle: int, base=base, n=n, j=j, seed=0):
                if cycle < 2:
                    return base(cycle)
                r = random.Random(1000 * seed + 17 * cycle + n + j)
                req = tuple(r.choice(FOUR) for _ in range(n))
                return (req, r.choice(FOUR))

            for name, strem in (("request-change-ready-one", flip_stream),
                                ("adversarial", lambda cycle, adv=adversarial_stream: adv(cycle))):
                for t in range(2, 101):
                    ck.equal(bus_eval(n, strem, t)[j][0], "x",
                             f"{name} N={n} j={j} persistence cycle {t}")

    # 3. Backpressure holds grant exactly and updates reqLatch independently,
    #    with stable granted known .one request (grant cells in {zero, one}).
    for n in (2, 3):
        for grant_regs in product(("zero", "one"), repeat=n):
            grant = tuple(ONE_STATE if r == "one" else ZERO_STATE for r in grant_regs)
            req_choices = [("one",) if r == "one" else FOUR for r in grant_regs]
            for req in product(*req_choices):
                for latch_regs in product(("zero", "one"), repeat=n):
                    latch = tuple(r for r in latch_regs)
                    s = (latch, grant, True, 0)
                    i = (req, "zero")
                    ns = bus_step(n, s, i)
                    ck.equal(ns[2], True, f"bp hold inFlight N={n} grant={grant_regs} req={req}")
                    ck.equal(ns[1], grant, f"bp hold grant N={n} grant={grant_regs} req={req}")
                    ck.equal(ns[0], req, f"bp sample reqLatch N={n} grant={grant_regs} req={req}")

    # 4. Stalled withdrawal taints known .one -> .x for ready != .one, and
    #    frozen absorbing xStep cannot generate .x from known input.
    for n in (2, 3):
        for j in range(n):
            for ready in ("zero", "x", "z"):
                for req_j in ("zero", "x", "z"):
                    grant = tuple(ONE_STATE if k == j else ZERO_STATE for k in range(n))
                    req = tuple(req_j if k == j else "zero" for k in range(n))
                    s = (tuple("zero" for _ in range(n)), grant, True, 0)
                    ns = bus_step(n, s, (req, ready))
                    ck.equal(ns[1][j][0], "x",
                             f"withdrawal taint N={n} j={j} ready={ready} req_j={req_j}")
    for known in ("zero", "one"):
        for data in ("zero", "one"):
            ck.check(xstep((known, False, False), data)[0] != "x",
                     f"frozen xStep known={known} known-data={data} never generates new x")

    # 5. Tainted grant cannot retire even with ready .one and all-zero requests;
    #    clean known grants can retire.
    for n in (2, 3):
        for j in range(n):
            grant = tuple(X_STATE if k == j else ZERO_STATE for k in range(n))
            s = (tuple("zero" for _ in range(n)), grant, True, 0)
            ns = bus_step(n, s, (tuple("zero" for _ in range(n)), "one"))
            ck.equal(ns[1][j][0], "x", f"tainted cannot retire N={n} j={j}")
            ck.equal(ns[2], True, f"tainted stays inFlight N={n} j={j}")
            clean = tuple(ONE_STATE if k == j else ZERO_STATE for k in range(n))
            s_clean = (tuple("zero" for _ in range(n)), clean, True, 0)
            ns_clean = bus_step(n, s_clean, (tuple("one" for _ in range(n)), "one"))
            ck.equal(ns_clean[2], False, f"clean retires N={n} j={j}")
            ck.equal(ns_clean[1], zero_grant(n), f"clean retire zeros N={n} j={j}")

    # 6. Unbounded persistence checkpoints beyond B for N=2,3.
    for n in (2, 3):
        for j in range(n):
            for B in (0, 1, 5, 50, 200):
                k = B + 1
                ck.check(B < k, f"unbounded B={B} < k={k}")
                ck.equal(bus_eval(n, bus_abort_stream(n, j), 2 + k)[j][0], "x",
                         f"unbounded N={n} j={j} B={B} at 2+{k}")

    # 7. Observation gap exactly 1 against transported frozen ideal for
    #    eps = 1/2 and 9/10 at every j, N, and shift l.
    for n in (2, 3):
        for j in range(n):
            inp = bus_abort_stream(n, j)
            spec = ideal_obs(n, j, False, inp, 2)
            ck.equal(spec, ZERO, f"ideal obs 0 N={n} j={j} at cycle 2")
            for l in range(4):
                circ = x_top_obs(bus_eval(n, inp, 2 + l)[j])
                ck.equal(circ, ONE, f"circuit obs 1 N={n} j={j} l={l}")
                gap = abs(circ - spec)
                ck.equal(gap, ONE, f"gap exactly 1 N={n} j={j} l={l}")
                for eps in (Fraction(1, 2), Fraction(9, 10)):
                    ck.check(not (gap <= eps),
                             f"LatencyRefines blocked N={n} j={j} l={l} eps={eps}")

    # 8. Sabotage variants corresponding to the four mutant targets must be
    #    detected: each contract-required property fails on the sabotaged model.
    sabotage_detected = {"withdrawal_no_taint": 0, "backpressure_overwrite": 0,
                         "retire_unknown_grant": 0, "reqLatch_frozen": 0}

    # 8a. no withdrawal taint: taint leaf fails.
    n, j = 2, 0
    state = (tuple("zero" for _ in range(n)),
             tuple(ONE_STATE if k == j else ZERO_STATE for k in range(n)), True, 0)
    got = bus_step(n, state, (tuple("zero" for _ in range(n)), "zero"), "no_taint")[1][j][0]
    if got != "x":
        sabotage_detected["withdrawal_no_taint"] += 1
    ck.check(got != "x", "sabotage no_taint detected on taint leaf")

    # 8b. backpressure overwrite: hold fails.
    got = bus_step(n, state, (tuple("one" for _ in range(n)), "zero"), "overwrite")[1]
    if got != state[1]:
        sabotage_detected["backpressure_overwrite"] += 1
    ck.check(got != state[1], "sabotage overwrite detected on backpressure hold")

    # 8c. retire ignores unknown grant: tainted state clears under ready one.
    tainted = (tuple("zero" for _ in range(n)),
               tuple(X_STATE if k == j else ZERO_STATE for k in range(n)), True, 0)
    got = bus_step(n, tainted, (tuple("zero" for _ in range(n)), "one"),
                   "retire_unknown")[1][j][0]
    if got != "x":
        sabotage_detected["retire_unknown_grant"] += 1
    ck.check(got != "x", "sabotage retire_unknown detected on tainted retire")

    # 8d. reqLatch frozen: independent sample fails.
    s0 = (tuple("zero" for _ in range(n)), state[1], True, 0)
    got = bus_step(n, s0, (tuple("one" for _ in range(n)), "zero"), "frozen_latch")[0]
    if got != tuple("one" for _ in range(n)):
        sabotage_detected["reqLatch_frozen"] += 1
    ck.check(got != tuple("one" for _ in range(n)),
             "sabotage frozen_latch detected on reqLatch update")

    # Also confirm each sabotage breaks the full witness trajectory at N=2,j=0.
    inp0 = bus_abort_stream(2, 0)
    for name, sab in (("withdrawal_no_taint", "no_taint"),
                      ("backpressure_overwrite", "overwrite"),
                      ("retire_unknown_grant", "retire_unknown"),
                      ("reqLatch_frozen", "frozen_latch")):
        witness_ok = (
            bus_eval(2, inp0, 1, sab)[0][0] == "one"
            and bus_eval(2, inp0, 2, sab)[0][0] == "x"
            and bus_run(2, inp0, 2, sab)[0][0] == "zero"
            and bus_run(2, inp0, 2, sab)[2] is True
            and bus_eval(2, inp0, 3, sab)[0][0] == "x"
        )
        if not witness_ok:
            sabotage_detected[name] += 1
        ck.check(not witness_ok, f"sabotage {name} fails full witness trajectory")

    ck.check(all(v >= 2 for v in sabotage_detected.values()),
             f"all four sabotages detected ({sabotage_detected})")

    return ck.finish()


if __name__ == "__main__":
    sys.exit(main())

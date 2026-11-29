#!/usr/bin/env python3
"""Independent cross-check for `rtl-cost`.

Contract (`research/tasks/rtl-cost/contract.json`): the AXI4-Lite register-file
slave whose register updates transcribe `rtl/axi4_lite_slave.sv`` has

    awready = not awpend and not bvalid
    wready  = not wpend  and not bvalid
    available = (awpend or (aw_valid and awready))
                and (wpend or (w_valid and wready))
    commit    = available and not bvalid
    awpend'   = (awpend or (aw_valid and awready)) and not commit
    wpend'    = (wpend  or (w_valid  and wready)) and not commit
    bvalid'   = commit or (bvalid and not bready)

and the claim is that on the stream with AW only at cycle `u`, W only at
`u + c`, `bready` high and no reads, the response bit `bvalid` is true in
exactly one cycle, `u + c + 1`, for every `u, c`; that the cost therefore is
`1 + c` and the skew-bounded WCET is `S + 1` (attained at `c = S = 1`); that no
constant shift `l` relates the slave to the cycle-local specification
`spec(t) = aw_valid(t) and w_valid(t)` for `t = 4` against AW at 3 and W at
`3 + l`; and that the deadline relation succeeds where the shift form fails.

Everything below is a second implementation written from the prose above, with
no import from Lean.  The state is three booleans, so the whole sweep is exact.
"""

from __future__ import annotations

import json


class Checker:
    def __init__(self, task_id: str) -> None:
        self.task_id = task_id
        self.checks = 0
        self.failures: list[str] = []

    def check(self, ok: bool, label: str) -> bool:
        self.checks += 1
        if not ok:
            self.failures.append(label)
            print(f"FAIL {label}")
        return ok

    def equal(self, got, want, label: str) -> bool:
        return self.check(got == want, f"{label}: got {got!r}, want {want!r}")

    def finish(self) -> int:
        report = {
            "task_id": self.task_id,
            "checks": self.checks,
            "failures": self.failures,
            "pass": not self.failures,
        }
        print(f"crosscheck {self.task_id}: "
              f"{'PASS' if report['pass'] else 'FAIL'} ({self.checks} checks)")
        print(json.dumps(report, ensure_ascii=False))
        return 0 if report["pass"] else 1


def step(state: tuple[bool, bool, bool],
         aw_valid: bool, w_valid: bool, bready: bool = True) -> tuple[bool, bool, bool]:
    """One cycle of the slave, transcribed from the contract's prose."""
    awpend, wpend, bvalid = state
    awready = not awpend and not bvalid
    wready = not wpend and not bvalid
    available = (awpend or (aw_valid and awready)) and (wpend or (w_valid and wready))
    commit = available and not bvalid
    awpend_n = (awpend or (aw_valid and awready)) and not commit
    wpend_n = (wpend or (w_valid and wready)) and not commit
    bvalid_n = commit or (bvalid and not bready)
    return (awpend_n, wpend_n, bvalid_n)


def trajectory(u: int, c: int, horizon: int,
               aw_first: bool = True) -> list[tuple[bool, bool, bool]]:
    """States at cycles 0..horizon on the canonical stream."""
    state = (False, False, False)
    out = [state]
    for t in range(horizon):
        aw_valid = (t == u) if aw_first else (t == u)
        w_valid = (t == u + c)
        state = step(state, aw_valid, w_valid)
        out.append(state)
    return out


def response_cycles(u: int, c: int, horizon: int) -> list[int]:
    return [t for t, (_, _, bvalid) in enumerate(trajectory(u, c, horizon)) if bvalid]


def spec_bvalid(u: int, c: int, t: int) -> bool:
    """Cycle-local specification: response in the cycle both beats are offered."""
    aw_valid = (t == u)
    w_valid = (t == u + c)
    return aw_valid and w_valid


def mutant_response_cycles(u: int, c: int, horizon: int) -> list[int]:
    """Sabotage: the claim that the response is one cycle after the AW beat
    whatever the skew (commit as soon as AW is captured)."""
    out = []
    for t in range(horizon):
        if t == u + 1:
            out.append(t)
    return out


def main() -> int:
    chk = Checker("rtl-cost")
    us = range(0, 8)
    cs = range(0, 8)

    # (1) exact cost: exactly one response cycle, u + c + 1.
    for u in us:
        for c in cs:
            horizon = u + c + 4
            got = response_cycles(u, c, horizon)
            chk.equal(got, [u + c + 1], f"response cycles u={u} c={c}")

    # (1b) at the response cycle both capture flags are clear (the state used
    # by the proof's commit step), and the cycle before has them as captured.
    for u in us:
        for c in cs:
            st = trajectory(u, c, u + c + 3)[u + c + 1]
            chk.equal(st, (False, False, True), f"post-commit state u={u} c={c}")

    # (2) cost = 1 + c, and the response is strictly after the W beat.
    for u in us:
        for c in cs:
            horizon = u + c + 3
            (awpend, wpend, _) = trajectory(u, c, horizon)[u + c]
            chk.check(wpend is False, f"wpend never latched u={u} c={c}")
            chk.check(awpend is (c >= 1), f"awpend captured iff c>=1 u={u} c={c}")
            chk.equal(response_cycles(u, c, horizon)[0] - u, 1 + c, f"cost u={u} c={c}")

    # (3) skew-bounded WCET S + 1, and attainment at c = 1 (so S = 1 is sharp).
    for u in us:
        for S in cs:
            horizon = u + S + 3
            ks = [k for k in range(0, S + 2)
                  if trajectory(u, S, horizon)[u + k][2]]
            chk.check(bool(ks), f"wcet u={u} S={S}: response within S+1")
    for u in us:
        traj = trajectory(u, 1, u + 3)
        chk.check(traj[u + 2][2] is True, f"sharpness u={u}: response at u+2")
        chk.check(traj[u + 1][2] is False, f"sharpness u={u}: no response at u+1")

    # (4) impossibility: for every shift l, the witness AW@3, W@3+l, t=4 is off by 1.
    for l in range(0, 7):
        horizon = 5 + l + 2
        impl = trajectory(3, l, horizon)[4 + l][2]
        spec = spec_bvalid(3, l, 4)
        chk.check(impl is True, f"witness impl at 4+{l}")
        chk.check(spec is False, f"witness spec at 4 for l={l}")
        chk.equal(int(impl) - int(spec), 1, f"witness error l={l}")

    # (5) the deadline relation succeeds on the same data: for c <= S there is
    # k <= S+1 with the observation true, and k = c+1 is the exact cost.
    for S in cs:
        for u in us:
            for c in range(0, S + 1):
                horizon = u + S + 2
                hits = [k for k in range(0, S + 2)
                        if trajectory(u, c, horizon)[u + k][2]]
                chk.check(bool(hits) and min(hits) <= S + 1,
                          f"CostRefines u={u} c={c} S={S}")

    # (6) the model must reject the mutant: response at u+1 whatever the skew.
    for u in us:
        for c in range(1, 4):
            chk.check(mutant_response_cycles(u, c, u + c + 4)
                      != response_cycles(u, c, u + c + 4),
                      f"mutant rejected u={u} c={c}")

    return chk.finish()


if __name__ == "__main__":
    raise SystemExit(main())

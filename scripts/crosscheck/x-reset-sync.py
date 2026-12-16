#!/usr/bin/env python3
"""Independent Verifier cross-check for `x-reset-sync` (issue #100).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  The finite model is exact:

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    ResetSyncInput = (arstN, nearEdge, din : W -> FourState)
    ResetSyncState = (recoveryPending, released, sync : S -> FourState,
                      live : W -> XState)

`mux4` follows the frozen four-state table (known select picks a branch;
unknown select `.x`/`.z` merges equal branches and yields `.x` on unequal
branches).  `resetSyncStep` models async-assert (`arstN = zero`), first
release tick (`released = false`), pending/normal release resolution with the
recovery/removal window merge gated by `recoveryPending`, and conservative
unknown-release taint; `resetSyncLiveFromRel` preserves already-`.x` live
lanes, resets to `.zero` on held reset, samples frozen `xStep` on known
release, and merges reset-held `.zero` with functional `din` on unknown
release via `mux4 .x din .zero`.

The cross-check covers W in {2, 3} and S in {1, 2, 3}: pending-dependent
stage-0 window taint, chain propagation, unknown-release target taint and
clean-neighbour preservation, async-assert state separation, clean-release
known lanes and fixed pipeline latency S / S+1, forall-input persistence over
all-known/all-X/alternating streams through 50 cycles, unbounded witness
checkpoints, exact observation gap 1 at cycle S+3 against the X-free ideal for
epsilon 1/2 and 9/10 as fractions, and sabotage variants for all four mutant
targets (window ignores pending, unknown-release optimistic, sticky clears,
chain no propagation) that must be detected.

Standard library only, no Lean import, no shared code with the proof.

Final line: Checker.finish() -> {"task_id": "x-reset-sync", "checks": ...,
"failures": [], "pass": true}.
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


def x_top_obs_at(state_vec, j):
    return ONE if xdet(state_vec[j]) == "top" else ZERO


# ---- reset-synchronizer recovery/removal-boundary FSM (contract model) ----

def reset_sync_init(W, S):
    return (False, False, ("zero",) * S, (ZERO_STATE,) * W)


def reset_sync_shift(stage0, sync, S, *, variant="correct"):
    if variant == "chain_no_propagation":
        # Sabotage: stage 0 only, discard prior chain shift.
        return (stage0,) + ("zero",) * (S - 1)
    out = [None] * S
    out[0] = stage0
    for k in range(1, S):
        out[k] = sync[k - 1]
    return tuple(out)


def reset_sync_live_from_rel(state, inp, rel, W, *, variant="correct"):
    _pend, _rel, _sync, live = state
    _arst, _near, din = inp
    out = []
    for j in range(W):
        old = live[j]
        if variant == "sticky_clears":
            # Sabotage: no old-`.x` hold branch at all.
            if rel == "zero":
                out.append(ZERO_STATE)
            elif rel == "one":
                out.append(xstep(old, din[j]))
            else:
                out.append((mux4("x", din[j], "zero"), False, False))
            continue
        if old[0] == "x":
            out.append(X_STATE)
        elif rel == "zero":
            out.append(ZERO_STATE)
        elif rel == "one":
            out.append(xstep(old, din[j]))
        else:
            if variant == "unknown_release_optimistic":
                # Sabotage: treat unknown release as known release via xStep.
                out.append(xstep(old, din[j]))
            else:
                out.append((mux4("x", din[j], "zero"), False, False))
    return tuple(out)


def reset_sync_step(state, inp, W, S, *, variant="correct"):
    """One cycle of the contract's reset-synchronizer boundary FSM.

    `variant` selects a deliberately wrong sabotage model matching one of the
    four mutant targets:
      * window_ignores_pending: drop the `recoveryPending` guard on the
        pending-resolution window merge (nearEdge alone taints stage 0);
      * unknown_release_optimistic: map unknown release to xStep sampling din;
      * sticky_clears: drop the old-`.x` live-lane hold branch;
      * chain_no_propagation: resetSyncShift discards prior chain stages.
    """
    pend, rel, sync, _live = state
    arst, near, _din = inp

    if arst == "zero":
        return (False, False, ("zero",) * S,
                reset_sync_live_from_rel(state, inp, "zero", W, variant=variant))
    if arst == "one":
        if rel:
            if variant == "window_ignores_pending":
                stage0 = mux4("x" if near else "one", "one", sync[0])
            elif pend:
                stage0 = mux4("x" if near else "one", "one", sync[0])
            else:
                stage0 = "one"
            new_sync = reset_sync_shift(stage0, sync, S, variant=variant)
            new_live = reset_sync_live_from_rel(
                state, inp, sync[S - 1], W, variant=variant)
            return (False, True, new_sync, new_live)
        # first release tick: latch pending, hold chain, reset live
        new_live = reset_sync_live_from_rel(
            state, inp, "zero", W, variant=variant)
        return (True, True, sync, new_live)
    # unknown arstN: conservative release-chain taint
    new_sync = reset_sync_shift("x", sync, S, variant=variant)
    new_live = reset_sync_live_from_rel(
        state, inp, "x", W, variant=variant)
    return (True, True, new_sync, new_live)


def reset_sync_run(inp, t, W, S, *, variant="correct"):
    s = reset_sync_init(W, S)
    for n in range(t):
        s = reset_sync_step(s, inp(n), W, S, variant=variant)
    return s


def reset_sync_eval(inp, t, W, S, *, variant="correct"):
    return reset_sync_run(inp, t, W, S, variant=variant)[3]


# ---- witness stream and X-free ideal ----

def reset_sync_window_stream(j, W, S):
    def stream(n):
        if n == 0:
            return ("zero", False, ("zero",) * W)
        if n == 1:
            return ("one", False, ("zero",) * W)
        if n == 2:
            return ("one", True, ("zero",) * W)
        if n == S + 2:
            return ("one", False,
                    tuple("one" if k == j else "zero" for k in range(W)))
        return ("one", False, ("zero",) * W)
    return stream


def reset_sync_to_skid_input(inp):
    """Transport to frozen SkidInput4W shape: control known `.one`."""
    _arst, _near, din = inp
    return tuple((din[j], "one", "one") for j in range(len(din)))


def frozen_ideal_state(j, d, inp, t, W):
    """Frozen `xFreeStreamSpec j d` transported along resetSyncToSkidInput."""
    skid = reset_sync_to_skid_input(inp(t))
    in_data = skid[j][0]  # (din, inValid, outReady) layout in this helper
    b = True if in_data == "one" else (False if in_data == "zero" else d)
    out = []
    for k in range(W):
        if k == j:
            out.append((("one" if b else "zero"), False, False))
        else:
            out.append(ZERO_STATE)
    return tuple(out)


def frozen_ideal_obs(j, d, inp, t, W):
    return x_top_obs_at(frozen_ideal_state(j, d, inp, t, W), j)


# ---- stream families for 50-cycle forall-input persistence sweep ----

def stream_all_known(W, cycle):
    return ("one", False, tuple("one" if (j + cycle) % 2 == 0 else "zero"
                                for j in range(W)))


def stream_all_x(W, cycle):
    if cycle % 3 == 0:
        return ("x", False, ("x",) * W)
    if cycle % 3 == 1:
        return ("one", False, ("x",) * W)
    return ("x", True, ("x",) * W)


def stream_alternating(W, cycle):
    arst = ("zero", "one", "one", "x")[cycle % 4]
    near = (cycle % 5 == 2)
    din = tuple(("zero", "one", "x", "z")[(j + cycle) % 4]
                for j in range(W))
    return (arst, near, din)


def main() -> int:
    c = Checker("x-reset-sync")
    Ws = (2, 3)
    Ss = (1, 2, 3)

    # --- frozen mux4 table sanity (known select / unknown merge) ---
    for sel, t, f in product(FOUR, repeat=3):
        want = f if sel == "zero" else (t if sel == "one" else (t if t == f else "x"))
        c.equal(mux4(sel, t, f), want, f"frozen mux4({sel},{t},{f})")

    for W in Ws:
        for S in Ss:
            init = reset_sync_init(W, S)
            c.equal(init, (False, False, ("zero",) * S, (ZERO_STATE,) * W),
                    f"W={W} S={S}: init pending/released false, sync zero, live known zero")

            # --- pending-dependent stage-0 window taint and chain propagation ---
            clean_in = ("one", False, ("zero",) * W)
            win_in = ("one", True, ("zero",) * W)
            s_pend = (True, True, ("zero",) * S, (ZERO_STATE,) * W)
            nxt_p = reset_sync_step(s_pend, win_in, W, S)
            c.equal(nxt_p[2][0], "x",
                    f"W={W} S={S}: pending+window taints stage 0 known zero -> x")
            c.equal(nxt_p[0], False,
                    f"W={W} S={S}: resolution clears recoveryPending")
            c.equal(nxt_p[1], True,
                    f"W={W} S={S}: resolution keeps released true")

            s_nopend = (False, True, ("zero",) * S, (ZERO_STATE,) * W)
            nxt_np = reset_sync_step(s_nopend, win_in, W, S)
            c.equal(nxt_np[2][0], "one",
                    f"W={W} S={S}: nearEdge without pending keeps stage 0 known one")

            # chain propagation: stage-0 x shifts one stage per clean tick
            s_chain = (False, True, ("x",) + ("zero",) * (S - 1),
                       (ZERO_STATE,) * W)
            cur = s_chain
            for r in range(1, S):
                cur = reset_sync_step(cur, clean_in, W, S)
                c.equal(cur[2][r], "x",
                        f"W={W} S={S}: chain propagates stage-0 x to stage {r}")
                c.equal(cur[2][r - 1], "one",
                        f"W={W} S={S}: clean release inserts known one behind x at stage {r - 1}")

            # --- unknown-release target taint and clean-neighbour preservation ---
            for j in range(W):
                s_unk = (False, True, ("zero",) * (S - 1) + ("x",),
                         (ZERO_STATE,) * W)
                inp_unk = ("one", False,
                           tuple("one" if k == j else "zero" for k in range(W)))
                nxt_u = reset_sync_step(s_unk, inp_unk, W, S)
                c.equal(nxt_u[3][j][0], "x",
                        f"W={W} S={S} j={j}: unknown release taints target live lane")
                for k in range(W):
                    if k != j:
                        c.equal(nxt_u[3][k][0], "zero",
                                f"W={W} S={S} j={j} k={k}: clean neighbour stays zero")

            # --- asynchronous assertion state separation ---
            for j in range(W):
                live = tuple(X_STATE if k == j else ZERO_STATE for k in range(W))
                s_assert = (True, True, ("one",) * S, live)
                inp_assert = ("zero", False, ("zero",) * W)
                nxt_a = reset_sync_step(s_assert, inp_assert, W, S)
                c.equal(nxt_a[0], False,
                        f"W={W} S={S} j={j}: async assert clears recoveryPending")
                c.equal(nxt_a[1], False,
                        f"W={W} S={S} j={j}: async assert clears released")
                c.check(all(v == "zero" for v in nxt_a[2]),
                        f"W={W} S={S} j={j}: async assert resets every sync stage")
                c.equal(nxt_a[3][j][0], "x",
                        f"W={W} S={S} j={j}: async assert preserves live .x")
                for k in range(W):
                    if k != j:
                        c.equal(nxt_a[3][k][0], "zero",
                                f"W={W} S={S} j={j} k={k}: async assert resets clean lane")

            # --- clean release known + fixed pipeline latency S / S+1 ---
            def clean_stream(n):
                din = tuple("one" if (k + 2 * n) % 2 == 0 else "zero"
                            for k in range(W))
                return ("one", False, din)

            known_ok = True
            for t in range(1, 2 * S + 6):
                ev = reset_sync_eval(clean_stream, t, W, S)
                for j in range(W):
                    if ev[j][0] not in KNOWN:
                        known_ok = False
            c.check(known_ok,
                    f"W={W} S={S}: clean release keeps all live lanes known")

            run_S = reset_sync_run(clean_stream, S, W, S)
            run_S1 = reset_sync_run(clean_stream, S + 1, W, S)
            c.equal(run_S[2][S - 1], "zero",
                    f"W={W} S={S}: clean release pipeline last stage zero at cycle S")
            c.equal(run_S1[2][S - 1], "one",
                    f"W={W} S={S}: clean release pipeline last stage one at cycle S+1")

            # --- forall-input persistence through 50 cycles ---
            for name, stream_fn in (
                ("all_known", stream_all_known),
                ("all_x", stream_all_x),
                ("alternating", stream_alternating),
            ):
                seen_x_at = {}
                persist_ok = True
                for t in range(0, 51):
                    st = reset_sync_run(
                        lambda c, fn=stream_fn: fn(W, c), t, W, S)
                    for j in range(W):
                        reg = st[3][j][0]
                        if reg == "x":
                            seen_x_at.setdefault(j, t)
                        elif j in seen_x_at:
                            persist_ok = False
                c.check(persist_ok,
                        f"W={W} S={S} stream={name}: once live .x, persists through 50 cycles")
                # also the all-X stream should actually exhibit .x on some lane
                if name == "all_x":
                    c.check(bool(seen_x_at),
                            f"W={W} S={S} stream={name}: stream actually reaches live .x")

            # --- witness stream: persistence, unbounded checkpoints, gap 1 ---
            for j in range(W):
                wit = reset_sync_window_stream(j, W, S)

                # trace checkpoints: at run S+3 target x and clean neighbours zero
                st_S3 = reset_sync_run(wit, S + 3, W, S)
                c.equal(st_S3[3][j][0], "x",
                        f"W={W} S={S} j={j}: witness target x at run S+3")
                c.equal(st_S3[0], False,
                        f"W={W} S={S} j={j}: witness recoveryPending false at S+3")
                c.equal(st_S3[1], True,
                        f"W={W} S={S} j={j}: witness released true at S+3")
                for k in range(W):
                    if k != j:
                        c.equal(st_S3[3][k][0], "zero",
                                f"W={W} S={S} j={j} k={k}: witness clean neighbour zero at S+3")

                # unbounded persistence checkpoints beyond arbitrary bound 50
                for k in (0, 1, 2, 5, 10, 25, 50):
                    ev = reset_sync_eval(wit, S + 3 + k, W, S)
                    c.equal(ev[j][0], "x",
                            f"W={W} S={S} j={j}: witness x at checkpoint S+3+{k}")

                # observation gap exactly 1 vs X-free ideal for eps 1/2 and 9/10
                ideal_at = frozen_ideal_obs(j, False, wit, S + 3, W)
                c.equal(ideal_at, ZERO,
                        f"W={W} S={S} j={j}: transported ideal observes 0 at S+3")
                for l in (0, 1, 2, 4):
                    ev = reset_sync_eval(wit, S + 3 + l, W, S)
                    circ_obs = x_top_obs_at(ev, j)
                    c.equal(circ_obs, ONE,
                            f"W={W} S={S} j={j} l={l}: circuit top obs 1 at S+3+l")
                    gap = abs(circ_obs - ideal_at)
                    c.equal(gap, ONE,
                            f"W={W} S={S} j={j} l={l}: observation gap exactly 1")
                    for eps in (Fraction(1, 2), Fraction(9, 10)):
                        c.check(not (gap <= eps),
                                f"W={W} S={S} j={j} l={l}: LatencyRefines fails at eps={eps}")

    # --- sabotage sensitivity: cross-check must detect all four mutants ---
    W, S = 2, 2
    j = 0

    # 1. window ignores pending
    s_nopend = (False, True, ("zero",) * S, (ZERO_STATE,) * W)
    win_in = ("one", True, ("zero",) * W)
    correct_p = reset_sync_step(s_nopend, win_in, W, S)
    sab_p = reset_sync_step(s_nopend, win_in, W, S,
                            variant="window_ignores_pending")
    c.equal(correct_p[2][0], "one",
            "correct model: nearEdge without pending keeps stage 0 known one")
    c.check(sab_p[2][0] != "one",
            "sabotage window-ignores-pending detected (stage 0 changed)")
    c.equal(sab_p[2][0], "x",
            "sabotage window-ignores-pending taints stage 0 to x without pending")

    # 2. unknown-release optimistic
    s_unk = (False, True, ("zero",) * (S - 1) + ("x",), (ZERO_STATE,) * W)
    inp_unk = ("one", False, ("one",) + ("zero",) * (W - 1))
    correct_u = reset_sync_step(s_unk, inp_unk, W, S)
    sab_u = reset_sync_step(s_unk, inp_unk, W, S,
                            variant="unknown_release_optimistic")
    c.equal(correct_u[3][j][0], "x",
            "correct model: unknown release taints target live lane to x")
    c.check(sab_u[3][j][0] != "x",
            "sabotage unknown-release-optimistic detected (target not tainted)")
    c.equal(sab_u[3][j][0], "one",
            "sabotage unknown-release-optimistic samples din .one")
    wit = reset_sync_window_stream(j, W, S)
    c.equal(reset_sync_eval(wit, S + 3, W, S)[j][0], "x",
            "correct model: witness target x at S+3")
    c.check(reset_sync_eval(wit, S + 3, W, S,
                            variant="unknown_release_optimistic")[j][0] != "x",
            "sabotage unknown-release-optimistic kills witness target taint")

    # 3. sticky clears
    live_x = tuple(X_STATE if k == j else ZERO_STATE for k in range(W))
    s_assert = (True, True, ("one",) * S, live_x)
    inp_assert = ("zero", False, ("zero",) * W)
    correct_a = reset_sync_step(s_assert, inp_assert, W, S)
    sab_a = reset_sync_step(s_assert, inp_assert, W, S, variant="sticky_clears")
    c.equal(correct_a[3][j][0], "x",
            "correct model: already-x live lane preserved under async assert")
    c.check(sab_a[3][j][0] != "x",
            "sabotage sticky-clears detected (live .x not preserved)")
    c.equal(sab_a[3][j][0], "zero",
            "sabotage sticky-clears overwrites .x with reset zero")

    # 4. chain no propagation
    s_chain = (False, True, ("x",) + ("zero",) * (S - 1), (ZERO_STATE,) * W)
    clean_in = ("one", False, ("zero",) * W)
    correct_c = reset_sync_step(s_chain, clean_in, W, S)
    sab_c = reset_sync_step(s_chain, clean_in, W, S,
                            variant="chain_no_propagation")
    c.equal(correct_c[2][1], "x",
            "correct model: clean release shifts stage-0 x to stage 1")
    c.check(sab_c[2][1] != "x",
            "sabotage chain-no-propagation detected (stage 1 not tainted)")
    c.equal(sab_c[2][1], "zero",
            "sabotage chain-no-propagation leaves stage 1 known zero")
    c.check(reset_sync_eval(wit, S + 3, W, S,
                            variant="chain_no_propagation")[j][0] != "x",
            "sabotage chain-no-propagation kills witness target taint")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

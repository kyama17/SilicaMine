#!/usr/bin/env python3
"""Independent Verifier cross-check for `scoped-reset-sync` (issue #112).

Re-implemented from the frozen contract's `nl_spec`, frozen definitions and
`acceptance.crosscheck`, NOT from the Lean proof.  Standard library only, no
Lean import.  The model is finite and exact (`fractions.Fraction`):

    FourState      = {zero, one, x, z}
    XState         = (reg, underRst, muxX)
    ResetSyncInput = (arstN, nearEdge, din : tuple of W FourStates)
    ResetSyncState = (recoveryPending, released, sync : S FourStates,
                      live : W XStates)
    xTopObs        = 1 iff xDet live[j] = top, else 0
    ideal          = frozen xFreeStreamSpec transported along resetSyncToSkidInput

We re-implement frozen `mux4`, `xStep`, `xDet`, `xTopObs`, the reset-sync
boundary transition and circuit, and the ideal transport, then check:

* clean-release streams (all-one and alternating known din) keep every live
  lane known / flag-clear and both circuit and ideal `xTopObs` zero through at
  least `3*S + 6` cycles, with fixed pipeline latency `S` / `S + 1`;
* frozen `resetSyncWindowStream` taints lane `j` at `S + 3 + l` (gap exactly
  1 against the ideal at `S + 3`) and violates the clean protocol at cycle 2
  (`nearEdge = true`);
* `resetSyncNearEdgeOnlyStream` equals the frozen window stream shifted one
  input cycle (`n -> n + 1`), satisfies the arstN and known-din clauses,
  violates only the nearEdge clause at cycle 1, taints at `S + 2`, is admitted
  by `ProtocolWithoutNearEdge`, and blocks every sampled `ε < 1`;
* `resetSyncArstOnlyStream` (`arstN = .x` at cycle 0) and
  `resetSyncDinOnlyStream` (`din j = .x` at cycle `S + 1`) satisfy their other
  clauses, taint at cycles 1 and `S + 2`, are admitted by the respective
  clause-omitted protocols, and block every sampled `ε < 1`;
* the protocol omission admission/rejection matrix and exact `Fraction`
  scoped-refinement inequalities at `ε = 1/2`, `9/10`, `99/100`, `1/4`;
* the interface laws over sampled observers (`xTopObs` and a known-data-value
  sabotage observer), streams and epsilon grids: unrestricted scoped
  quantifier equals frozen `LatencyRefines`, frozen implies scoped, the
  approved contravariant protocol monotonicity `P ⊆ Q => Scoped Q => Scoped P`,
  error monotonicity, and that the rejected pre-erratum orientation fails;
* sabotage variants that MUST fail the claimed property and be detected:
  ignore `nearEdge`, treat `arstN = .x` as asserted reset, off-by-one `din`
  sampling cycle, and substitute a known-0/1 data-value observer.

Final line: Checker.finish() -> {"task_id": "scoped-reset-sync",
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
BOOLS = (False, True)
ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
HALF = Fraction(1, 2)
NINE_TENTHS = Fraction(9, 10)
NINETY_NINE_HUNDREDTHS = Fraction(99, 100)
QUARTER = Fraction(1, 4)
EPS_GRID = (ZERO, QUARTER, HALF, NINE_TENTHS, NINETY_NINE_HUNDREDTHS, ONE)
SUBONE_EPS = (ZERO, QUARTER, HALF, NINE_TENTHS, NINETY_NINE_HUNDREDTHS)
LS = (0, 1, 2, 3, 5)
PROTO_K = 40


# ---------------------------------------------------------------------------
# Frozen one-bit four-state layer, independently transcribed
# ---------------------------------------------------------------------------

def mux4(sel, t, f):
    """Frozen four-state mux: known select picks a branch, unknown merges."""
    if sel == "zero":
        return f
    if sel == "one":
        return t
    return t if t == f else "x"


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


ZERO_CELL = ("zero", False, False)
ONE_CELL = ("one", False, False)
X_CELL = ("x", False, False)


def obs_value(kind, state, j):
    """Observation from a finite XStateW: top observer or sabotage value."""
    d = xdet(state[j])
    if kind == "top":
        return ONE if d == "top" else ZERO
    # Sabotage-only known-data-value observer: known 0/1 mapped to 0/1.
    if isinstance(d, tuple) and d[0] == "cst":
        return ONE if d[1] else ZERO
    return ZERO


# ---------------------------------------------------------------------------
# Reset-synchronizer recovery/removal boundary FSM, from the contract
# ---------------------------------------------------------------------------

def reset_sync_init(W, S):
    return (False, False, ("zero",) * S, tuple(ZERO_CELL for _ in range(W)))


def reset_sync_shift(stage0, sync):
    return (stage0,) + tuple(sync[:-1])


def live_from_rel(state, inp, rel, variant="correct"):
    """Frozen resetSyncLiveFromRel: old .x holds; rel zero resets;
    rel one uses frozen xStep on the functional data; unknown rel merges
    reset-held .zero and functional din via mux4 .x din .zero."""
    _pend, _rel, _sync, live = state
    din = inp[2]
    out = []
    for j, old in enumerate(live):
        if old[0] == "x":
            out.append(X_CELL)
        elif rel == "zero":
            out.append(ZERO_CELL)
        elif rel == "one":
            out.append(xstep(old, din[j]))
        else:
            out.append((mux4("x", din[j], "zero"), False, False))
    return tuple(out)


def reset_sync_step(state, inp, variant="correct"):
    """One cycle of the frozen reset-boundary transition.

    `variant` selects deliberately wrong sabotage models:
      ignore_nearEdge      pending resolution ignores nearEdge (never .x)
      arst_x_as_asserted   unknown arstN=.x takes the asserted .zero branch
    """
    pend, released, sync, _live = state
    arst, near, _din = inp

    if arst == "zero" or (variant == "arst_x_as_asserted" and arst == "x"):
        return (False, False, ("zero",) * len(sync),
                live_from_rel(state, inp, "zero", variant=variant))
    if arst == "one":
        if released:
            if variant == "ignore_nearEdge":
                stage0 = "one"
            elif pend:
                stage0 = mux4("x" if near else "one", "one", sync[0])
            else:
                stage0 = "one"
            new_sync = reset_sync_shift(stage0, sync)
            new_live = live_from_rel(state, inp, sync[-1], variant=variant)
            return (False, True, new_sync, new_live)
        # first release tick: latch pending, hold chain, reset live
        return (True, True, sync,
                live_from_rel(state, inp, "zero", variant=variant))
    # unknown arstN (.x/.z): conservative release-chain taint
    return (True, True, reset_sync_shift("x", sync),
            live_from_rel(state, inp, "x", variant=variant))


def reset_sync_run(stream, t, W, S, variant="correct"):
    state = reset_sync_init(W, S)
    for n in range(t):
        inp = stream(n)
        if variant == "din_off_by_one":
            # Sabotage: sample the next cycle's din one cycle early.
            inp = (inp[0], inp[1], stream(n + 1)[2])
        state = reset_sync_step(state, inp, variant=variant)
    return state


def reset_sync_eval(stream, t, W, S, variant="correct"):
    """Circuit output is downstream live registers (Moore out s := s.live)."""
    return reset_sync_run(stream, t, W, S, variant=variant)[3]


def reset_sync_to_skid_input(inp, W):
    """Transport to frozen SkidInput4W shape (inData = din, rest known)."""
    din = inp[2]
    return tuple((din[k], "one", "one") for k in range(W))


def ideal_state(stream, t, j, d, W):
    """Frozen xFreeStreamSpec j d on the transported stream at cycle t."""
    converted = reset_sync_to_skid_input(stream(t), W)
    in_data = converted[j][0]
    b = True if in_data == "one" else False if in_data == "zero" else d
    cell = ("one" if b else "zero", False, False)
    return tuple(cell if k == j else ZERO_CELL for k in range(W))


# ---------------------------------------------------------------------------
# Concrete witness / clean streams and protocol predicates
# ---------------------------------------------------------------------------

def clean_all_one_stream(W):
    return lambda n: ("one", False, ("one",) * W)


def clean_alt_stream(W):
    return lambda n: (
        "one", False,
        tuple("one" if (k + n) % 2 == 0 else "zero" for k in range(W)),
    )


def clean_zero_stream(W):
    return lambda n: ("one", False, ("zero",) * W)


def window_stream(W, S, j):
    """Frozen resetSyncWindowStream j."""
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


def near_edge_only_stream(W, S, j):
    def stream(n):
        if n == 1:
            return ("one", True, ("zero",) * W)
        if n == S + 1:
            return ("one", False,
                    tuple("one" if k == j else "zero" for k in range(W)))
        return ("one", False, ("zero",) * W)
    return stream


def arst_only_stream(W, j):
    def stream(n):
        if n == 0:
            return ("x", False,
                    tuple("one" if k == j else "zero" for k in range(W)))
        return ("one", False, ("zero",) * W)
    return stream


def din_only_stream(W, S, j):
    def stream(n):
        if n == S + 1:
            return ("one", False,
                    tuple("x" if k == j else "zero" for k in range(W)))
        return ("one", False, ("zero",) * W)
    return stream


def arbitrary_stream(W):
    def stream(n):
        arst = "zero" if n % 5 == 0 else "one"
        near = (n % 3 == 1)
        din = tuple(FOUR[(k + n) % 4] for k in range(W))
        return (arst, near, din)
    return stream


def arst_clean(stream, K=PROTO_K):
    return all(stream(n)[0] == "one" for n in range(K))


def near_edge_clean(stream, K=PROTO_K):
    return all(stream(n)[1] is False for n in range(K))


def din_known(stream, W, K=PROTO_K):
    return all(all(v in KNOWN for v in stream(n)[2]) for n in range(K))


def P_clean(stream, K, W):
    return arst_clean(stream, K) and near_edge_clean(stream, K) and din_known(stream, W, K)


def P_without_near_edge(stream, K, W):
    return arst_clean(stream, K) and din_known(stream, W, K)


def P_without_arst(stream, K, W):
    return near_edge_clean(stream, K) and din_known(stream, W, K)


def P_without_din(stream, K, W):
    return arst_clean(stream, K) and near_edge_clean(stream, K)


def P_unrestricted(_stream, _K, _W):
    return True


PROTOCOLS = {
    "clean": P_clean,
    "without_nearEdge": P_without_near_edge,
    "without_arst": P_without_arst,
    "without_din": P_without_din,
    "unrestricted": P_unrestricted,
}


def sample_streams(W, S, j):
    return [
        ("clean_all_one", clean_all_one_stream(W)),
        ("clean_alt", clean_alt_stream(W)),
        ("clean_zero", clean_zero_stream(W)),
        ("window", window_stream(W, S, j)),
        ("near_edge_only", near_edge_only_stream(W, S, j)),
        ("arst_only", arst_only_stream(W, j)),
        ("din_only", din_only_stream(W, S, j)),
        ("arbitrary", arbitrary_stream(W)),
    ]


def stream_max_gap(stream, W, S, j, kind, l, cycles, variant="correct"):
    gaps = []
    for t in cycles:
        circ = obs_value(kind, reset_sync_eval(stream, t + l, W, S, variant), j)
        ideal = obs_value(kind, ideal_state(stream, t, j, False, W), j)
        gaps.append(abs(circ - ideal))
    return max(gaps) if gaps else ZERO


def main() -> int:
    c = Checker("scoped-reset-sync")

    # ------------------------------------------------------------------
    # 1. Frozen one-bit four-state tables
    # ------------------------------------------------------------------
    c.check(all(mux4(sel, "one", "zero") == ("zero" if sel == "zero" else
                                            "one" if sel == "one" else "x")
                for sel in FOUR),
            "mux4 known selects pick branch; unknown select merges unequal")
    c.check(mux4("x", "one", "one") == "one" and
            mux4("x", "zero", "zero") == "zero",
            "mux4 unknown select merges equal branches")
    all_cells = list(product(FOUR, BOOLS, BOOLS))
    c.check(all(xstep(s, d)[0] == ("x" if s[0] == "x" else d)
                and xstep(s, d)[1:] == (False, False)
                for s in all_cells for d in FOUR),
            "xStep: .x absorbing, otherwise samples data, flags cleared")
    c.check(all((xdet(s) == "top") == (s[1] or s[2] or s[0] in ("x", "z"))
                for s in all_cells),
            "xDet: top iff uncertainty flag or x/z register")
    c.check(xdet(ZERO_CELL) == ("cst", False) and
            xdet(ONE_CELL) == ("cst", True),
            "xDet: known zero/one map to cst false/true")

    # ------------------------------------------------------------------
    # 2. Exhaustive small reset-sync transition checks
    # ------------------------------------------------------------------
    def all_sync_states(W, S):
        sync_cells = list(product(FOUR, repeat=S))
        live_cells = list(product(FOUR, BOOLS, BOOLS))
        # Sample live states of size W only in mixed form for small spaces;
        # exhaustive over all sync states and per-lane live registers.
        return sync_cells, live_cells

    for S in (1, 2):
        sync_cells, _ = all_sync_states(2, S)
        # Exhaustive one-step transition on W=2 with symbolic live combos
        # taken per-lane to keep the product finite and useful.
        for sync in sync_cells:
            for pend, rel in product(BOOLS, repeat=2):
                for live0, live1 in product(
                        (ZERO_CELL, ONE_CELL, X_CELL), repeat=2):
                    state = (pend, rel, sync, (live0, live1))
                    for arst, near in product(FOUR, (False, True)):
                        inp = (arst, near, ("zero", "one"))
                        nxt = reset_sync_step(state, inp)
                        reset_live = tuple(
                            X_CELL if cell[0] == "x" else ZERO_CELL
                            for cell in (live0, live1)
                        )
                        if arst == "zero":
                            ok = (nxt[0] is False and nxt[1] is False
                                  and all(v == "zero" for v in nxt[2])
                                  and nxt[3] == reset_live)
                        elif arst == "one" and not rel:
                            ok = (nxt[0] is True and nxt[1] is True
                                  and nxt[2] == sync
                                  and nxt[3] == reset_live)
                        elif arst == "one" and rel:
                            stage0 = (mux4("x" if near else "one", "one", sync[0])
                                      if pend else "one")
                            exp_sync = reset_sync_shift(stage0, sync)
                            ok = (nxt[0] is False and nxt[1] is True
                                  and nxt[2] == exp_sync)
                        else:
                            exp_sync = reset_sync_shift("x", sync)
                            ok = (nxt[0] is True and nxt[1] is True
                                  and nxt[2] == exp_sync)
                        if not ok:
                            c.check(False,
                                    f"resetSyncStep exhaustive arst={arst} "
                                    f"near={near} pend={pend} rel={rel} S={S}")
                            break
                    else:
                        continue
                    break
                else:
                    continue
                break
            else:
                continue
            break
        else:
            c.check(True,
                    f"resetSyncStep exhaustive W=2 S={S} over sync/pend/rel/"
                    "live samples")

    # ------------------------------------------------------------------
    # 3. Clean-release streams: protocol, known/flags, top obs 0, latency
    # ------------------------------------------------------------------
    for W in (2, 3):
        for S in (1, 2, 3):
            K = 3 * S + 10
            for name, stream in (
                ("all_one", clean_all_one_stream(W)),
                ("alternating", clean_alt_stream(W)),
                ("all_zero", clean_zero_stream(W)),
            ):
                c.check(P_clean(stream, K, W),
                        f"clean stream {name} W={W} S={S} satisfies protocol")
                invariant_ok = True
                obs_ok = True
                for t in range(0, 3 * S + 8):
                    live = reset_sync_eval(stream, t, W, S)
                    for cell in live:
                        if (cell[0] not in KNOWN or cell[1] is not False
                                or cell[2] is not False):
                            invariant_ok = False
                    ideal = ideal_state(stream, t, 0, False, W)
                    if any(obs_value("top", live, j) != ZERO
                           or obs_value("top", ideal, j) != ZERO
                           for j in range(W)):
                        obs_ok = False
                c.check(invariant_ok,
                        f"clean {name} W={W} S={S}: live lanes known/flags-clear "
                        "through >= 3*S+6 cycles")
                c.check(obs_ok,
                        f"clean {name} W={W} S={S}: circuit and ideal xTopObs 0")
                run_S = reset_sync_run(stream, S, W, S)
                run_S1 = reset_sync_run(stream, S + 1, W, S)
                c.equal(run_S[2][-1], "zero",
                        f"clean {name} W={W} S={S}: last sync stage zero at S")
                c.equal(run_S1[2][-1], "one",
                        f"clean {name} W={W} S={S}: last sync stage one at S+1")
                for j in range(W):
                    for l in (0, 1, 2, 3):
                        for t in range(0, 3 * S + 4):
                            circ = obs_value("top", reset_sync_eval(
                                stream, t + l, W, S), j)
                            ideal = obs_value("top", ideal_state(
                                stream, t, j, False, W), j)
                            if abs(circ - ideal) > ZERO:
                                c.check(False,
                                        f"clean {name} W={W} S={S} j={j} "
                                        f"l={l} t={t}: zero-error scoped claim")
                                break
                        else:
                            continue
                        break
                    else:
                        continue
                    break
                else:
                    c.check(True,
                            f"clean {name} W={W} S={S}: zero-error scoped "
                            "recovery over sampled j,l,t")

    # ------------------------------------------------------------------
    # 4. Frozen window stream: taint at S+3+l, gap 1, cycle-2 near violation
    # ------------------------------------------------------------------
    for W in (2, 3):
        for S in (1, 2, 3):
            for j in range(W):
                win = window_stream(W, S, j)
                c.check(P_clean(win, 3 * S + 10, W) is False,
                        f"window W={W} S={S} j={j} rejected by clean protocol")
                c.check(win(2)[1] is True,
                        f"window W={W} S={S} j={j}: cycle-2 nearEdge=true")
                c.check(all(win(n)[0] in KNOWN for n in range(3 * S + 10))
                        and all(all(v in KNOWN for v in win(n)[2])
                                for n in range(3 * S + 10)),
                        f"window W={W} S={S} j={j}: all arstN/din known")
                for l in LS:
                    c.equal(reset_sync_eval(win, S + 3 + l, W, S)[j][0], "x",
                            f"window W={W} S={S} j={j}: taint persists S+3+{l}")
                    circ = obs_value("top", reset_sync_eval(
                        win, S + 3 + l, W, S), j)
                    ideal = obs_value("top", ideal_state(
                        win, S + 3, j, False, W), j)
                    c.equal(circ, ONE,
                            f"window W={W} S={S} j={j} l={l}: circuit obs 1")
                    c.equal(ideal, ZERO,
                            f"window W={W} S={S} j={j} l={l}: ideal obs 0")
                    c.equal(abs(circ - ideal), ONE,
                            f"window W={W} S={S} j={j} l={l}: gap exactly 1")
                    for eps in SUBONE_EPS:
                        c.lt(eps, abs(circ - ideal),
                             f"window W={W} S={S} j={j} l={l}: eps={eps} < gap")

    # ------------------------------------------------------------------
    # 5. Clause witnesses: nearEdge-only, arstN-only, known-din-only
    # ------------------------------------------------------------------
    for W in (2, 3):
        for S in (1, 2, 3):
            K = 3 * S + 10
            for j in range(W):
                near = near_edge_only_stream(W, S, j)
                win = window_stream(W, S, j)
                c.check(all(near(n) == win(n + 1) for n in range(K + 5)),
                        f"nearEdge-only W={W} S={S} j={j}: equals window shifted 1")
                c.check(arst_clean(near, K) and din_known(near, W, K),
                        f"nearEdge-only W={W} S={S} j={j}: arst clean and din known")
                c.check([n for n in range(K) if near(n)[1] is True] == [1],
                        f"nearEdge-only W={W} S={S} j={j}: nearEdge=true only cycle 1")
                c.check(P_without_near_edge(near, K, W) and
                        not P_clean(near, K, W),
                        f"nearEdge-only W={W} S={S} j={j}: admitted only when "
                        "nearEdge clause dropped")
                c.equal(reset_sync_run(near, S + 2, W, S)[3][j][0], "x",
                        f"nearEdge-only W={W} S={S} j={j}: taint at run S+2")
                for l in LS:
                    c.equal(reset_sync_eval(near, S + 2 + l, W, S)[j][0], "x",
                            f"nearEdge-only W={W} S={S} j={j}: taint persists l={l}")
                    circ = obs_value("top", reset_sync_eval(
                        near, S + 2 + l, W, S), j)
                    ideal = obs_value("top", ideal_state(
                        near, S + 2, j, False, W), j)
                    c.equal(circ, ONE,
                            f"nearEdge-only W={W} S={S} j={j} l={l}: circuit 1")
                    c.equal(ideal, ZERO,
                            f"nearEdge-only W={W} S={S} j={j} l={l}: ideal 0")
                    for eps in SUBONE_EPS:
                        c.check(abs(circ - ideal) > eps,
                                f"nearEdge-only W={W} S={S} j={j} l={l}: "
                                f"blocks eps={eps}")

                arst = arst_only_stream(W, j)
                c.check(near_edge_clean(arst, K) and
                        din_known(arst, W, K),
                        f"arstN-only W={W} S={S} j={j}: near clean and din known")
                c.check([n for n in range(K) if arst(n)[0] != "one"] == [0]
                        and arst(0)[0] == "x",
                        f"arstN-only W={W} S={S} j={j}: arstN=.x only cycle 0")
                c.check(arst(0)[2][j] == "one",
                        f"arstN-only W={W} S={S} j={j}: cycle-0 din j=.one")
                c.check(P_without_arst(arst, K, W) and
                        not P_clean(arst, K, W),
                        f"arstN-only W={W} S={S} j={j}: admitted only when "
                        "arstN clause dropped")
                c.equal(reset_sync_run(arst, 1, W, S)[3][j][0], "x",
                        f"arstN-only W={W} S={S} j={j}: taint at run 1")
                for l in LS:
                    c.equal(reset_sync_eval(arst, 1 + l, W, S)[j][0], "x",
                            f"arstN-only W={W} S={S} j={j}: taint persists l={l}")
                    circ = obs_value("top", reset_sync_eval(
                        arst, 1 + l, W, S), j)
                    ideal = obs_value("top", ideal_state(
                        arst, 1, j, False, W), j)
                    c.equal(circ, ONE,
                            f"arstN-only W={W} S={S} j={j} l={l}: circuit 1")
                    c.equal(ideal, ZERO,
                            f"arstN-only W={W} S={S} j={j} l={l}: ideal 0")
                    for eps in SUBONE_EPS:
                        c.check(abs(circ - ideal) > eps,
                                f"arstN-only W={W} S={S} j={j} l={l}: "
                                f"blocks eps={eps}")

                dinom = din_only_stream(W, S, j)
                c.check(arst_clean(dinom, K) and near_edge_clean(dinom, K),
                        f"din-only W={W} S={S} j={j}: arst and nearEdge clean")
                bad_cycles = [n for n in range(K)
                              if any(v not in KNOWN for v in dinom(n)[2])]
                c.check(bad_cycles == [S + 1]
                        and dinom(S + 1)[2][j] == "x",
                        f"din-only W={W} S={S} j={j}: din j=.x only cycle S+1")
                c.check(P_without_din(dinom, K, W) and
                        not P_clean(dinom, K, W),
                        f"din-only W={W} S={S} j={j}: admitted only when "
                        "known-din clause dropped")
                run_S1 = reset_sync_run(dinom, S + 1, W, S)
                c.check(run_S1[3][j][0] in KNOWN,
                        f"din-only W={W} S={S} j={j}: lane j still known at S+1")
                c.equal(reset_sync_run(dinom, S + 2, W, S)[3][j][0], "x",
                        f"din-only W={W} S={S} j={j}: taint at run S+2")
                for l in LS:
                    c.equal(reset_sync_eval(dinom, S + 2 + l, W, S)[j][0], "x",
                            f"din-only W={W} S={S} j={j}: taint persists l={l}")
                    circ = obs_value("top", reset_sync_eval(
                        dinom, S + 2 + l, W, S), j)
                    ideal = obs_value("top", ideal_state(
                        dinom, S + 2, j, False, W), j)
                    c.equal(circ, ONE,
                            f"din-only W={W} S={S} j={j} l={l}: circuit 1")
                    c.equal(ideal, ZERO,
                            f"din-only W={W} S={S} j={j} l={l}: ideal 0")
                    for eps in SUBONE_EPS:
                        c.check(abs(circ - ideal) > eps,
                                f"din-only W={W} S={S} j={j} l={l}: "
                                f"blocks eps={eps}")

    # ------------------------------------------------------------------
    # 6. Protocol admission / rejection matrix at W=2, S=2
    # ------------------------------------------------------------------
    W, S, j = 2, 2, 0
    K = 3 * S + 10
    matrix = {
        "clean": (clean_all_one_stream(W), True),
        "window": (window_stream(W, S, j), False),
        "near_edge_only": (near_edge_only_stream(W, S, j), False),
        "arst_only": (arst_only_stream(W, j), False),
        "din_only": (din_only_stream(W, S, j), False),
    }
    expected = {
        "clean": {"clean": True, "without_nearEdge": True,
                  "without_arst": True, "without_din": True,
                  "unrestricted": True},
        "window": {"clean": False, "without_nearEdge": False,
                   "without_arst": False, "without_din": False,
                   "unrestricted": True},
        "near_edge_only": {"clean": False, "without_nearEdge": True,
                           "without_arst": False, "without_din": False,
                           "unrestricted": True},
        "arst_only": {"clean": False, "without_nearEdge": False,
                      "without_arst": True, "without_din": False,
                      "unrestricted": True},
        "din_only": {"clean": False, "without_nearEdge": False,
                     "without_arst": False, "without_din": True,
                     "unrestricted": True},
    }
    for sname, (stream, _) in matrix.items():
        for pname, fn in PROTOCOLS.items():
            got = fn(stream, K, W)
            c.equal(got, expected[sname][pname],
                    f"protocol matrix {sname}/{pname}")

    # ------------------------------------------------------------------
    # 7. Interface laws over sampled observers, streams and eps grids
    # ------------------------------------------------------------------
    for W in (2, 3):
        for S in (1, 2, 3):
            cycles = tuple(range(0, 3 * S + 6))
            for j in range(W):
                stream_list = sample_streams(W, S, j)
                for kind in ("top", "value"):
                    for l in (0, 1, 2):
                        gaps = {
                            name: stream_max_gap(stream, W, S, j, kind, l, cycles)
                            for name, stream in stream_list
                        }
                        membership = {
                            name: {
                                pname: fn(stream, PROTO_K, W)
                                for pname, fn in PROTOCOLS.items()
                            }
                            for name, stream in stream_list
                        }

                        def frozen(eps):
                            return all(g <= eps for g in gaps.values())

                        def scoped(pname, eps):
                            return all(
                                gaps[name] <= eps
                                for name, _ in stream_list
                                if membership[name][pname]
                            )

                        for eps in EPS_GRID:
                            c.equal(scoped("unrestricted", eps), frozen(eps),
                                    f"unrestricted iff frozen W={W} S={S} "
                                    f"j={j} kind={kind} l={l} eps={eps}")
                            fr = frozen(eps)
                            for pname in PROTOCOLS:
                                c.check((not fr) or scoped(pname, eps),
                                        f"LatencyRefines -> Scoped {pname} "
                                        f"W={W} S={S} j={j} kind={kind} "
                                        f"l={l} eps={eps}")
                        # Approved contravariant protocol monotonicity:
                        # P subset Q on sampled streams => Scoped Q => Scoped P
                        for pname in PROTOCOLS:
                            for qname in PROTOCOLS:
                                subset = all(
                                    (not membership[name][pname])
                                    or membership[name][qname]
                                    for name, _ in stream_list
                                )
                                if not subset:
                                    continue
                                for eps in EPS_GRID:
                                    c.check(
                                        (not scoped(qname, eps))
                                        or scoped(pname, eps),
                                        f"contravariant monotonicity "
                                        f"{pname}<= {qname} W={W} S={S} j={j} "
                                        f"kind={kind} l={l} eps={eps}",
                                    )
                        # Error monotonicity over the epsilon grid
                        for pname in PROTOCOLS:
                            for e1, e2 in product(EPS_GRID, repeat=2):
                                if e1 <= e2:
                                    c.check(
                                        (not scoped(pname, e1))
                                        or scoped(pname, e2),
                                        f"error monotonicity {pname} "
                                        f"eps {e1}<= {e2} W={W} S={S} j={j} "
                                        f"kind={kind} l={l}",
                                    )
                        # Non-vacuous top-observer concrete cases
                        if kind == "top" and l == 0:
                            c.check(scoped("clean", ZERO),
                                    f"Scoped clean holds at eps=0 W={W} S={S} "
                                    f"j={j}")
                            c.check(not scoped("without_nearEdge", ZERO)
                                    and not scoped("unrestricted", ZERO),
                                    f"Scoped withoutNearEdge/unrestricted "
                                    f"fails at eps=0 W={W} S={S} j={j}")
                            c.check(frozen(ONE) and scoped("unrestricted", ONE),
                                    f"unrestricted holds at eps=1 W={W} S={S} "
                                    f"j={j}")
                            c.check(scoped("clean", HALF),
                                    f"Scoped clean holds at eps=1/2 W={W} "
                                    f"S={S} j={j}")

    # Rejected pre-erratum orientation: P subset Q => Scoped P => Scoped Q.
    # The pair clean <= withoutNearEdge is refuted at eps=0, l=0.
    W, S, j = 2, 2, 0
    cycles = tuple(range(0, 3 * S + 6))
    stream_list = sample_streams(W, S, j)
    gaps = {name: stream_max_gap(stream, W, S, j, "top", 0, cycles)
            for name, stream in stream_list}
    membership = {name: {pname: fn(stream, PROTO_K, W)
                         for pname, fn in PROTOCOLS.items()}
                  for name, stream in stream_list}

    def scoped0(pname, eps):
        return all(gaps[name] <= eps for name, _ in stream_list
                   if membership[name][pname])

    subset = all((not membership[n]["clean"])
                 or membership[n]["without_nearEdge"]
                 for n, _ in stream_list)
    correct_orientation = ((not scoped0("without_nearEdge", ZERO))
                           or scoped0("clean", ZERO))
    reversed_orientation = ((not scoped0("clean", ZERO))
                            or scoped0("without_nearEdge", ZERO))
    c.check(subset and scoped0("clean", ZERO)
            and not scoped0("without_nearEdge", ZERO),
            "reversed-orientation witness: clean <= withoutNearEdge, "
            "Scoped clean at 0, not Scoped withoutNearEdge at 0")
    c.check(correct_orientation,
            "approved contravariant orientation holds on concrete pair")
    c.check(not reversed_orientation,
            "rejected pre-erratum orientation fails on concrete pair")

    # ------------------------------------------------------------------
    # 8. Sabotage detection: each variant must fail the claimed property
    # ------------------------------------------------------------------
    def near_taint_property(variant):
        ok = True
        for W in (2, 3):
            for S in (1, 2, 3):
                for j in range(W):
                    near = near_edge_only_stream(W, S, j)
                    for l in (0, 1, 2):
                        if reset_sync_eval(near, S + 2 + l, W, S,
                                           variant=variant)[j][0] != "x":
                            ok = False
        return ok

    c.check(near_taint_property("correct"),
            "nearEdge-only taint property holds in correct model")
    c.check(not near_taint_property("ignore_nearEdge"),
            "sabotage ignore_nearEdge detected: nearEdge-only taint fails")

    def arst_taint_property(variant):
        ok = True
        for W in (2, 3):
            for S in (1, 2, 3):
                for j in range(W):
                    arst = arst_only_stream(W, j)
                    for l in LS:
                        if reset_sync_eval(arst, 1 + l, W, S,
                                           variant=variant)[j][0] != "x":
                            ok = False
        return ok

    c.check(arst_taint_property("correct"),
            "arstN-only taint property holds in correct model")
    c.check(not arst_taint_property("arst_x_as_asserted"),
            "sabotage arst_x_as_asserted detected: arstN-only taint fails")

    def din_taint_property(variant):
        ok = True
        for W in (2, 3):
            for S in (1, 2, 3):
                for j in range(W):
                    d = din_only_stream(W, S, j)
                    for l in (0, 1, 2, 3, 5):
                        if reset_sync_eval(d, S + 2 + l, W, S,
                                           variant=variant)[j][0] != "x":
                            ok = False
        return ok

    c.check(din_taint_property("correct"),
            "din-only taint property holds in correct model")
    c.check(not din_taint_property("din_off_by_one"),
            "sabotage din_off_by_one detected: din-only taint at S+2 fails")

    def positive_clean_property(kind):
        ok = True
        for W in (2, 3):
            for S in (1, 2, 3):
                for j in range(W):
                    for stream in (clean_all_one_stream(W),
                                   clean_alt_stream(W),
                                   clean_zero_stream(W)):
                        for l in (0, 1, 2, 3):
                            for t in range(0, 3 * S + 4):
                                circ = obs_value(kind, reset_sync_eval(
                                    stream, t + l, W, S), j)
                                ideal = obs_value(kind, ideal_state(
                                    stream, t, j, False, W), j)
                                if abs(circ - ideal) > ZERO:
                                    ok = False
        return ok

    c.check(positive_clean_property("top"),
            "clean-release zero-error property holds with xTopObs")
    c.check(not positive_clean_property("value"),
            "sabotage known-data-value observer detected: clean-release "
            "zero-error fails")

    return c.finish()


if __name__ == "__main__":
    sys.exit(main())

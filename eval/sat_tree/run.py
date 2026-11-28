#!/usr/bin/env python3
"""Saturation placement in reduction trees: distributed clamps vs one final clamp.

Empirical companion to ``SilicaMine/Approx/SatTree.lean``.  The Lean file proves
that for every non-leaf binary reduction tree ``t`` and bound ``M >= 0``

    |clamp M (evalExact t) - evalExact t| <= |evalSat M t - evalExact t|,

i.e. one clamp after an exact reduction is never worse than clamping at every
internal node.  This script measures how large the difference actually is on
four distributions, four bound sizes ``M = q * max_partial`` and three clamp
placements, using exact decimal arithmetic so that only the clamps -- and not
binary floating-point rounding -- contribute to the error.

Tree shapes (``N = 128`` leaves):

  ``chain``     left fold ``acc = clamp(acc + x)``; 127 clamps
  ``balanced``  recursive pairwise halving, clamp at every node; 127 clamps
  ``wide4``     4-ary wide adders: each 4-input node sums its children exactly
                and clamps once (32 + 8 + 2 + 1 = 43 clamps at N = 128)
  ``final``     exact sum, then a single clamp; 1 clamp
  ``unclamped`` exact sum, no clamp (reference for ``exact`` and ``max_partial``)

The bound is sized from the workload: ``max_partial`` is the largest absolute
value of an internal node of the *unclamped balanced* tree, and
``M = q * max_partial`` for ``q in {0.25, 0.5, 1.0, 2.0}``.  The same ``M`` is
used for every shape of a block, so shape comparisons are not confounded with
bound sizing.  ``q <= 1`` forces saturating addition on at least one node;
``q >= 1`` removes saturation from the balanced and wide4 trees by construction.

Standard library only.  Deterministic: fixed seed, no clock, no network.
Run from the repository root:

    python3 eval/sat_tree/run.py --blocks 5000 --seed 0 --out eval/sat_tree/results
"""

from __future__ import annotations

import argparse
import csv
import math
import random
from array import array
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

# 80 significant decimal digits: 128 summands of <= 17 significant digits sum
# without any rounding, so the reduction is exact and only clamps are measured.
PREC = 80
getcontext().prec = PREC

ZERO = Decimal(0)
Q_VALUES = ("0.25", "0.5", "1.0", "2.0")
Q_DEC = tuple(Decimal(s) for s in Q_VALUES)
SHAPES = ("chain", "balanced", "wide4")
DISTS = ("gaussian", "positive", "heavy_tail", "products")
DIST_DESC = {
    "gaussian": "N(0, 1), mixed signs",
    "positive": "N(2, 0.5), positive-shifted accumulator-style data",
    "heavy_tail": "ratio of two N(0, 1), mixed signs (Cauchy)",
    "products": "products of two N(0, 1), as in a dot product",
}


# ---------------------------------------------------------------------------
# Tree plans
#
# A plan is a list of ``(a, b)`` index pairs evaluated in order.  Leaves occupy
# indices ``0 .. n-1`` and the k-th plan entry is node ``n + k``: one node, one
# clamp.  A single flat evaluator therefore serves every shape, which keeps the
# shape definitions honest -- they differ only in the order of the pairs.
# ---------------------------------------------------------------------------

def _push(plan: list[tuple[int, ...]], indices, n: int) -> int:
    """Append a node summing the values at ``indices``; return its index."""
    plan.append(tuple(indices))
    return n + len(plan) - 1


def build_chain_plan(n: int) -> list[tuple[int, ...]]:
    """Left fold: ``acc = clamp(acc + x)`` for every leaf after the first."""
    plan: list[tuple[int, ...]] = []
    prev = 0
    for i in range(1, n):
        prev = _push(plan, (prev, i), n)
    return plan


def build_balanced_plan(n: int) -> list[tuple[int, ...]]:
    """Recursive pairwise halving with one clamp per internal node."""
    plan: list[tuple[int, ...]] = []
    level = list(range(n))
    while len(level) > 1:
        nxt = []
        for k in range(0, len(level) - 1, 2):
            nxt.append(_push(plan, (level[k], level[k + 1]), n))
        if len(level) % 2:  # odd tail: carry the value up unchanged (unused at N=128)
            nxt.append(level[-1])
        level = nxt
    return plan


def build_wide4_plan(n: int) -> list[tuple[int, ...]]:
    """4-ary reduction: each node sums four children exactly, one clamp.

    A group of four leaves is a wide 4-input adder, not two clamped pairs: at
    ``N = 128`` the balanced tree already clamps at pairs, 4-groups, 8-groups,
    ..., so pairwise-clamped groups would reproduce it bit for bit and the
    shape comparison would be vacuous.  Odd tails are combined pairwise, a
    single leftover is carried up unchanged.
    """
    if n < 4:
        return build_balanced_plan(n)
    plan: list[tuple[int, ...]] = []
    level = list(range(n))
    while len(level) > 1:
        nxt = []
        k = 0
        while k + 4 <= len(level):
            nxt.append(_push(plan, level[k:k + 4], n))
            k += 4
        while k + 2 <= len(level):
            nxt.append(_push(plan, (level[k], level[k + 1]), n))
            k += 2
        if k < len(level):
            nxt.append(level[k])
        level = nxt
    return plan


def build_plans(n: int) -> dict[str, list[tuple[int, ...]]]:
    return {
        "chain": build_chain_plan(n),
        "balanced": build_balanced_plan(n),
        "wide4": build_wide4_plan(n),
    }


# ---------------------------------------------------------------------------
# Evaluation (generic in the number type: Decimal for the run, Fraction for
# the exactness cross-check)
# ---------------------------------------------------------------------------

def eval_plan(plan, leaves, M):
    """Saturating evaluation: clamp at every node.

    Returns ``(value, saturating_clamps, penalty)`` where a clamp counts as
    saturating iff it changes the value, and ``penalty`` is the Lean
    ``SatTree.penalty``: the sum over clamped nodes of ``max 0 (|child_sum| - M)``
    (a 4-ary node contributes one term, like any other clamped node).
    """
    vals = list(leaves)
    neg_m = -M
    sat = 0
    pen = leaves[0] - leaves[0] if leaves else 0  # zero of the operand type
    for node in plan:
        if len(node) == 2:
            s = vals[node[0]] + vals[node[1]]
        else:  # wide 4-input adder: the four inputs are summed exactly
            s = (vals[node[0]] + vals[node[1]]) + (vals[node[2]] + vals[node[3]])
        if s > M:
            v = M
            over = s - M
            sat += 1
        elif s < neg_m:
            v = neg_m
            over = neg_m - s
            sat += 1
        else:
            v = s
            over = 0
        if over:
            pen += over
        vals.append(v)
    return vals[-1], sat, pen


def eval_unclamped(plan, leaves):
    """Exact evaluation: the same additions, no clamping.  Returns all values."""
    vals = list(leaves)
    for node in plan:
        if len(node) == 2:
            vals.append(vals[node[0]] + vals[node[1]])
        else:
            vals.append((vals[node[0]] + vals[node[1]])
                        + (vals[node[2]] + vals[node[3]]))
    return vals


def clamp(M, x):
    """``clamp M x = min (max x (-M)) M``."""
    if x > M:
        return M
    if x < -M:
        return -M
    return x


# ---------------------------------------------------------------------------
# Data
# ---------------------------------------------------------------------------

def make_leaves(dist: str, n: int, rng: random.Random) -> list[float]:
    if dist == "gaussian":
        return [rng.gauss(0.0, 1.0) for _ in range(n)]
    if dist == "positive":
        return [rng.gauss(2.0, 0.5) for _ in range(n)]
    if dist == "heavy_tail":
        out = []
        for _ in range(n):
            while True:
                d = rng.gauss(0.0, 1.0)
                if abs(d) > 1e-6:  # keep the quotient finite and representable
                    break
            out.append(rng.gauss(0.0, 1.0) / d)
        return out
    if dist == "products":
        return [rng.gauss(0.0, 1.0) * rng.gauss(0.0, 1.0) for _ in range(n)]
    raise ValueError("unknown distribution %r" % dist)


def leaves_of(xs: list[float]) -> list[Decimal]:
    """Exact decimal leaves: ``repr`` is the shortest round-tripping decimal."""
    return [Decimal(repr(x)) for x in xs]


# ---------------------------------------------------------------------------
# Statistics (deterministic: nearest-rank percentiles, averaged middle for the
# median)
# ---------------------------------------------------------------------------

def median_sorted(s):
    n = len(s)
    if n == 0:
        return float("nan")
    if n % 2:
        return s[n // 2]
    return 0.5 * (s[n // 2 - 1] + s[n // 2])


def percentile_sorted(s, p):
    if not s:
        return float("nan")
    k = max(1, math.ceil(p * len(s)))
    return s[min(k, len(s)) - 1]


def stats(values) -> tuple[float, float, float]:
    """``(median, p99, max)`` of a sequence of floats; empty gives ``nan``."""
    s = sorted(values)
    if not s:
        return float("nan"), float("nan"), float("nan")
    return median_sorted(s), percentile_sorted(s, 0.99), s[-1]


# ---------------------------------------------------------------------------
# Formatting
# ---------------------------------------------------------------------------

def fmt(x: float) -> str:
    if x != x:
        return "n/a"
    if x == float("inf"):
        return "inf"
    if x == 0.0:
        return "0"
    ax = abs(x)
    if ax >= 1e4 or ax < 1e-3:
        return "%.4e" % x
    return "%.6g" % x


def sci(x: float) -> str:
    if x != x:
        return "n/a"
    if x == float("inf"):
        return "inf"
    return "%.3e" % x


def dec(x) -> str:
    """Compact exact rendering of a Decimal for the targeted tables."""
    if isinstance(x, Decimal):
        if x == x.to_integral_value():
            return str(x.quantize(Decimal(1)))
        return str(+x)
    return str(x)


# ---------------------------------------------------------------------------
# Targeted checks (the Lean witnesses, replayed exactly)
# ---------------------------------------------------------------------------

def targeted_checks() -> list[dict]:
    rows = []
    # The strict witness of `distributed_strictly_worse`:
    # node (node (leaf 10) (leaf -20)) (leaf 10), M = 5.
    w_leaves = [Decimal(10), Decimal(-20), Decimal(10)]
    M = Decimal(5)
    exact = sum(w_leaves, ZERO)
    final_val = clamp(M, exact)  # == 0
    for shape in ("chain", "balanced"):
        plan = build_plans(3)[shape]
        val, sat, pen = eval_plan(plan, w_leaves, M)
        err = abs(val - exact)
        assert val == Decimal(5), "witness %s: distributed %s != 5" % (shape, val)
        assert err == Decimal(5), "witness %s: error %s != 5" % (shape, err)
        assert final_val == exact, "witness: final clamp should be a no-op"
        rows.append({
            "check": "strict_witness",
            "shape": shape,
            "depth": "",
            "M": M,
            "exact": exact,
            "distributed": val,
            "final": final_val,
            "error": err,
            "final_error": abs(final_val - exact),
            "penalty": pen,
            "clamp_ops": len(plan),
            "ok": int(err > 0),
        })
    # The all-ones tree of `penalty_tight_fullTree` at depth d, M = 1: the
    # distributed error equals the accumulated clamp penalty (2^d - 1).
    for d in (2, 4, 8):
        n = 2 ** d
        ones = [Decimal(1)] * n
        M = Decimal(1)
        exact = Decimal(n)
        for shape in SHAPES:
            plan = build_plans(n)[shape]
            val, sat, pen = eval_plan(plan, ones, M)
            err = abs(val - exact)
            tight = (err == pen == Decimal(n - 1))
            assert val == Decimal(1), "ones d=%d %s: sat %s != 1" % (d, shape, val)
            assert tight, ("ones d=%d %s: error %s, penalty %s, expected %d"
                           % (d, shape, err, pen, n - 1))
            rows.append({
                "check": "all_ones_tight",
                "shape": shape,
                "depth": d,
                "M": M,
                "exact": exact,
                "distributed": val,
                "final": Decimal(1),
                "error": err,
                "final_error": abs(Decimal(1) - exact),
                "penalty": pen,
                "clamp_ops": len(plan),
                "ok": int(tight),
            })
    return rows


# ---------------------------------------------------------------------------
# Exactness cross-check: the Decimal run must agree with rational arithmetic
# on the same decimal leaves, bit for bit.
# ---------------------------------------------------------------------------

def fraction_cross_check(dist: str, leaves: list[Decimal], plans, qs) -> int:
    frac_leaves = [Fraction(x) for x in leaves]
    frac_vals = eval_unclamped(plans["balanced"], frac_leaves)
    exact_f = frac_vals[-1]
    max_partial_f = max(abs(v) for v in frac_vals[len(frac_leaves):])
    dec_vals = eval_unclamped(plans["balanced"], leaves)
    exact_d = dec_vals[-1]
    assert Fraction(exact_d) == exact_f, "exact sum is not exact in Decimal"
    checked = 0
    for q in qs:
        M_d = q * max(abs(v) for v in dec_vals[len(leaves):])
        M_f = Fraction(q) * max_partial_f
        assert Fraction(M_d) == M_f, "bound M is not exact in Decimal"
        for shape in SHAPES:
            v_d, s_d, p_d = eval_plan(plans[shape], leaves, M_d)
            v_f, s_f, p_f = eval_plan(plans[shape], frac_leaves, M_f)
            assert Fraction(v_d) == v_f, (
                "%s/%s: Decimal value differs from exact rational" % (dist, shape))
            assert Fraction(p_d) == p_f, (
                "%s/%s: Decimal penalty differs from exact rational" % (dist, shape))
            assert s_d == s_f, "%s/%s: clamp count differs" % (dist, shape)
            checked += 1
    return checked


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main(argv=None) -> int:
    script_dir = Path(__file__).resolve().parent
    repo_root = script_dir.parent.parent
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--blocks", type=int, default=5000,
                    help="blocks per (distribution, q) [5000]")
    ap.add_argument("--seed", type=int, default=0, help="PRNG seed [0]")
    ap.add_argument("--leaves", type=int, default=128,
                    help="summands per block, multiple of 4 [128]")
    ap.add_argument("--out", default=str(script_dir / "results"),
                    help="output directory for CSV files [eval/sat_tree/results]")
    ap.add_argument("--results-md", default=str(script_dir / "results.md"),
                    help="path of the generated Markdown report")
    ap.add_argument("--check-blocks", type=int, default=8,
                    help="blocks per distribution cross-checked in rationals [8]")
    args = ap.parse_args(argv)

    if args.blocks < 1:
        ap.error("--blocks must be positive")
    n = args.leaves
    if n < 4 or n % 4:
        ap.error("--leaves must be a multiple of 4, at least 4")
    if args.check_blocks < 0:
        ap.error("--check-blocks must be non-negative")

    out_dir = Path(args.out)
    if not out_dir.is_absolute():
        out_dir = repo_root / out_dir
    out_dir.mkdir(parents=True, exist_ok=True)
    md_path = Path(args.results_md)
    if not md_path.is_absolute():
        md_path = repo_root / md_path

    plans = build_plans(n)
    clamp_ops = {shape: len(plans[shape]) for shape in SHAPES}
    clamp_ops["final"] = 1
    clamp_ops["unclamped"] = 0
    root = {shape: (n + len(p) - 1 if p else n - 1) for shape, p in plans.items()}

    checks = targeted_checks()

    # Accumulators.  Errors are stored as floats for the percentiles; every
    # comparison and every assertion below runs on exact Decimals.
    err = {}
    ratio = {}
    strict = {}
    sat_sum = {}
    sat_blocks = {}
    final_err = {}
    final_active = {}
    bound_med = {}
    for d in DISTS:
        for q in Q_VALUES:
            final_err[(d, q)] = array("d")
            final_active[(d, q)] = 0
            bound_med[(d, q)] = array("d")
            for s in SHAPES:
                err[(d, q, s)] = array("d")
                ratio[(d, q, s)] = array("d")
                strict[(d, q, s)] = 0
                sat_sum[(d, q, s)] = 0
                sat_blocks[(d, q, s)] = 0

    cross_checked = 0
    degenerate = 0
    blocks_done = 0

    for dist in DISTS:
        rng = random.Random("%d:%s" % (args.seed, dist))
        for b in range(args.blocks):
            xs = make_leaves(dist, n, rng)
            leaves = leaves_of(xs)

            ref = eval_unclamped(plans["balanced"], leaves)
            exact = ref[root["balanced"]]
            max_partial = max(abs(v) for v in ref[n:])
            if max_partial == 0:
                degenerate += 1

            if b < args.check_blocks:
                cross_checked += fraction_cross_check(dist, leaves, plans, Q_DEC)

            for q in Q_DEC:
                qs = str(q)
                M = q * max_partial
                f_err = abs(clamp(M, exact) - exact)
                assert f_err == max(ZERO, abs(exact) - M), (
                    "%s block %d q=%s: final clamp error mismatch" % (dist, b, qs))
                final_err[(dist, qs)].append(float(f_err))
                if f_err > 0:
                    final_active[(dist, qs)] += 1
                bound_med[(dist, qs)].append(float(M))

                for shape in SHAPES:
                    val, sat, pen = eval_plan(plans[shape], leaves, M)
                    e = abs(val - exact)
                    # The theorem: one final clamp is never worse.
                    assert e >= f_err, (
                        "%s block %d q=%s %s: distributed error %s < final error %s"
                        % (dist, b, qs, shape, e, f_err))
                    # The Lean additive bound: error <= accumulated penalty.
                    assert e <= pen, (
                        "%s block %d q=%s %s: error %s exceeds penalty %s"
                        % (dist, b, qs, shape, e, pen))
                    assert sat <= clamp_ops[shape]

                    err[(dist, qs, shape)].append(float(e))
                    if e > f_err:
                        strict[(dist, qs, shape)] += 1
                    if f_err > 0:
                        r = e / f_err
                        assert r >= 1, ("%s block %d q=%s %s: ratio %s < 1"
                                        % (dist, b, qs, shape, r))
                        ratio[(dist, qs, shape)].append(float(r))
                    sat_sum[(dist, qs, shape)] += sat
                    if sat > 0:
                        sat_blocks[(dist, qs, shape)] += 1
                blocks_done += 1

    # ---- structural invariant: a bound sized to the reference peak removes
    # all saturation from trees whose node sums are reference node sums. -------
    if n % 4 == 0 and (n & (n - 1)) == 0:
        for dist in DISTS:
            for shape in ("balanced", "wide4"):
                assert strict[(dist, "1.0", shape)] == 0, (
                    "%s/%s: q=1.0 should not saturate" % (dist, shape))

    # ---- summary CSV -----------------------------------------------------
    summary_path = out_dir / "summary.csv"
    with open(summary_path, "w", newline="") as fh:
        w = csv.writer(fh, lineterminator="\n")
        w.writerow(["distribution", "q", "shape", "leaves", "clamp_ops", "blocks",
                    "err_median", "err_p99", "err_max", "strict_gap_frac",
                    "ratio_median", "ratio_p99", "ratio_max",
                    "mean_saturating_clamps", "sat_block_frac"])
        for dist in DISTS:
            for q in Q_VALUES:
                for shape in SHAPES:
                    med, p99, mx = stats(err[(dist, q, shape)])
                    rmed, rp99, rmx = stats(ratio[(dist, q, shape)])
                    nb = args.blocks
                    w.writerow([dist, q, shape, n, clamp_ops[shape], nb,
                                "%.10g" % med, "%.10g" % p99, "%.10g" % mx,
                                "%.6g" % (strict[(dist, q, shape)] / nb),
                                "%.10g" % rmed, "%.10g" % rp99, "%.10g" % rmx,
                                "%.6g" % (sat_sum[(dist, q, shape)] / nb),
                                "%.6g" % (sat_blocks[(dist, q, shape)] / nb)])

    # ---- baseline CSV (final clamp alone) --------------------------------
    baseline_path = out_dir / "baseline.csv"
    with open(baseline_path, "w", newline="") as fh:
        w = csv.writer(fh, lineterminator="\n")
        w.writerow(["distribution", "q", "blocks", "clamp_ops",
                    "final_err_median", "final_err_p99", "final_err_max",
                    "final_clamp_active_frac", "bound_median"])
        for dist in DISTS:
            for q in Q_VALUES:
                med, p99, mx = stats(final_err[(dist, q)])
                w.writerow([dist, q, args.blocks, 1,
                            "%.10g" % med, "%.10g" % p99, "%.10g" % mx,
                            "%.6g" % (final_active[(dist, q)] / args.blocks),
                            "%.10g" % median_sorted(sorted(bound_med[(dist, q)]))])

    # ---- targeted CSV ----------------------------------------------------
    targeted_path = out_dir / "targeted.csv"
    with open(targeted_path, "w", newline="") as fh:
        w = csv.writer(fh, lineterminator="\n")
        w.writerow(["check", "shape", "depth", "M", "exact", "distributed",
                    "final", "error", "final_error", "penalty", "clamp_ops", "ok"])
        for row in checks:
            w.writerow([row["check"], row["shape"], row["depth"], dec(row["M"]),
                        dec(row["exact"]), dec(row["distributed"]), dec(row["final"]),
                        dec(row["error"]), dec(row["final_error"]),
                        dec(row["penalty"]), row["clamp_ops"], row["ok"]])

    # ---- results.md ------------------------------------------------------
    lines = []
    a = lines.append
    a("# Saturation placement in reduction trees: distributed clamps vs one final clamp")
    a("")
    a("Generated by `eval/sat_tree/run.py`; no number in this file is hand-entered.")
    a("The theory is `SilicaMine/Approx/SatTree.lean` (`final_clamp_optimal`,")
    a("`satTree_error_le_penalty`, `distributed_strictly_worse`,")
    a("`penalty_tight_fullTree`).")
    a("")
    a("## Reproduce")
    a("")
    a("```sh")
    a("python3 eval/sat_tree/run.py --blocks %d --seed %d --out %s"
      % (args.blocks, args.seed, args.out))
    a("```")
    a("")
    a("| parameter | value |")
    a("| --- | --- |")
    a("| blocks per (distribution, q) | %d |" % args.blocks)
    a("| total (block, q) evaluations | %d |" % blocks_done)
    a("| leaves per block | %d |" % n)
    a("| arithmetic | `decimal.Decimal`, precision %d (exact at these magnitudes) |"
      % PREC)
    a("| bound rule | `M = q * max_partial`; `max_partial` is the peak absolute "
      "internal node of the unclamped balanced tree |")
    a("| q values | %s |" % ", ".join(Q_VALUES))
    a("| distributions | %s |" % ", ".join("`%s`" % d for d in DISTS))
    a("| seed | %d |" % args.seed)
    a("")
    a("Distributions, all over %d leaves:" % n)
    a("")
    for d in DISTS:
        a("* `%s` -- %s" % (d, DIST_DESC[d]))
    a("")
    a("Percentiles are nearest-rank; the median averages the two middle order")
    a("statistics.  One bound `M` is used for every shape of a block, so the shape")
    a("columns differ only in clamp placement.")
    a("")
    a("## Trees")
    a("")
    a("| shape | structure | clamps per block |")
    a("| --- | --- | --- |")
    a("| `chain` | left fold, clamp after every add | %d |" % clamp_ops["chain"])
    a("| `balanced` | recursive pairwise halving, clamp at every node | %d |"
      % clamp_ops["balanced"])
    a("| `wide4` | 4-ary wide adders: each node sums its four inputs exactly and "
      "clamps the node output once | %d |" % clamp_ops["wide4"])
    a("| `final` | exact sum, one clamp | 1 |")
    a("| `unclamped` | exact sum, no clamp (reference) | 0 |")
    a("")
    a("`chain` and `balanced` both spend %d clamps on %d leaves, one per internal"
      % (clamp_ops["chain"], n))
    a("node, and differ only in where those clamps sit.  `wide4` spends %d"
      % clamp_ops["wide4"])
    a("clamps -- %d + %d + %d + 1 over the 4-ary levels -- because a 4-input adder"
      % (n // 4, n // 16, n // 64))
    a("registers its output once instead of once per pair.  The in-node pair sums")
    a("are exact by construction: with pairwise clamping a group of four leaves")
    a("would reproduce the balanced tree bit for bit at `N = %d` (whose levels are" % n)
    a("pairs, 4-groups, 8-groups, ...), and the shape comparison would be vacuous.")
    a("")
    if n % 4 == 0 and (n & (n - 1)) == 0:
        a("Every `wide4` node sums an aligned block of `4^k` leaves, which is also a")
        a("`balanced` node; a bound sized to the balanced peak (`q = 1.0`) therefore")
        a("cannot saturate either tree, and the run asserts this for all %d blocks"
          % args.blocks)
        a("of all %d distributions." % len(DISTS))
        a("")

    # ---- validation ------------------------------------------------------
    a("## Checks performed by the run")
    a("")
    a("Every block, every `q`, every shape:")
    a("")
    a("* `distributed_error >= final_clamp_error` (the Lean theorem);")
    a("* `distributed_error <= penalty` (the Lean additive decomposition), with the")
    a("  penalty accumulated as `SatTree.penalty` defines it -- one")
    a("  `max 0 (|s| - M)` per clamped node;")
    a("* `distributed_error / final_clamp_error >= 1` on blocks with nonzero final")
    a("  error (guarded: the ratio is skipped when the final error is 0).")
    a("")
    a("Additional checks:")
    a("")
    a("* `%d` (block, q, shape) tuples recomputed in exact `fractions.Fraction`"
      % cross_checked)
    a("  arithmetic agree with the `Decimal` run on value, penalty and clamp count")
    a("  -- so the 80-digit results are exact, not merely precise;")
    a("* the strict witness `[10, -20, 10]` at `M = 5` gives `5` for `chain` and")
    a("  `balanced` and `0` for the final clamp;")
    a("* the all-ones tree at depths 2, 4, 8 with `M = 1` has distributed error")
    a("  equal to the accumulated penalty (`2^d - 1`) for all three shapes;")
    a("* `q = 1.0` leaves `balanced` and `wide4` error-free on every block.")
    a("")
    if degenerate:
        a("Blocks with `max_partial = 0` (all leaves zero, bound `M = 0`): %d."
          % degenerate)
        a("")

    # ---- headline --------------------------------------------------------
    a("## Median distributed error by shape")
    a("")
    a("Median over %d blocks of `|tree - exact|`; `final` is the one-clamp"
      % args.blocks)
    a("baseline for the same `M`.")
    a("")
    a("| distribution | q | chain | balanced | wide4 | final |")
    a("| --- | --- | --- | --- | --- | --- |")
    for dist in DISTS:
        for q in Q_VALUES:
            cells = [sci(stats(err[(dist, q, s)])[0]) for s in SHAPES]
            cells.append(sci(stats(final_err[(dist, q)])[0]))
            a("| %s | %s | %s |" % (dist, q, " | ".join(cells)))
    a("")

    # ---- per-distribution detail ----------------------------------------
    a("## Detail per distribution")
    a("")
    a("`gap>0` is the fraction of blocks on which the distributed tree is")
    a("strictly worse than the final clamp; `ratio` is `distributed / final` over")
    a("blocks with nonzero final error; `sat/blk` is the mean number of clamps")
    a("that actually changed a value.  Error columns: median / p99 / max.")
    a("")
    a("At `q >= 1` the final clamp never fires (`|exact| <= M`), so the ratio is")
    a("undefined and shown as `n/a`; any nonzero distributed error there is the")
    a("gap itself.  At `q = 0.5` the median ratio is 1 whenever more than half of")
    a("the blocks still fit the bound exactly.")
    a("")
    for dist in DISTS:
        a("### `%s` -- %s" % (dist, DIST_DESC[dist]))
        a("")
        a("| q | shape | err median | err p99 | err max | gap>0 | "
          "ratio med | ratio p99 | ratio max | clamps | sat/blk |")
        a("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
        for q in Q_VALUES:
            for shape in SHAPES + ("final",):
                if shape == "final":
                    med, p99, mx = stats(final_err[(dist, q)])
                    rmed = rp99 = rmx = float("nan")
                    gap = float("nan")
                    sat_mean = final_active[(dist, q)] / args.blocks
                    nclamp = clamp_ops["final"]
                else:
                    med, p99, mx = stats(err[(dist, q, shape)])
                    rmed, rp99, rmx = stats(ratio[(dist, q, shape)])
                    gap = strict[(dist, q, shape)] / args.blocks
                    sat_mean = sat_sum[(dist, q, shape)] / args.blocks
                    nclamp = clamp_ops[shape]
                ratio_cells = ("-", "-", "-") if shape == "final" else (
                    fmt(rmed), fmt(rp99), fmt(rmx))
                a("| %s | `%s` | %s | %s | %s | %s | %s | %s | %s | %d | %.3f |"
                  % (q, shape, sci(med), sci(p99), sci(mx),
                     "-" if shape == "final" else "%.2f%%" % (100.0 * gap),
                     ratio_cells[0], ratio_cells[1], ratio_cells[2],
                     nclamp, sat_mean))
        a("")

    # ---- saturation accounting ------------------------------------------
    a("## Where the clamps actually saturate")
    a("")
    a("Mean number of saturating clamps per block.  `wide4` also has a smaller")
    a("budget (%d clamps versus %d), so read the error tables next to this one."
      % (clamp_ops["wide4"], clamp_ops["chain"]))
    a("")
    a("| distribution | q | chain | balanced | wide4 |")
    a("| --- | --- | --- | --- | --- |")
    for dist in DISTS:
        for q in Q_VALUES:
            cells = ["%.1f" % (sat_sum[(dist, q, s)] / args.blocks) for s in SHAPES]
            a("| %s | %s | %s |" % (dist, q, " | ".join(cells)))
    a("")

    # ---- targeted --------------------------------------------------------
    a("## Targeted checks")
    a("")
    a("### Strict witness: `[10, -20, 10]`, `M = 5`")
    a("")
    a("| shape | M | exact | distributed | final | error | penalty |")
    a("| --- | --- | --- | --- | --- | --- | --- |")
    for row in checks:
        if row["check"] != "strict_witness":
            continue
        a("| `%s` | %s | %s | %s | %s | %s | %s |"
          % (row["shape"], dec(row["M"]), dec(row["exact"]),
             dec(row["distributed"]), dec(row["final"]), dec(row["error"]),
             dec(row["penalty"])))
    a("")
    a("The final clamp is a no-op (exact sum 0 is inside the bound) while any")
    a("distributed tree that clamps the partial sum `-10` to `-5` cannot recover:")
    a("the error `5` equals the single saturating clamp.")
    a("")
    a("### All-ones tightness: `M = 1`, depth `d`")
    a("")
    a("`exact = 2^d`, distributed `= 1`, and the error equals the accumulated")
    a("penalty, so the additive bound `satTree_error_le_penalty` is attained.")
    a("")
    a("| d | leaves | shape | exact | distributed | error | penalty | tight |")
    a("| --- | --- | --- | --- | --- | --- | --- | --- |")
    for row in checks:
        if row["check"] != "all_ones_tight":
            continue
        a("| %d | %s | `%s` | %s | %s | %s | %s | %s |"
          % (row["depth"], dec(row["exact"]), row["shape"], dec(row["exact"]),
             dec(row["distributed"]), dec(row["error"]), dec(row["penalty"]),
             "yes" if row["ok"] else "no"))
    a("")

    # ---- takeaways (computed) -------------------------------------------
    def med_ratio(d, q, s):
        if not ratio[(d, q, s)]:
            return float("nan")
        return stats(ratio[(d, q, s)])[0]

    def p99_ratio(d, q, s):
        if not ratio[(d, q, s)]:
            return float("nan")
        return stats(ratio[(d, q, s)])[1]

    def max_ratio(d, q, s):
        if not ratio[(d, q, s)]:
            return float("nan")
        return stats(ratio[(d, q, s)])[2]

    def med_err(d, q, s):
        return stats(err[(d, q, s)])[0]

    def med_gap_frac(q, s):
        return sum(strict[(d, q, s)] for d in DISTS) / (len(DISTS) * args.blocks)

    def mean_sat(q, s):
        return sum(sat_sum[(d, q, s)] for d in DISTS) / (len(DISTS) * args.blocks)

    a("## What a designer should take away")
    a("")
    a("* Placement, not clamp count, is what the theorem is about: `chain` and")
    a("  `balanced` spend the same %d clamps and still differ.  At `q = 0.5` the"
      % clamp_ops["chain"])
    a("  median `distributed / final` ratio is %s for `chain`, %s for `balanced`"
      % (fmt(sum(med_ratio(d, "0.5", "chain") for d in DISTS) / len(DISTS)),
         fmt(sum(med_ratio(d, "0.5", "balanced") for d in DISTS) / len(DISTS))))
    a("  and %s for `wide4`; the gap is strictly positive on %.1f%%, %.1f%% and"
      % (fmt(sum(med_ratio(d, "0.5", "wide4") for d in DISTS) / len(DISTS)),
         100.0 * med_gap_frac("0.5", "chain"),
         100.0 * med_gap_frac("0.5", "balanced")))
    a("  %.1f%% of blocks respectively." % (100.0 * med_gap_frac("0.5", "wide4")))
    a("* Clamps that never fire are free, so a wide, shallow tree is a better place")
    a("  to put an undersized bound: at `q = 0.5` the chain fires %.1f clamps per"
      % mean_sat("0.5", "chain"))
    a("  block against %.1f for the balanced tree, and its median error is larger"
      % mean_sat("0.5", "balanced"))
    a("  in %d of the %d (distribution, q) cells.  `wide4` reaches the same or a"
      % (sum(1 for d in DISTS for q in Q_VALUES
             if med_err(d, q, "chain") > med_err(d, q, "balanced")),
         len(DISTS) * len(Q_VALUES)))
    a("  smaller error with %d clamps instead of %d: width buys headroom for free"
      % (clamp_ops["wide4"], clamp_ops["balanced"]))
    a("  in this bound, because the 4-input sums it performs exactly are never the")
    a("  nodes that overflow.")
    a("* Sizing the accumulator to the reference peak partial sum (`q = 1`) makes")
    a("  `balanced` and `wide4` exactly error-free on every block -- but only")
    a("  because all of their node sums are also reference node sums.  The chain")
    a("  is still strictly worse on %.2f%% of blocks at `q = 1`, since a prefix sum"
      % (100.0 * med_gap_frac("1.0", "chain")))
    a("  need not be a balanced-tree node: the peak of the *chosen* tree, not of")
    a("  the reference tree, is what has to fit.")
    a("* Margin above the reference peak is not a guarantee either: at `q = 2` the")
    a("  strict-gap fraction is %.2f%% for `chain`, %.2f%% for `balanced` and"
      % (100.0 * med_gap_frac("2.0", "chain"),
         100.0 * med_gap_frac("2.0", "balanced")))
    a("  %.2f%% for `wide4`." % (100.0 * med_gap_frac("2.0", "wide4")))
    a("* On positive-shifted data (mean 2, sd 0.5) the total *is* the peak partial")
    a("  sum, so any `q >= 1` is exact; the penalty only appears when the")
    a("  accumulator is deliberately undersized (`q = 0.25`, `q = 0.5`).  Mixed")
    a("  signs are where the tree shape matters at `q = 1`.")
    a("* An undersized bound on positive data collapses the shapes: at `q = 0.25`")
    a("  the `positive` median error is %s for all three shapes and for the final"
      % sci(med_err("positive", "0.25", "chain")))
    a("  clamp, because every tree saturates its root to `M` and the error is")
    a("  `total - M` regardless of placement.  Shape only matters once some node")
    a("  can still be represented exactly.")
    a("* The Lean theorem predicts the sign of the gap exactly (`>= 0`, equality")
    a("  for the all-ones tree) but not its size.  At `q = 0.25` the p99")
    a("  `distributed / final` ratio is %s for `gaussian`/`chain`, while the worst"
      % fmt(p99_ratio("gaussian", "0.25", "chain")))
    a("  block reaches %s for `heavy_tail`/`chain`: a cost model needs the"
      % fmt(max_ratio("heavy_tail", "0.25", "chain")))
    a("  reduction shape and the workload tail, not just a clamp count.")
    a("")

    md_path.write_text("\n".join(lines) + "\n")

    # ---- stdout summary --------------------------------------------------
    print("wrote %s" % summary_path)
    print("wrote %s" % baseline_path)
    print("wrote %s" % targeted_path)
    print("wrote %s" % md_path)
    print("median distributed error at q=0.5 (|tree-exact|):")
    for d in DISTS:
        print("  %-11s chain=%s balanced=%s wide4=%s final=%s"
              % (d, sci(stats(err[(d, "0.5", "chain")])[0]),
                 sci(stats(err[(d, "0.5", "balanced")])[0]),
                 sci(stats(err[(d, "0.5", "wide4")])[0]),
                 sci(stats(final_err[(d, "0.5")])[0])))
    print("strict-gap fraction at q=0.25 / 0.5 / 1.0 (chain):")
    for d in DISTS:
        print("  %-11s %s" % (d, " ".join(
            "%.3f" % (strict[(d, q, "chain")] / args.blocks)
            for q in ("0.25", "0.5", "1.0"))))
    print("blocks=%d leaves=%d q=%s seed=%d (block,q) evaluations=%d"
          % (args.blocks, n, "/".join(Q_VALUES), args.seed, blocks_done))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

# Saturation placement in reduction trees (`eval/sat_tree`)

Empirical companion to the Lean theory in `SilicaMine/Approx/SatTree.lean`.
The formal results are qualitative or worst-case:

* `final_clamp_optimal` — one clamp after an exact reduction is never worse
  than clamping at every internal node;
* `distributed_strictly_worse` — the inequality is strict for an explicit tree
  (`[10, -20, 10]` at `M = 5`);
* `satTree_error_le_penalty` — the distributed error is at most the accumulated
  clamp penalty;
* `penalty_tight_fullTree` — the all-ones tree attains that bound with equality.

This evaluation supplies the quantitative half: how large the gap between
distributed saturation and a final clamp actually is, for several reduction
shapes, bound sizes and data distributions.

## Reproduce (gate)

From the repository root:

```sh
python3 eval/sat_tree/run.py --blocks 5000 --seed 0 --out eval/sat_tree/results
```

Exit status is `0` and the run takes about 13 s on a 4-core host.  Paths are
resolved from `__file__`, so the command also works from another directory.
Re-running with the same seed reproduces byte-identical CSVs and Markdown.

Output tail of the gate run:

```text
wrote eval/sat_tree/results/summary.csv
wrote eval/sat_tree/results/baseline.csv
wrote eval/sat_tree/results/targeted.csv
wrote eval/sat_tree/results.md
median distributed error at q=0.5 (|tree-exact|):
  gaussian    chain=6.395e+00 balanced=4.837e+00 wide4=4.630e+00 final=2.794e+00
  positive    chain=1.279e+02 balanced=1.279e+02 wide4=1.279e+02 final=1.279e+02
  heavy_tail  chain=8.303e+01 balanced=8.124e+01 wide4=7.921e+01 final=5.251e+01
  products    chain=6.243e+00 balanced=4.991e+00 wide4=4.670e+00 final=2.777e+00
strict-gap fraction at q=0.25 / 0.5 / 1.0 (chain):
  gaussian    0.857 0.909 0.757
  positive    0.000 0.000 0.000
  heavy_tail  0.898 0.910 0.591
  products    0.854 0.902 0.720
blocks=5000 leaves=128 q=0.25/0.5/1.0/2.0 seed=0 (block,q) evaluations=80000
```

## Files

| path | content |
| --- | --- |
| `eval/sat_tree/run.py` | tree plans, exact evaluator, generators, statistics, CLI |
| `eval/sat_tree/results.md` | generated tables, targeted checks and design takeaways |
| `eval/sat_tree/results/summary.csv` | per (distribution, q, shape): error median/p99/max, strict-gap fraction, ratio median/p99/max, clamp count, mean saturating clamps |
| `eval/sat_tree/results/baseline.csv` | the final-clamp-only baseline: error statistics, fraction of blocks where the clamp fires, median bound |
| `eval/sat_tree/results/targeted.csv` | the strict witness and the all-ones tightness rows |

## What is measured

**Arithmetic.** Every reduction runs on `decimal.Decimal` at precision 80.
Leaves are the shortest round-tripping decimal of a float, so 128 summands add
without any rounding: the only deviation from the exact sum comes from the
clamps themselves.  A sample of blocks is additionally recomputed with
`fractions.Fraction` and must agree bit for bit on value, penalty and clamp
count.

**Trees.** `N = 128` leaves per block:

| shape | structure | clamps |
| --- | --- | --- |
| `chain` | left fold `acc = clamp(acc + x)` | 127 |
| `balanced` | recursive pairwise halving, clamp at every node | 127 |
| `wide4` | 4-ary wide adders: each node sums four inputs exactly, clamps once | 43 |
| `final` | exact sum, then one clamp | 1 |
| `unclamped` | exact sum, no clamp (reference) | 0 |

`chain` and `balanced` hold the clamp count fixed and vary only placement.
`wide4` is a genuinely 4-ary tree: with pairwise clamping inside each group of
four it would reproduce the balanced tree bit for bit at `N = 128` (whose levels
are pairs, 4-groups, 8-groups, ...), so the in-node sums are wide, and only the
node outputs are clamped.

**Bound.** `max_partial` is the largest absolute value of an internal node of
the *unclamped balanced* reference tree, and `M = q * max_partial` for
`q in {0.25, 0.5, 1.0, 2.0}`.  This mimics sizing an accumulator for the
workload: `q <= 1` forces at least one node to saturate, `q = 2` leaves margin.
The same `M` is used for every shape of a block, so shape comparisons are not
confounded with bound sizing.

**Distributions** (5,000 blocks each): `gaussian` (`N(0,1)`), `positive`
(`N(2, 0.5)`, positive-shifted accumulator data; about 4e-5 of leaves are
negative), `heavy_tail` (ratio of two standard normals, i.e. Cauchy),
`products` (products of two standard normals, as in a dot product).

**Metrics** per block, shape and `q`: distributed error `|tree - exact|`, final
error `|clamp(exact) - exact|`, the gap (asserted `>= 0`), clamp operations
applied, the saturating subset of them, the fraction of blocks with a strictly
positive gap, and `distributed / final` (median, p99, max) over blocks with a
nonzero final error.

## Headline numbers

Median distributed error `|tree - exact|`; `final` is the one-clamp baseline for
the same bound.  Full tables (p99, max, ratios, clamp counts) are in
`eval/sat_tree/results.md`.

| distribution | q | chain | balanced | wide4 | final |
| --- | --- | --- | --- | --- | --- |
| gaussian | 0.5 | 6.395 | 4.837 | 4.630 | 2.794 |
| positive | 0.5 | 127.9 | 127.9 | 127.9 | 127.9 |
| heavy_tail | 0.5 | 83.03 | 81.24 | 79.21 | 52.51 |
| products | 0.5 | 6.243 | 4.991 | 4.670 | 2.777 |
| gaussian | 1.0 | 1.450 | 0 | 0 | 0 |
| heavy_tail | 1.0 | 2.218 | 0 | 0 | 0 |
| products | 1.0 | 1.132 | 0 | 0 | 0 |

At `q = 1` the final clamp never fires, so every nonzero entry in those rows is
pure gap.

## Checks performed by the run

Every block, `q` and shape:

1. `distributed_error >= final_clamp_error` (the Lean theorem);
2. `distributed_error <= penalty`, with the penalty accumulated as
   `SatTree.penalty` defines it (one `max 0 (|s| - M)` per clamped node);
3. `distributed_error / final_clamp_error >= 1` whenever the final error is
   nonzero (the ratio is skipped on zero, not divided by it).

Targeted checks, all asserted:

* the strict witness `[10, -20, 10]` at `M = 5` gives `5` for `chain` and
  `balanced` and `0` for the final clamp — the value and the error match the
  Lean witness, and the error equals the single clamp's penalty;
* the all-ones tree at depths 2, 4, 8 with `M = 1` has distributed value `1`,
  exact value `2^d`, and error equal to the accumulated penalty `2^d - 1`, for
  all three shapes (`penalty_tight_fullTree`);
* a bound sized to the reference peak (`q = 1.0`) is error-free for `balanced`
  and `wide4` on every block, since each of their node sums is a reference node
  sum.

Note that a 4-ary node is not literally an instance of the binary Lean tree, but
its error still obeys the same triangle argument, and `final_clamp_optimal` only
needs the root to be clamped.  The run checks the resulting inequality on every
block rather than assuming the transfer.

## What a designer should take away

* **Placement is the variable the theorem is about, and it is worth about a
  factor of 1.3 in the median.**  At `q = 0.5` the median
  `distributed / final` ratio is 1.26 for the chain against 1.01 for the
  balanced tree, with a strictly positive gap on 68% versus 46% of blocks.
* **Put a tight bound in a wide, shallow tree.**  At `q = 0.5` the chain fires
  25.9 clamps per block and the balanced tree 4.4; the 4-ary tree matches the
  balanced error with 43 clamps instead of 127.  Width buys headroom because
  the sums it forms exactly are never the nodes that overflow.
* **`M` equal to the reference peak is not shape-independent.**  At `q = 1` the
  balanced and 4-ary trees are exact, but the chain is still strictly worse on
  52% of blocks overall (59-76% on mixed-sign data): a prefix sum need not be a
  balanced node, so the peak of the *chosen* tree is what must fit.
* **Margin is not a substitute for shape.**  At `q = 2` the chain still has a
  nonzero gap on 0.28% of blocks, while the other shapes are clean.
* **The gap is heavy-tailed.**  At `q = 0.25` the p99 `distributed / final`
  ratio is 23.5 for `gaussian`/chain but the worst block reaches 274.6 for
  `heavy_tail`/chain, so a cost model needs the workload tail and the reduction
  shape, not just a clamp count.
* **Undersizing collapses the shapes on positive-shifted data.**  For
  `positive` inputs at `q = 0.25` every tree and the final clamp give the same
  median error (`total - M`): once the root saturates to `M`, placement stops
  mattering.  Mixed-sign data is where the choice of tree shows up.

## Scope

Synthetic inputs only; no RTL, no area or timing model.  `M` is derived from the
reference peak partial sum rather than from a real accumulator width, and the
distributions are stationary and i.i.d.  The claim supported here is comparative
(same inputs, same bound, different clamp placement), not an absolute error
budget for a fabricated design.

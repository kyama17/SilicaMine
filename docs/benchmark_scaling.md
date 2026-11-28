# `bv_decide` scaling vs arbitrary-width inductive proofs

Generated: 2026-11-28T16:37:06+09:00  
Commit: `d88c93f`  
Lean: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`  
Host: `Linux-6.8.0-149-generic-x86_64-with-glibc2.39` (4 logical CPUs)  
Repeats per measurement: 3 (minimum reported)  
Per-case timeout: 300 s

## Method

Every `bv_decide` entry is a **fresh `lake env lean` process** on a
temporary file outside `SilicaMine/`, importing `Std.Tactic.BVDecide` plus
the Mathlib-free `RippleCarryAdder` / `PrefixAdder` modules.

* **baseline** = same prelude (imports + the two bridge lemmas), no theorem.
* **suite** = all five fixed-width obligations in one file.
* **total** = wall-clock time of `lake env lean` for that file.
* **proof** = `max(total - baseline, 0)`, i.e. the isolated cost of the
  `bv_decide`/`simp` proofs plus their LRAT certificate checks.

Each measurement is repeated and the **minimum** is reported.  Process
startup and olean loading cost about 2.5 s on this machine; that constant
is removed by the baseline.  Individual proofs below roughly 0.05 s are at
the noise floor of the subtraction, which is why the aggregated suite is
the primary scaling signal and the per-property table is supplementary.

The `∀ W` rows are fresh elaborations of the actual source modules that
contain `rca_eq_add` and `prefixAdder_eq_rca`. Those proofs are
width-independent: the same proof covers every `W`, so there is no
per-width measurement to take.

All numbers below were produced by this run; the script contains no
hard-coded timings.

## Aggregate fixed-width suite (primary result)

| W | baseline (s) | suite total (s) | suite proof (s) |
|---|---|---|---|
| 4 | 2.390 | 2.669 | 0.2790 |
| 8 | 2.336 | 2.705 | 0.3690 |
| 16 | 2.332 | 2.818 | 0.4864 |
| 32 | 2.327 | 3.362 | 1.035 |
| 64 | 2.377 | 4.603 | 2.226 |

## Per-property measurements (supplementary)

Cells are total wall-clock seconds.  Every value includes the ~2.4 s
startup/import baseline, so small differences at low widths are mostly
noise; the width-dependent part is the excess over that baseline.

| W | add_comm | add_assoc | mul_double | rca_sum | prefix_sum |
|---|---|---|---|---|---|
| 4 | 2.352 | 2.319 | 2.519 | 2.389 | 2.399 |
| 8 | 2.360 | 2.303 | 2.322 | 2.446 | 2.522 |
| 16 | 2.327 | 2.393 | 2.346 | 2.542 | 2.627 |
| 32 | 2.298 | 2.465 | 2.380 | 2.888 | 2.878 |
| 64 | 2.314 | 2.595 | 2.267 | 3.643 | 3.500 |

## Arbitrary-width inductive proofs (width-independent)

| Module | Wall (s) | What one proof covers |
|---|---|---|
| `SilicaMine/Arithmetic/RippleCarryAdder.lean` | 2.511 | `rca_eq_add` (and `rca_toNat`, `rca_cout_iff`, `rca_comm`): one proof for every `W` |
| `SilicaMine/Arithmetic/PrefixAdder.lean` | 2.559 | `prefixAdder_eq_rca`, `prefixAdder_eq_add`: one proof for every `W` |

## Scaling summary

Growth from W=4 to W=64:

| Metric | W=4 total (s) | W=64 total (s) | growth |
|---|---|---|---|
| suite (all five obligations) | 2.669 | 4.603 | 1.72× |
| add_comm | 2.352 | 2.314 | 0.98× |
| add_assoc | 2.319 | 2.595 | 1.12× |
| mul_double | 2.519 | 2.267 | 0.90× |
| rca_sum | 2.389 | 3.643 | 1.53× |
| prefix_sum | 2.399 | 3.500 | 1.46× |

Because every row includes the same ~2.4 s startup/import baseline,
growth in the suite total is damped; the isolated proof cost is the
suite **proof** column above.

Isolated suite proof time grows from 0.2790 s at W=4 to 2.226 s at W=64 (**7.98×**): the bit-blasted
circuit and its SAT/LRAT certificate do grow with the number of bits.
The `∀ W` inductive proofs, by contrast, have **constant** cost
independent of the width: the same `rca_eq_add` /
`prefixAdder_eq_rca` derivation is checked once and covers every `W`.

Simple identities such as `add_comm` and `mul_double` stay near the
noise floor at every width; the measured growth is concentrated in
the adder-family obligations whose bit-blasted circuit scales with W.

Aggregate isolated proof time across all measured widths:

| Approach | Total (s) | Covers |
|---|---|---|
| `bv_decide` suite, widths [4, 8, 16, 32, 64] | 4.396 | one proof per width |
| Inductive `RippleCarryAdder.lean` + `PrefixAdder.lean` | 5.070 | all `W`, one proof each |

These totals are not a like-for-like price comparison: the `bv_decide`
column stops at the largest measured width and needs one more proof for
every new width, whereas the inductive cost is paid once and then
covers all widths simultaneously.

## Reproduce

```bash
export PATH="$HOME/.elan/bin:$PATH"
python3 scripts/benchmark_scaling.py
```

Useful options: `--widths 4,8,16,32,64`, `--repeats 3`, `--timeout 600`.

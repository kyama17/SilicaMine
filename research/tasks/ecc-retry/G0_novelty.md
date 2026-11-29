# G0 novelty check: `ecc-retry` — ECC retry reliability × deadline

- **Task id**: `ecc-retry` (issue [#8](https://github.com/kyama17/SilicaMine/issues/8))
- **Date**: 2026-11-29
- **Source**: issue #8 "[theme] ECC リトライの信頼性×期限契約"
- **Stage-1 survey**: [issue comment 7250798361](https://github.com/kyama17/SilicaMine/issues/8#issuecomment-7250798361)
- **Stage-1 re-scope** (the thing this G0 tests): `Pr[success ∧ latency ≤ D]` with
  per-level failure `p_i` and cumulative cost `C_k`, residual
  `∏ p_i + Σ_{C_i>D} (∏_{j<i} p_j)(1−p_i)`, and
  `R* = Nat.findGreatest (fun k => C_k ≤ D) n`.

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **KILL** — the joint quantity collapses to a product over the deadline-feasible prefix |
| Duplicate? | No exact prior theorem (§5), so the kill is **not** a `DUPLICATE`; it is the issue's own kill criterion firing (§2.4) |
| Mathematical novelty | **None**: the identity is the independence factorisation of a finite product measure |
| Artifact novelty | none worth a Stage 3: the mechanised part is a 40-line `Finset` computation (§8) |
| Proceed to Stage 3? | **No** — leave #8 at `stage:2-novelty`, recommend close |
| Successor | a *different* claim: deadline-feasible retry-**set** selection is 0/1 knapsack (§7); belongs in a new issue, not in #8 |

The Stage-1 comment already noticed that the deadline "enters the support of
the sum, not the exponent", and wrote the residual as
`∏ p_i + Σ_{C_i>D} (∏_{j<i} p_j)(1−p_i)`.
That expression is **identically `∏_{i<R*} p_i`** (a telescoping product), i.e.
the naive bound at the *effective* retry count.  The "late-success mass" is not
new mass; it is the rest of the telescoping.  So the deadline does not create a
joint distribution — it **truncates the index set of a plain product**.

## 2. The collapse

### 2.1 Model (frozen for the record)

```
p_i ∈ [0,1]     per-attempt failure probability, i.i.d.-style independence (A1)
c_i ∈ ℕ         deterministic cost of attempt i (cycles), monotone cumulative
prefixCost k    = Σ_{i<k} c_i            (0 for k = 0)
latency(ω)      = Σ_{i≤firstSuccess(ω)} c_i
success by D    = ∃ i, attempt i succeeds ∧ prefixCost (i+1) ≤ D
R*              = max { k ≤ n : prefixCost k ≤ D }   (Nat.findGreatest)
```

Assumptions, stated explicitly:

- **(A1) independence**: the success indicators of the retry levels are
  independent with `Pr[fail_i] = p_i`.  This is a *modelling assumption*, not a
  theorem: a NAND read retry re-reads the same page, so real levels are
  correlated and `p_i` is at best a conditional (per-page noise class) rate.
  The identity below is therefore an **upper bound on reliability** (optimistic),
  which is exactly what a contract must not silently do.
- **(A2) deterministic latency**: `c_i` is the datasheet/WCET cost of level `i`;
  the ONFI hook is `read_poll_wcet` with
  `c_i = issueCycles p + p.tR + (poll − 1) + dataCycles p` (constant in `i`
  unless level-dependent `tR` is used).
- **(A3) prefix policy**: levels `0,1,2,…` are attempted in order and the
  controller stops at the first success.
- **(A4) late success is a miss**: an attempt that succeeds after `D` does not
  count.  This is the only place the deadline acts.

### 2.2 The theorem that kills it

```lean
theorem ecc_deadline_reliability (p : ℕ → ℝ) (c : ℕ → ℕ) (n D : ℕ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    successByDeadline p c n D
      = 1 - ∏ i ∈ Finset.range (deadlineLevels c D n), p i
```

with `deadlineLevels c D n = Nat.findGreatest (fun k => k ≤ n ∧ prefixCost c k ≤ D) n`
(statements typechecked, `lake env lean`, 2026-11-29; see §8).

The right-hand side is **the naive `p^{R+1}` bound at `R + 1 = R*`**, with no
extra term.  Equivalently the residual is

```lean
theorem ecc_deadline_residual ... :
    1 - successByDeadline p c n D
      = ∏ i ∈ Finset.range (deadlineLevels c D n), p i
```

and the Stage-1 formula is the same number:

```
∏_{i<n} p_i + Σ_{i=R*}^{n-1} (∏_{j<i} p_j)(1−p_i)  =  ∏_{i<R*} p_i
```

(the bracket `∏_{i≥R*} p_i + Σ_{i≥R*} (∏_{R*≤j<i} p_j)(1−p_i)` telescopes to 1).
Checked by exhaustive enumeration over `Fin n → Bool` for 200 random
`(n ≤ 6, p_i ∈ {0.1,…,0.9}, c_i ∈ [1,10], D ∈ [0,30])`: the brute-force joint
probability equals `1 − ∏_{i<R*} p_i` and equals the Stage-1 residual in every
case.

### 2.3 The naive bound is not merely loose — it is on the wrong side

Stage 1 flagged the naive contract as a *conjunction*.  It is worse: as a
**deadline**-reliability claim the direction is wrong.  Since `R* ≤ n` and
`p_i ≤ 1`, `∏_{i<n} p_i ≤ ∏_{i<R*} p_i`, so

```
Pr[fail by D] = ∏_{i<R*} p_i  ≥  p^{R+1}      (even for constant p)
```

with equality only when every configured level fits the deadline.  Concretely,
`p = 1/10`, `c_i = 10`, `D = 10`, `n = 8`:

| quantity | value |
| --- | --- |
| true `Pr[fail by 10]` | `1/10` |
| naive `p^{R+1}` with `R+1 = n` | `10⁻⁸` |
| ratio | `10⁷` |

Adding retries beyond the deadline makes the naive bound *better* while the true
deadline failure probability does not move at all.  A contract that reports
`p^{R+1}` for a deadline is therefore unsound by an unbounded factor, and the
"two independent facts" reading of the issue is the optimistic one.

### 2.4 With the repository's own cost model the collapse is literal

`read_poll_wcet` gives one constant per-attempt bound
`c = issueCycles p + p.tR + (poll − 1) + dataCycles p`.  Then
`prefixCost (fun _ => c) k = k * c` and

```
R* = min n (D / c)
```

so the headline is `Pr[uncorrectable by D] = p ^ (min n (D / c))` — the issue's
own formula, with the number of attempts `R + 1` chosen as `min n (⌊D/c⌋)`
(i.e. `R = ⌊D/c⌋ − 1`).  The "joint" theorem is the
instantiation `R := D / c` of the naive one plus `Nat.div_mul_le_self`.  The
issue's kill criterion ("`p` と独立性を仮定すると定理が算術だけになり、既存の
`OnfiTiming` の系に退化するなら中止") fires exactly here: the timing half is
`programLoop_eq` / `read_poll_wcet`, the probability half is a product, and the
only new lemma is `Nat.findGreatest` packaging.

Per-level costs `c_i` (level-dependent `tR`) do not rescue it: they only change
*which* prefix is taken, and §2.2 says the answer is still a product.

## 3. Why each non-arithmetic candidate fails

The Stage-2 handoff allowed two escapes: a busy-time CDF, or `p_i` derived from
`CodeErrRate`.  Both were tested.

### 3.1 Busy-time CDF (`c_i` random, `Pr[Σ c ≤ D]`)

Make `c_i` a random variable with a finite-support law, independent across
levels.  Then the first-success partition gives

```
Pr[success ∧ latency ≤ D] = Σ_{i<n} (∏_{j<i} p_j)(1−p_i) · F_i(D),
F_i(D) = Pr[Σ_{j≤i} ℓ_j ≤ D]          (a convolution of the busy-time laws)
```

This does **not** telescope: `F_i` is nondecreasing, so the late-success mass
survives.  But:

1. the identity is the *definition* of the first-success partition of a product
   measure — in Lean it is `Finset.prod_univ_sum` (marginalise the untried
   levels) plus a `Finset.sum` reindexing.  No inequality is involved;
2. the only deadline-reliability *bound* it yields is the union bound
   `Pr[fail by D] ≤ ∏_{i<n} p_i + Pr[Σ_{i<n} ℓ_i > D]`, and
   `Pr[Σ ℓ > D]` is then bounded by Markov/Hoeffding — both already in Mathlib
   (and the tail layer is already claimed by #5's theme);
3. the exact success probability is **monotone in `n`** (the event for prefix
   `n+1` contains the event for prefix `n`), so there is no retry-count
   selection theorem: more levels is always weakly better.  The knapsack
   structure only appears for *set* policies (§7), which is a different claim.

So the CDF version converts "truncated product" into "sum over prefixes weighted
by a convolution", i.e. it makes the statement longer, not deeper: the
probability content is still the independence factorisation, and the timing
content is a CDF that the contract has to *assume* (there is no measured
busy-time law in the repository, and inventing one would be a modelling axiom,
not a theorem).

### 3.2 `p_i` from `CodeErrRate`

`infotheo` (Coq, `information_theory/channel_code.v`) defines
`CodeErrRate W c` as a single-shot decoding error rate, with
`ML_smallest_err_rate`, `mdd_err_cor` and the converse bound in
`success_decode_bound.v`.  All of them are functions of `(W, c)` — a channel and
a code — with **no time parameter**.  To obtain a *deadline-conditioned* `p_i`
one would have to model a decoder whose error rate depends on an allotted time
budget (`p_i(t)`, antitone).  That is:

- a new, unproven modelling assumption (no datasheet or paper in the survey
  gives `p_i(t)`; retry levels change the reference voltages / soft-decision
  resolution, not a time budget);
- a different, much larger task (decoder semantics + code family + channel),
  and `infotheo` is Coq, not a Lean dependency of this repository;
- and even with `p_i(t)` assumed, the joint statement is again a product/prefix
  sum, with the time budget as an extra index.

No falsifier is claimed here: this route is *unexplored*, not *refuted*.  It is
out of scope for #8 because it changes the object from "retry ladder" to
"time-budgeted decoder", and it would need its own G0.

## 4. Query log (2026-11-29)

| # | Source | Query | Result |
| --- | --- | --- | --- |
| 1 | `scripts/mine_map.py check --external` | `ECC retry deadline reliability latency contract` | `SIMILAR_EXISTS` (exit 12); related: `spec_onfi_timing` (the timing half, already ours), `approx_anytime_refinement` (deadline index, already ours). No probability×latency contract |
| 2 | arXiv API | `all:"read retry" AND all:"ECC"` | 2 hits: `2104.09611`, `2012.12178` (Park et al., read-retry latency optimisation, measurement only) |
| 3 | arXiv API | `all:"error correction" AND all:"retry" AND all:"deadline"` | **0 hits** |
| 4 | arXiv API | `all:"NAND" AND all:"read retry"` | same 2 measurement papers |
| 5 | arXiv API | `all:"decoding" AND all:"retry" AND all:"deadline" AND all:"latency"` | **0 hits** |
| 6 | arXiv API | `all:"probabilistic worst-case execution time" AND all:"retry"` | **0 hits** |
| 7 | OpenAlex | 4 queries (`ECC read retry reliability deadline`, `NAND read retry worst case latency`, `error correction retry`, `probabilistic WCET`) | **HTTP 429 on every attempt** (IP-level rate limit, retried with backoff). Stage-1's OpenAlex pass is cited instead; not re-verified here |
| 8 | Crossref | `NAND flash read retry ECC latency reliability` | 8 hits, all measurement / voltage-table / DNN-prediction papers (e.g. `10.1016/j.microrel.2022.114509`, `10.1145/3770743.3804369`); no contract |
| 9 | Crossref | `probabilistic worst-case execution time error correction code retry` | pWCET / faulty-cache WCET only (`10.1007/s11241-014-9212-x`, `10.1145/2516821.2516842`); no ECC, no retry |
| 10 | Crossref DOI resolution | the 10 DOIs in §5 | all 10 resolve; titles/venues match the Stage-1 table (`10.1109/TCAD.2022.3191256` is 2023, `10.1145/3760259` is 2025) |
| 11 | GitHub code search | `"read retry" language:Lean` | 3 hits, all unrelated (neural-reversi thread split, eggshell page DB) |
| 12 | GitHub code search | `"ECC" "deadline" language:Lean` | 31 hits; inspected top: `nodecode-ai/nodecode` `proofs/RetryLadder.lean` (HTTP provider retry budget, deterministic, no probability), `michael-denyer/pstack-claude` `lean/Model/WatchPoll.lean` (poll/backoff arithmetic, no probability), `resonatehq/resonate` (durable-execution specs) — **none is a probabilistic deadline-reliability theorem** |
| 13 | GitHub code search | `"CodeErrRate"` | 29 hits, 12 repos; only `affeldt-aist/infotheo` is a formalisation (the rest are word matches / math-comp corpus). `language:Lean` → **0** |
| 14 | GitHub code search | `"probabilistic WCET" language:Coq` | **0** |
| 15 | GitHub (infotheo tree) | `information_theory/channel_code.v`, `success_decode_bound.v` | `CodeErrRate`, `scha`, `success_bound`, `typed_success_bound` — single-shot, no retry/time/deadline |
| 16 | GitHub code search | `"NAND flash" language:Lean` | **0** |

Not covered: IEEE Xplore full text (paywalled), ACM DL full text.  The DOI-level
metadata is verified through Crossref, and the two "closest" conference papers
(SIES'17, CoDIT'24) are abstracted from their titles/abstracts only.

## 5. Prior art

| Work | Venue / year | id | What it gives | What is still missing |
| --- | --- | --- | --- | --- |
| Park et al., *Reducing SSD Read Latency by Optimizing Read-Retry* | ASPLOS'21 | `10.1145/3445814.3446719`, arXiv:2104.09611 | measured read-retry ladder, PR²/AR² latency reduction | no probability model, no contract |
| *Improving 3-D NAND SSD Read Performance by Parallelizing Read-Retry* | IEEE TCAD 2023 | `10.1109/TCAD.2022.3191256` | pipelined consecutive retries | measurement/heuristic |
| *Exploiting LDPC Syndrome for Multidimensional Hard-Decoding Read Retry* | ACM TECS 2025 | `10.1145/3760259` | syndrome-guided retry-level selection | heuristic; deadline not modelled |
| Cai et al., *Errors in Flash-Memory-Based Solid-State Drives* | Proc. IEEE 2017 | `10.1109/JPROC.2017.2713127` | ECC/retry/recovery survey | no formal contract |
| *Probabilistic Worst-Case Timing Analysis* (survey) | ACM CSUR 2019 | `10.1145/3301283` | pWCET definitions, CDF-based execution-time models | no ECC, no retry |
| PROSA | ECRTS 2016 | `10.1109/ECRTS.2016.28` | Coq schedulability, deterministic | no faults, no probability |
| TWA in Coq | RTSS 2018 | `10.1109/RTSS.2018.00039` | Coq weakly-hard analysis | deterministic |
| SIES'17 / CoDIT'24 | 2017 / 2024 | `10.1109/SIES.2017.7993392`, `10.1109/CoDIT62066.2024.10708239` | probabilistic schedulability under abstract fault models | abstract faults, not ECC/retry ladders |
| Affeldt et al., infotheo | JAR 2013 / 2020 | `10.1007/s10817-013-9298-1`, `10.1007/s10817-019-09538-8` | `CodeErrRate`, `ML_smallest_err_rate`, `mdd_err_cor`, `success_bound` | **single-shot decoding only**; no retry, latency or deadline |
| SilicaMine `Spec.OnfiTiming` | this repo | `read_poll_wcet`, `programLoop_eq`, `program_retry_wcet` | deterministic retry WCET `(r+1)·attempt` | no probability |

**Falsifier** (the statement that would have made this a `DUPLICATE`): a
machine-checked theorem in which the deadline changes the *distribution* of the
outcome rather than truncating the index set — e.g. a busy-time CDF convolved
with per-level decoding error, or `p_i` proved monotone from a time-budgeted
decoder.  Not found.  So the kill below is **not** a novelty failure; it is the
issue's own kill criterion.

## 6. What the frozen (killed) contract would have been

Freezing it is useful only so that nobody re-derives it.  The statement is in
`contract.json` and `blueprint.md`:

```
successByDeadline p c n D = 1 − ∏_{i < deadlineLevels c D n} p_i
1 − successByDeadline p c n D = ∏_{i < deadlineLevels c D n} p_i
deadlineLevels c D n ≤ n,  prefixCost c (deadlineLevels c D n) ≤ D
D₁ ≤ D₂ → deadlineLevels c D₁ n ≤ deadlineLevels c D₂ n
(∃ k ≤ n, prefixCost c k ≤ D ∧ ∏_{i<k} p_i ≤ η) ↔ (… at k = deadlineLevels c D n)
```

All six are arithmetic: `Nat.findGreatest_spec`, `Nat.le_findGreatest`,
`Nat.findGreatest_le`, `Finset.prod_le_prod`, `Finset.prod_nonneg`.  The last
one is the Stage-1 "`R*` optimality" lemma, and it is simply "the largest
feasible `k` minimises a nonincreasing product" — no exchange argument, no
monotonicity of a probability in a policy, nothing to discover.

## 7. The one surviving direction (a *new* issue, not #8)

If the retry **order/set** is free, the object changes.  For a set `S` of levels
with `Σ_{i∈S} c_i ≤ D`, every attempt in `S` finishes by `D`, so

```
Pr[success ∧ latency ≤ D] = 1 − ∏_{i∈S} p_i        (order-independent)
```

and choosing `S` is exactly **0/1 knapsack**: maximise `Σ_{i∈S} log (1/p_i)`
subject to `Σ_{i∈S} c_i ≤ D`.  The issue's `R*` (largest feasible prefix) is a
feasible but generally **strictly suboptimal** policy — even after sorting by
cost:

| levels | `c` | `p` | `D = 10` | rule | success |
| --- | --- | --- | --- | --- | --- |
| 0,1,2 | `(1,5,5)` | `(0.99,0.1,0.1)` | | cost-sorted maximal prefix `{0,1}` | `0.901` |
| | | | | optimal `{1,2}` | **`0.99`** |

So the correct rule is a DP over the capacity, not a threshold; with unit costs
it degenerates to "take the `k` most reliable levels".  This is a genuine
policy-optimality theorem (with a refutation of the natural heuristic), but:

- its probability content is still `1 − ∏ p_i`, i.e. the product this G0 kills;
- the new content is combinatorial (knapsack), and reliability-redundancy
  allocation as knapsack is textbook;
- it answers a *different* research question ("which subset", not "which
  deadline-indexed reliability bound"), so it needs its own Stage-1 survey and
  G0 rather than a silent re-scope of #8.

Recommended: open a `kind:theme` issue "ECC リトライレベルの期限予算下での集合選択
（0/1 knapsack）」" with the witness above; first lemma
`successByDeadline_eq_one_sub_prod` is already mechanised (§8), and the
counterexample is `norm_num`.

## 8. Lean feasibility (exact names, checked on `main`)

All of the following exist in Mathlib `v4.36.0` with the expected signatures
(`lake env lean`, no errors):

| name | signature (abridged) |
| --- | --- |
| `Nat.findGreatest` | `(P : ℕ → Prop) → [DecidablePred P] → ℕ → ℕ` |
| `Nat.findGreatest_spec` | `m ≤ n → P m → P (Nat.findGreatest P n)` |
| `Nat.le_findGreatest` | `m ≤ n → P m → m ≤ Nat.findGreatest P n` |
| `Nat.findGreatest_le` | `Nat.findGreatest P n ≤ n` |
| `Finset.prod_univ_sum` | `∏ i, ∑ j ∈ t i, f i j = ∑ x ∈ piFinset t, ∏ i, f i (x i)` |
| `Fintype.piFinset_univ` | `piFinset (fun _ => univ) = univ` |
| `Fintype.sum_bool` | `∑ b, f b = f true + f false` |
| `Finset.prod_le_pow_card` | `(∀ x ∈ s, f x ≤ n) → s.prod f ≤ n ^ #s` |
| `Finset.prod_nonneg` | `(∀ i ∈ s, 0 ≤ f i) → 0 ≤ ∏ i ∈ s, f i` |
| `Fin.prod_univ_succ` | `∏ i : Fin (n+1), f i = f 0 * ∏ i : Fin n, f i.succ` |
| `Finset.sum_filter` | `∑ a ∈ s with p a, f a = ∑ a ∈ s, if p a then f a else 0` |
| `OnfiTiming.read_poll_wcet` | `b ≤ p.tR → readLatency p (pollWait b poll) ≤ issue + tR + (poll−1) + data` |
| `OnfiTiming.programLoop_eq` | `programLoop p wait r = (r+1) * programAttempt p wait` |

Already **mechanised** in this G0 (probe, `exit 0`, no `sorry`):

```lean
lemma sum_patternWeight (p : ℕ → ℝ) (n : ℕ) :
    (∑ ω : Fin n → Bool, patternWeight p ω) = 1

theorem successByDeadline_eq_one_sub_prod (p) (c) (n D)
    (hfit : ∀ i : Fin n, prefixCost c (i.val + 1) ≤ D) :
    successByDeadline p c n D = 1 - ∏ i : Fin n, p i.val

theorem failByDeadline_eq_prod (p) (c) (n D)
    (hfit : ∀ i : Fin n, prefixCost c (i.val + 1) ≤ D) :
    failByDeadline p c n D = ∏ i : Fin n, p i.val
```

(The probe states the hypothesis as `cumCost c i.val ≤ D` where
`cumCost c i = prefixCost c (i + 1)` — the same function; only the naming
differs.)

The general `R*` version is the same computation with the index set cut at
`R*` (peel the unconstrained coordinates with `Fin.prod_univ_succ`; each peeled
factor sums to `p j + (1 − p j) = 1`).  Estimated ≤ 80 further lines.  That
estimate *is* the kill argument: the whole task is one `Finset` marginalisation.

## 9. Kill decision and non-claims

**Kill criterion (issue #8)**: "`p` と独立性を仮定すると定理が算術だけになり、
既存の `OnfiTiming` の系に退化するなら中止".  Triggered, three ways:

1. the residual formula telescopes to `∏_{i<R*} p_i` (§2.2);
2. under `read_poll_wcet`'s uniform cost, `R* = ⌊D/c⌋` and the headline is the
   naive `p^{R*}` (§2.4);
3. the selection rule is `Nat.findGreatest` over a monotone product (§6).

**Non-claims / what this G0 does not say**: it does not claim that no ECC
reliability×latency theorem exists (a time-budgeted decoder link would be new);
it does not claim the knapsack direction is uninteresting (it is a separate
theme, §7); it does not re-verify Stage-1's OpenAlex pass (429, §4 #7).

**What would reopen #8**: a measured or datasheet-level `p_i(t)` (decoder error
rate as a function of an allotted time budget) with a monotonicity law, or a
busy-time law for retry levels that is *not* i.i.d. and that makes the optimal
prefix depend on the deadline in a non-monotone way.  Neither is available in
the repository, and both are new modelling work rather than a proof task.

`python3 scripts/workflow.py check ecc-retry` is **expected to FAIL**: this task
has no module, skeleton, vacuity file or mutants, by design.

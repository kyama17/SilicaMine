# Blueprint: `ecc-retry` — deadline-indexed retry reliability (KILLED at G0)

> **Status: killed.** This document records the frozen statement and the
> collapse proof so the analysis is not repeated. Nothing here is a Stage-3
> mining target. See `G0_novelty.md` §9 for why.

## 0. What was to be proved, and what actually happens

The Stage-1 proposal was a "joint" contract: per-level failure `p_i`, cumulative
cost `C_k`, and a deadline `D`,

```
Pr[success ∧ latency ≤ D]  and  Pr[¬success by D] = Π p_i + Σ_{C_i>D} (Π_{j<i} p_j)(1−p_i)
```

with the selection rule `R* = Nat.findGreatest (fun k => C_k ≤ D) n`.

The second expression is **identically `Π_{i<R*} p_i`**.  Writing
`q_k = Π_{j<k} p_j`, the bracket

```
Π_{k≤i<n} p_i  +  Σ_{i=R*}^{n-1} q_i (1−p_i)
```

telescopes: `q_i (1−p_i) = q_i − q_{i+1}`, so the sum is `q_{R*} − q_n`, and
adding `q_n` leaves `q_{R*}`.  So the "late-success mass" is not extra mass; it
is the complement of the prefix product.  The joint quantity is the naive
product at the *effective* retry count, and the whole task is one
`Finset` marginalisation.

## 1. Frozen definitions (record only; no module exists)

```lean
/-- Cost of the first `k` attempts (`0` for the empty prefix). -/
def prefixCost (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefixCost c k + c k

/-- Weight of a failure pattern: `p i` where attempt `i` failed. -/
noncomputable def patternWeight (p : ℕ → ℝ) {n : ℕ} (ω : Fin n → Bool) : ℝ :=
  ∏ i, if ω i then (1 - p i) else p i

/-- Largest number of retry levels that fit the deadline. -/
noncomputable def deadlineLevels (c : ℕ → ℕ) (D n : ℕ) : ℕ :=
  Nat.findGreatest (fun k => k ≤ n ∧ prefixCost c k ≤ D) n

/-- Probability that some attempt succeeds with cumulative latency at most `D`. -/
noncomputable def successByDeadline (p : ℕ → ℝ) (c : ℕ → ℕ) (n D : ℕ) : ℝ :=
  ∑ ω : Fin n → Bool,
    if ∃ i : Fin n, ω i = true ∧ prefixCost c (i.val + 1) ≤ D then patternWeight p ω else 0
```

Reading: `ω i = true` means attempt `i` succeeded; the pattern weight is the
product of `1 − p i` at successes and `p i` at failures; the event asks for a
success whose cumulative cost fits `D`.  `p i` is a *failure* probability, so
`Π p i` is the residual.  Quantifiers: `0 ≤ p i ≤ 1`, `c i : ℕ` (so `prefixCost`
is monotone in the index — this monotonicity is what makes "the first success"
the only relevant one).

## 2. Frozen statements

Headline (killed, but typechecked):

```lean
theorem ecc_deadline_reliability (p : ℕ → ℝ) (c : ℕ → ℕ) (n D : ℕ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    successByDeadline p c n D
      = 1 - ∏ i ∈ Finset.range (deadlineLevels c D n), p i
```

Companions:

| Name | Statement | Role |
| --- | --- | --- |
| `ecc_deadline_residual` | `1 − successByDeadline = ∏_{i<R*} p_i` | the Stage-1 residual, already reduced |
| `deadlineLevels_le` | `R* ≤ n` | `Nat.findGreatest_le` |
| `deadlineLevels_cost` | `prefixCost c R* ≤ D` | `Nat.findGreatest_spec` with `k = 0` |
| `deadlineLevels_mono` | `D₁ ≤ D₂ → R*(D₁) ≤ R*(D₂)` | monotonicity in the deadline |
| `deadline_feasible_iff` | `(∃ k ≤ n, C_k ≤ D ∧ q_k ≤ η) ↔ (C_{R*} ≤ D ∧ q_{R*} ≤ η)` | the Stage-1 "`R*` optimality" lemma |
| `successByDeadline_eq_one_sub_prod` | if all `n` attempts fit, `successByDeadline = 1 − ∏_{i<n} p_i` | **already mechanised** |
| `failByDeadline_eq_prod` | same hypothesis, `failByDeadline = ∏_{i<n} p_i` | **already mechanised** |

All seven typecheck on `main` (`lake env lean`, 2026-11-29); the last two are
fully proved in the G0 probe, the rest are `sorry`-free *statements* (the
general case is §4 L4).

## 3. Lemma DAG (leaf-first)

```
L1  prefixCost_succ        prefixCost c (k+1) = prefixCost c k + c k          [rfl]
L2  prefixCost_mono        k ≤ m → prefixCost c k ≤ prefixCost c m            [induction, Nat]
L3  patternWeight_allFalse (fun _ => false) has weight ∏ i, p i                [Finset.prod_congr]
L4  sum_patternWeight      ∑ ω, patternWeight p ω = 1                          [prod_univ_sum + Fintype.sum_bool]
L5  sum_eq_allFalse        sum of a function vanishing off allFalse = its allFalse term
L6  successByDeadline_eq_one_sub_prod   (all fit)                              [L3–L5]
L7  successByDeadline_eq_at_cutoff      (general: cut at R*)                   [L2 + L6 + peel unconstrained coords]
L8  ecc_deadline_reliability            headline                               [L7]
L9  ecc_deadline_residual               complement                             [L4, L8]
L10 deadlineLevels_le / _cost / _mono                                          [Nat.findGreatest_*]
L11 deadline_feasible_iff               R* optimality                          [L10 + prod monotonicity]
```

### L4 `sum_patternWeight`

`Finset.prod_univ_sum` in the reverse direction:

```
∏ i, ∑ b : Bool, (if b then 1 − p i else p i)
  = ∑ ω : Fin n → Bool, ∏ i, (if ω i then 1 − p i else p i)
```

`Fintype.piFinset_univ` turns the `piFinset` into `univ`; each inner sum is
`p i + (1 − p i) = 1` by `Fintype.sum_bool` and `ring`.  Note: **no hypothesis
on `p` is needed** — `p i + (1 − p i) = 1` holds in any ring.  `hp0`/`hp1` are
only needed for nonnegativity (vacuity/mutants), which is itself a sign that the
identity carries no probabilistic content.

### L5 `sum_eq_allFalse`

`Finset.sum_eq_single (fun _ => false)`: off `allFalse` there is an index `i`
with `b i = true`, and the summand is `0` there by construction.  The "only if"
direction is `funext` + `by_contra`.

### L6 `successByDeadline_eq_one_sub_prod`

The event `∃ i, ω i = true ∧ prefixCost c (i+1) ≤ D` is, under
`hfit : ∀ i, prefixCost c (i+1) ≤ D`, just `∃ i, ω i = true`.  Split the sum
as `total − (sum over the complement)`, and the complement is the single point
`allFalse` (L5).  With L4 and L3 this is `1 − ∏ i, p i`.

This is the entire "hard" part, and it is a 40-line `Finset` computation.

### L7 `successByDeadline_eq_at_cutoff` (the only remaining work)

The general case differs from L6 only in that indices `i ≥ R*` are
unconstrained-but-impossible (`prefixCost c (i+1) > D` by maximality of `R*`,
using L2).  So the event is `∃ i < R*, ω i = true`.  Peel the coordinates
`i ≥ R*`:

```
∑ ω : Fin n → Bool, [∃ i < R*, ω i] · ∏ i, f i (ω i)
  = (∑ ω : Fin R* → Bool, [∃ i, ω i] · ∏ i : Fin R*, f i (ω i)) * ∏ i ≥ R*, (p i + (1 − p i))
  = 1 − ∏ i < R*, p i
```

Mechanically: induction on `n` with `Fin.prod_univ_succ` (peel the last
coordinate); when the peeled index is `≥ R*` the two branches sum to
`p j + (1 − p j) = 1`, otherwise recurse.  Estimated ≤ 80 lines.  **This
estimate is the kill argument**: the whole contract is one marginalisation.

### L10–L11

`deadlineLevels_le` is `Nat.findGreatest_le`; `_cost` is
`Nat.findGreatest_spec (Nat.zero_le n) ⟨le_rfl, Nat.zero_le D⟩`;
`_mono` is `Nat.le_findGreatest` applied to the predicate at `D₁` (which is
still feasible at `D₂`).  `deadline_feasible_iff` follows because
`k ↦ ∏_{i<k} p i` is nonincreasing for `p i ≤ 1` (`Finset.prod_le_prod`), so the
largest feasible `k` is the best one.  No exchange argument, no policy
monotonicity, no probability.

## 4. The two counterexamples (why this is not a contract)

### 4.1 The naive bound is on the wrong side

`p = 1/10`, `c_i = 10`, `D = 10`, `n = 8`:

```
Pr[fail by D] = ∏_{i<R*} p_i = p^1 = 1/10        (only level 0 fits)
naive p^{R+1} with R+1 = n     = 10⁻⁸
```

`∏_{i<n} p_i ≤ ∏_{i<R*} p_i` always (since `R* ≤ n`, `p_i ≤ 1`), with equality
only when every level fits.  So for a deadline the naive direction is a **lower**
bound, and the gap `p^{R*} − p^n` grows as retries are added.  Verified by
exhaustive enumeration (`G0_novelty.md` §2.3).

### 4.2 Even the cheapest-first prefix is not the best policy (successor theme)

`c = (1,5,5)`, `p = (0.99,0.1,0.1)`, `D = 10`:

| policy | set | cost | `Pr[success ∧ latency ≤ 10]` |
| --- | --- | --- | --- |
| cost-sorted maximal prefix | `{0,1}` | 6 | `1 − 0.99·0.1 = 0.901` |
| optimal feasible set | `{1,2}` | 10 | **`0.99`** |

Because for a *set* `S` with `Σ_{i∈S} c_i ≤ D` every attempt fits, so
`Pr[success] = 1 − ∏_{i∈S} p_i` regardless of order, and choosing `S` is 0/1
knapsack: maximise `Σ_{i∈S} log (1/p_i)` subject to `Σ_{i∈S} c_i ≤ D`.  This is
a *different* claim (policy optimality, not a probability law) and is left to a
new theme; it is **not** part of this contract.  With unit costs it degenerates
to "take the `k` most reliable levels", which is the only case where a sorting
rule is exact.

## 5. Independence and the conditional reading

`A1` (independence) is the load-bearing assumption and it is **false** for a
real NAND retry ladder: every level re-reads the same page, so the failures are
positively correlated.  The formula `1 − ∏ p_i` is therefore an *upper bound* on
reliability.  The only honest conditional reading is "condition on a page noise
class `θ` and use `p_i(θ)` with independence *within* the class", which turns
the theorem into a mixture

```
Pr[success by D] = ∫ (1 − ∏_{i<R*(θ)} p_i(θ)) dμ(θ)
```

— i.e. the deadline becomes a random cutoff and the result is a mixture of
products.  That is a genuinely different object, but it needs a `θ`-indexed
error model that the repository does not have (and infotheo's `CodeErrRate` is
single-shot with no `θ` or time index), so it is a new modelling task, not a
re-scope.

## 6. Non-claims

- No claim that ECC reliability × latency is unformalised in general; only that
  *this* contract (deterministic per-level costs + independent failures) is
  arithmetic.
- No claim about the busy-time CDF version being uninteresting as an
  engineering model — only that it has no theorem beyond the independence
  factorisation and a union bound, and that it is monotone in the retry count
  (so no selection rule).
- No RTL, no queue interference, no soft-decision decoding law, no measured
  retry table: `G0_novelty.md` §9 lists what would be needed to reopen.

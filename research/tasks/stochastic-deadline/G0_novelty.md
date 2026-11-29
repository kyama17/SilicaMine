# G0 novelty check: `stochastic-deadline` — deadline-indexed SR tail versus pipeline latency

- **Task id**: `stochastic-deadline` (issue #5)
- **Date**: 2026-11-29
- **Source**: issue [#5](https://github.com/kyama17/SilicaMine/issues/5)
  "[theme] 確率的丸めアキュムレータの期限契約（tail bound × latency）"
- **Stage-1 survey**: [issue comment](https://github.com/kyama17/SilicaMine/issues/5#issuecomment-7249523141)
- **Original candidate** (issue): `Pr[|error| > ε] ≤ η ∧ latency ≤ D` for a
  `T`-step stochastic-rounding (SR) accumulator — **dead as stated**: it is a
  conjunction of two independent facts, and the non-normalized tradeoff is
  false (§2).
- **Re-scoped candidate** (this task): the **deadline-indexed normalized mean**
  `X_T / T` with `T = ⌊(D−k)/c⌋`, the radius
  `r(D) = √(2 v log(2/η) / T(D))`, its antitone/inversion theorems, and the
  deterministic latency as a companion corollary.

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION** (engineering / systems contract): the fixed-horizon tail is FloatLib's, the deadline index is new |
| Duplicate? | **No** — no SR × deadline contract in FloatLib, PROSA/pWCET, or the SR literature (§3) |
| Mathematical novelty | **None claimed**: the tail is Mathlib's sub-Gaussian Chernoff bound, already packaged by FloatLib `Certificate.confidence` |
| Artifact novelty | a **deadline-indexed** contract and its **exact inversion** `(ε,η) ↦ D`, machine-checked, plus the negative result that the non-normalized version has the wrong monotonicity |
| Proceed to G1/Stage 3? | **Yes**, with the non-claims in §6 and the demotion trigger in §7 |
| Kill criterion (issue) | **Not triggered**: the deadline enters the summand count and the exponent through `T(D)` (§2.3) |

The decisive question for this G0 was whether anything survives beyond
`Pr[…] ≤ η ∧ latency ≤ D`.  It does, but only after **normalizing by `T`** and
making the deadline a *function* `D ↦ T(D) ↦ r(D)` rather than a free
parameter.  The result is an engineering contract, not a new inequality.

## 2. The joint-quantity decision

### 2.1 Model (frozen for this task)

```
X_i        : Ω → ℝ          -- SR error of round i, mean 0, proxy v (per round)
X_T        := ∑_{i<T} X_i   -- accumulated error
output     := X_T / T       -- the normalized accumulator output
latency    := k + c * T     -- k startup cycles, c cycles per SR round
T(D)       := (D - k) / c   -- floor division, rounds that fit the deadline
r(T)       := √(2 v log(2/η) / T)
```

`T(D)` is deterministic.  This is the whole reason the word "joint" needs care:
with deterministic latency, *any* probabilistic joint event is a probability of
an SR event plus a deterministic arithmetic fact.  A literal conjunction is
therefore unavoidable if one insists on a single `Prop`; the question is
whether the deadline is doing real work inside the probability statement.

### 2.2 The naive conjunction is dead

`Pr[|X_T| > ε] ≤ η ∧ k + cT ≤ D` has two independent proofs:

1. the tail is FloatLib `Certificate.confidence` / `tail_delta` at budget
   `T v` (already a theorem, §3.1);
2. `k + cT ≤ D` is `Nat.div_mul_le_self` plus `omega`.

No exchange of information between the two halves.  **Kill** for this form.

The non-normalized tradeoff is also **false**, not merely unproved.  The sum
has proxy `T v`, so at fixed `η` its radius is

```
√(2 T v log(2/η))          -- increasing in T
```

and for fixed `ε` the bound `2 exp(-ε²/(2Tv))` tends to `1` as `T → ∞`.
"Longer deadline ⇒ lower error probability" fails for the raw sum.  Stage 1
already observed the `√T` growth; this G0 records it as the reason the raw
form cannot be the headline.

### 2.3 What survives: the normalized, deadline-indexed curve

For the **mean** `X_T/T` the proxy is `v/T`, and the radius is

```
r(D) = √(2 v log(2/η) / T(D)),      T(D) = ⌊(D−k)/c⌋,
```

which is **decreasing** in `D`.  The deadline now enters

- the **support of the sum** (`T(D)` summands), and
- the **exponent** (`2 v log(2/η) / T(D)`),

so the Stage-1 operational criterion ("if the deadline enters the support or
the exponent through `T(D)`, proceed") is met.  The headline is a single
probabilistic inequality, not a conjunction; the deterministic latency is a
separate companion.  The tradeoff is the function `D ↦ r(D)`, proved antitone,
plus its exact inversion:

```
r(D) ≤ ε   ⟺   2 v log(2/η) ≤ ε² T(D).
```

Given `(ε, η)`, the sufficient deadline is
`D ≥ k + c · ⌈2 v log(2/η) / ε²⌉` (up to the floor), which is the engineering
statement "how much time must I buy for this accuracy at this confidence".

### 2.4 Why not a random-latency coupling?

Stage 1 suggested an entropy-starvation model in which the same entropy stream
drives both the rounding error and the number of completed cycles.  That would
make `Pr[{error > ε} ∪ {latency > D}] ≤ η` a genuinely joint probability.
SilicaMine has **no such variable-latency model**: `Core.LatencyRefinement` and
`Approx.AnytimeRefinement` use a deterministic cost per step, and the SR
modules `Approx.SaturatingAccum` / `FloatLib` give no cycle-level entropy
coupling.  Inventing a coupling to manufacture jointness would be a model
change, not a theorem about the existing model.  It is recorded as future work
and is an explicit non-claim (§6).

## 3. Prior art and the gap

### 3.1 FloatLib — API-verified, local clone commit `7835e85` (2026-11-27)

| Module / theorem | Statement (abridged) | Why the deadline gap remains |
| --- | --- | --- |
| `Numerics/Quantization/Stochastic/Tail.lean` `tail_abs` | `μ.real {ε ≤ |X|} ≤ 2 exp(-ε²/(2c))` for `HasSubgaussianMGF X c μ` | fixed budget, no time index |
| same `tail_delta` | `μ.real {√(2c log(2/δ)) ≤ |X|} ≤ δ` | fixed budget, no time index |
| `Rounder.lean` `Certificate.confidence` | same radius for `Certificate ν actual reference budget` | **the closest prior art**: exactly the fixed-`T` confidence radius at budget `T v` |
| `Rounder.lean` `Certificate.tail` | two-sided tail for a certificate | no deadline |
| `Schedule.lean` `subgaussian_error` | `HasSubgaussianMGF (error … n) (∑_{i<n} c i)` | `T`-indexed sum, **no normalization, no deadline** |
| `Sum.lean` `sum_certificate` | mean, second moment and MGF of the accumulated SR sum | no deadline |
| `Bits.lean`, `Word.lean`, `Dot.lean` | limited-bit SR, per-word laws, dot products | no deadline |

**Gap (precise)**: FloatLib's `Certificate.confidence` is *already* the
normalized fixed-horizon radius (take `actual = X_T`, `reference = 0`,
`budget = T v`, divide by `T`).  Therefore the tail is **not** the
contribution.  What does not exist is (i) the deadline index `T(D)`, (ii) the
antitone curve and its inversion, and (iii) the composition with a latency
model.  This G0 claims only (i)–(iii).

`grep -rni "deadline" FloatLib/Numerics/Quantization/Stochastic/` → **0 hits**;
`grep -rni "latency"` hits only backend *planning profiles* (`StaticByte/Plan`),
not a pipeline or a deadline semantics.  "Schedule" in FloatLib means a
*rounding schedule over entropy words*, not a real-time schedule.

### 3.2 Other work

| Work | What it establishes | Why the gap remains |
| --- | --- | --- |
| Croci et al., RSOS 2022, `10.1098/rsos.211631` | SR implementation, error analysis, applications | survey; no deadline contract |
| Higham–Mary, SISC 2021, `10.1137/20M1334796` | probabilistic backward error of SR | error only, no timing |
| Ipsen–Zhou, SIMAX 2020, `10.1137/19M1270434` | stochastic error of inner products | error only, no timing |
| Fasi et al., ARITH 2025, `10.1109/ARITH64983.2025.00029` | SR with few random bits | bit budget, not time budget |
| "Probabilistic Error Analysis of Limited-Precision SR", arXiv:2603.24161 (2026) | Horner / pairwise SR error | error only |
| PROSA, ECRTS 2016, `10.1109/ECRTS.2016.28` | mechanized schedulability with exogenous WCET | no numerical-error model; WCET is an input |
| Bozhko et al., RTSS 2023, `10.1109/RTSS59052.2023.00012` | pWCET axiomatization, deadline-miss analysis | pWCET is exogenous; no SR |
| Anytime / imprecise computation (Zilberstein 1996; Liu et al. 1991) | deadline vs quality tradeoffs | algorithmic contracts, no SR tail |
| SilicaMine `Approx.AnytimeRefinement` | deterministic deadline-indexed refinement and early exit | no probability |
| SilicaMine `Core.LatencyRefinement` | latency-indexed refinement | deterministic error |
| SilicaMine `Approx.SaturatingAccum` | SR unbiasedness and variance `≤ 1/4` | expectation/variance only |

### 3.3 Query log (live APIs, 2026-11-29)

```
python3 scripts/mine_map.py check "stochastic rounding deadline contract normalized mean tail" --external
Verdict: SIMILAR_EXISTS (exit 12)  -> approx_sat_accum only; no SR×deadline target
python3 scripts/mine_map.py check "deadline indexed stochastic rounding accuracy latency tradeoff" --external
Verdict: SIMILAR_EXISTS (exit 12)  -> approx_sat_accum, core_latency_refinement,
                                      approx_anytime_refinement; none is an SR×deadline theorem
local registry: "stochastic-deadline" absent
```

| Source | Query | Result |
| --- | --- | --- |
| arXiv API | `all:"stochastic rounding" AND all:deadline` | **0** |
| arXiv API | `all:"stochastic rounding" AND all:latency` | 4 (SR error / hardware; none a deadline contract) |
| arXiv API | `all:"stochastic rounding" AND all:"tail bound"` | **0** |
| arXiv API | `all:deadline AND all:subgaussian` | **0** |
| arXiv API | `all:"deadline miss" AND all:"concentration inequality"` | **0** |
| arXiv API | `all:pWCET AND all:rounding` | **0** |
| OpenAlex | `title_and_abstract.search:"stochastic rounding" deadline` | **0** |
| OpenAlex | `title_and_abstract.search:"stochastic rounding" latency` | 14 (none deadline) |
| OpenAlex | `title_and_abstract.search:"stochastic rounding" "tail bound"` | **0** |
| Crossref | `query.bibliographic=stochastic rounding deadline` | fuzzy, 253k irrelevant hits; no exact SR×deadline item in the first page |
| GitHub code search | `stochastic rounding deadline`, `HasSubgaussianMGF deadline` | **0** |
| Local FloatLib | `grep -rni deadline` in `Numerics/Quantization/Stochastic` | **0** |

Crossref's bibliographic search is fuzzy and returns huge unrelated counts; the
exact-phrase arXiv/OpenAlex zeros and the line-by-line FloatLib audit are the
reliable signal.

## 4. The claim, checked

### 4.1 Frozen statement

```lean
/-- Rounds completed by deadline `D` in a `k + c·T` latency model. -/
def roundsByDeadline (k c D : ℕ) : ℕ := (D - k) / c

/-- End-to-end latency. -/
def pipelineLatency (k c T : ℕ) : ℕ := k + c * T

/-- Normalized error radius at confidence `1 - η`. -/
noncomputable def srRadius (v : ℝ≥0) (η : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (2 * (v : ℝ) * Real.log (2 / η) / (T : ℝ))

theorem sr_deadline_mean_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (v : ℝ≥0) (k c D T : ℕ) {η : ℝ}
    (hT : T = roundsByDeadline k c D) (hT0 : 0 < T)
    (hv : 0 < v) (hη0 : 0 < η) (hη1 : η < 1)
    (hsub : ∀ i < T, HasSubgaussianMGF (X i) v μ)
    (hindep : iIndepFun X μ) :
    μ.real {ω | srRadius v η T ≤
      |(∑ i ∈ Finset.range T, X i ω) / (T : ℝ)|} ≤ η
```

Companions (all in the contract, §5):

- `sr_deadline_latency : pipelineLatency k c (roundsByDeadline k c D) ≤ D`
- `sr_deadline_contract` — the conjunction corollary, explicitly **not** the headline
- `srRadius_antitone` — `D₁ ≤ D₂ → r(D₂) ≤ r(D₁)`
- `sr_deadline_epsilon` — `2 v log(2/η) ≤ ε² T → Pr[ε ≤ |mean|] ≤ η`
- `sr_deadline_of_tail` — FloatLib-compatible `TailBound` hypothesis, no import

### 4.2 Finite `T`, independence, small-`T` vacuity

- `T ≥ 1` is required: at `T = 0` Lean's `x / 0 = 0` makes the radius `0` and
  the event `{0 ≤ |0|}` the whole space, so the bound would be `1 ≤ η` and
  false.  `hT0 : 0 < T` excludes it.  In the Nat model `T = 0` also covers
  `c = 0` and `D < k + c`, so those degenerate schedules are excluded too.
- `hsub` and `hindep` are hypotheses.  They are satisfiable: take
  `Ω = (Fin T → Bool)` with fair coins, `X i ω = if ω i then 1/2 else -1/2`.
  Then `HasSubgaussianMGF (X i) (1/4) μ` by Mathlib Hoeffding
  (`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`) and `iIndepFun X μ` by
  coordinate independence.  The vacuity file uses `T = 100`.
- **Small-`T` vacuity**: with `v = 1/4`, the deterministic SR range is
  `|mean| ≤ 1/2`, while `r(T) ≥ 1/2` exactly when `T ≤ 2 log(2/η)`
  (`r(T)² = log(2/η)/(2T)`).  For `η = 0.05`, `2 log(2/η) ≈ 5.99`, so
  `T ≤ 5` makes the tail bound true but weaker than the trivial range bound.
  The **informative regime** is `T > 2 log(2/η)`; at `η = 0.05` this is
  `T ≥ 6` (at `T = 6`, `r ≈ 0.4997 < 1/2`).  The vacuity witness uses
  `T = 100`, `k = 3`, `c = 2`, `D = 203`, `r ≈ 0.122`.
- `v = 0` is excluded.  `HasSubgaussianMGF Y 0 μ` implies `Y =ᵐ 0`
  (`ae_eq_zero_of_hasSubgaussianMGF_zero`), so `{0 ≤ |Y|}` has measure `1`,
  which is `> η`; the radius `0` is not a valid confidence radius.  `hv` is
  load-bearing, not decoration.

### 4.3 Constants

The radius uses the union-bound factor `2` inside the log:

```
Pr[|mean| ≥ r] ≤ Pr[mean ≥ r] + Pr[mean ≤ -r]
                ≤ exp(-r² T/(2v)) + exp(-r² T/(2v))
                = 2 exp(-log(2/η)) = η.
```

The constant is **not sharp**: the union bound and the sub-Gaussian proxy can
both be loose, and no matching lower bound is claimed.  `r` is the standard
`√(2 v log(2/η)/T)` radius, identical to FloatLib `tail_delta` after
normalization.

## 5. Feasibility (Mathlib API, exact names)

A complete scratch proof of the headline and all companions **typechecks with
`lake env lean` exit 0** on 2026-11-29 (Mathlib `v4.36.0`).  The probe lives in
`research/tasks/stochastic-deadline/sketches/Skeleton.lean`; it is a reference
proof, not a production module.

| Need | Exact Mathlib name | Note |
| --- | --- | --- |
| sub-Gaussian definition | `ProbabilityTheory.HasSubgaussianMGF` | `Mathlib/Probability/Moments/SubGaussian.lean` |
| one-sided Chernoff | `HasSubgaussianMGF.measure_ge_le` | `μ.real {ε ≤ X} ≤ exp(-ε²/(2c))` |
| sum of independent | `HasSubgaussianMGF.sum_of_iIndepFun` | needs `iIndepFun X μ`, `∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ` |
| scale | `HasSubgaussianMGF.const_mul` | proxy `⟨r²,_⟩ * c`; use `NNReal.mk`, not `⟨⟩` |
| two-sided union | `MeasureTheory.measureReal_union_le` | `μ.real (s ∪ t) ≤ μ.real s + μ.real t` |
| set inclusion | `MeasureTheory.measureReal_mono` | no measurability needed |
| absolute value | `le_abs` | `a ≤ |b| ↔ a ≤ b ∨ a ≤ -b` |
| sqrt | `Real.sqrt_le_left`, `Real.sq_sqrt` | `√x ≤ y ↔ x ≤ y²` for `0 ≤ y` |
| exp/log | `Real.exp_neg`, `Real.exp_log` | `exp(-log(2/η)) = η/2` |
| division | `Nat.div_mul_le_self` | `c * ((D-k)/c) ≤ D-k` |
| floor monotone | `Nat.div_le_div_right`, `Nat.sub_le_sub_right` | for `srRadius_antitone` |
| bounded zero-mean → MGF | `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` | supplies `hsub` in the vacuity witness |

Two answers to the Stage-2 questions:

1. **Can `TailBound` be a hypothesis without importing FloatLib?**  Yes.
   `sr_deadline_of_tail` takes a `TailBound`-shaped hypothesis
   (`∀ T > 0, μ.real {r(T) ≤ |mean_T|} ≤ η`) and derives the deadline
   statement.  No FloatLib import, no `lakefile` dependency.  FloatLib
   `Certificate.confidence` supplies the hypothesis at budget `T v`; the
   concrete headline instead derives it from `HasSubgaussianMGF` so the
   artifact is self-contained and auditable.
2. **Measure-theoretic or hypothesis?**  The headline is
   **measure-theoretic** (`μ.real {…} ≤ η`), not a bare hypothesis.  The
   abstract `TailBound` variant is provided for the FloatLib interface.  The
   deterministic latency is a separate `Nat` theorem, so the contract is a
   pair, not a single conjunction.

## 6. Explicit non-claims

- **Not** new mathematics.  The tail is Mathlib's sub-Gaussian Chernoff bound,
  already packaged by FloatLib `Certificate.confidence` / `tail_delta`.
- **Not** a sharp constant.  The factor `2` and the proxy `v` are not claimed
  optimal; no lower bound is proved.
- **Not** a random-latency model.  Latency is `k + cT` with deterministic
  `T = ⌊(D−k)/c⌋`.  No entropy-starvation coupling, no queueing, no
  scheduling of concurrent jobs.
- **Not** an RTL or cycle-accurate claim.  `pipelineLatency` is an affine cost
  model; it is not derived from `Core.LatencyRefinement`'s circuit semantics.
  The connection to `pipeApprox_latency` (which has latency `k+1`, not
  `k+cT`) is out of scope.
- **Not** a bit-level SR law.  `hsub` is an abstract per-round sub-Gaussian
  proxy; the concrete `v = 1/4` instance is supplied by the audit, but the
  theorem does not re-prove FloatLib's `Rounder.Law` or the limited-bit bias.
- **Not** a claim that `T(D)` is optimal.  `⌊(D−k)/c⌋` is the largest
  round count that fits; the *accuracy* is not optimized over `T` because
  the mean error decreases with `T` under the model, so using all available
  rounds is weakly optimal.  No scheduling theorem is claimed.
- **Not** a claim about non-independent or adversarial rounding.  `iIndepFun`
  is required; correlated SR (e.g. shared entropy) is not covered.

## 7. Kill criterion and demotion trigger

**Kill now** if any of the following holds:

1. A prior artifact already states a **deadline-indexed** SR contract (not just
   a fixed-horizon tail).  Re-check FloatLib `main`, PROSA/pWCET Lean ports,
   and GitHub code search before Stage 4.
2. The only content of the Stage-3 proof is the one-line instantiation
   `T := roundsByDeadline k c D` with no antitone/inversion lemma.  Then the
   task collapses to a corollary and should be demoted to an appendix of
   #1's tail result.
3. The `srRadius` bound is vacuous on every realistic `(D, ε)` because
   `T ≤ 2 log(2/η)` in the target regime.  It is not: `T = 100`, `η = 0.05`
   gives `r ≈ 0.122 < 1/2`.

**Demotion trigger (preferred over kill)**: if the deadline layer proves to be
only arithmetic around FloatLib's tail, keep the task as a **REFORMALIZATION /
engineering artifact** and make the **negative result** (the non-normalized
tradeoff is false; the raw radius grows like `√T`) part of the headline.  The
contract already fixes the normalized form, so this demotion does not change
the Lean statements.

## 8. Decision

Proceed to Stage 3 (`stage:3-mining`) with the contract in
`research/tasks/stochastic-deadline/contract.json` and the blueprint in
`blueprint.md`.  The contribution is the **deadline-indexed contract** and its
**inversion**, not the tail; the tail is cited to FloatLib and re-derived from
Mathlib only to keep the artifact self-contained.

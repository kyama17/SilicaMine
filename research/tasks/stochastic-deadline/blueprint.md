# Blueprint: `stochastic-deadline` — deadline-indexed SR mean-error contract

## Goal

Freeze the **deadline-indexed normalized** stochastic-rounding contract for a
`k + c·T` pipeline and prove:

1. the headline tail `Pr[|X_T/T| ≥ r(T)] ≤ η` at
   `T = ⌊(D−k)/c⌋` and `r(T) = √(2 v log(2/η)/T)`;
2. the deterministic latency `k + c·T ≤ D`;
3. the **antitone** radius curve `D₁ ≤ D₂ → r(D₂) ≤ r(D₁)`;
4. the **inversion** `2 v log(2/η) ≤ ε² T → Pr[|X_T/T| ≥ ε] ≤ η`.

The fixed-horizon tail is **not** re-claimed: it is FloatLib
`Certificate.confidence` / `tail_delta` at budget `T v`, re-derived from
Mathlib's sub-Gaussian Chernoff bound only to keep this artifact
self-contained.  The new content is the deadline index and its inversion.

## Frozen definitions (`SilicaMine/Approx/StochasticDeadline.lean`)

```lean
/-- Rounds completed by deadline `D` in a `k + c·T` latency model. -/
noncomputable def roundsByDeadline (k c D : ℕ) : ℕ := (D - k) / c

/-- End-to-end latency of a `k`-stage pipeline with `c` cycles per round. -/
def pipelineLatency (k c T : ℕ) : ℕ := k + c * T

/-- Normalized error radius at confidence `1 - η` after `T` rounds with
per-round sub-Gaussian proxy `v`. -/
noncomputable def srRadius (v : ℝ≥0) (η : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (2 * (v : ℝ) * Real.log (2 / η) / (T : ℝ))

/-- The normalized, `T`-indexed tail hypothesis (FloatLib-compatible). -/
def TailBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (v : ℝ≥0) (η : ℝ) : Prop :=
  ∀ T : ℕ, 0 < T →
    μ.real {ω | srRadius v η T ≤
      |(∑ i ∈ Finset.range T, X i ω) / (T : ℝ)|} ≤ η
```

Reading: `X i` is the SR error of round `i` (mean zero, proxy `v`), `X_T/T` is
the normalized accumulator output, `k` is the startup latency and `c` the
cycles per SR round.  Quantifiers: `0 < T`, `0 < v`, `0 < η < 1`.  The
deadline `D` enters only through `T = roundsByDeadline k c D`.

Frozen: the three definitions, `TailBound`, and the statements of
`sr_deadline_mean_tail`, `sr_deadline_latency`, `sr_deadline_contract`,
`srRadius_antitone`, `sr_deadline_epsilon`, `sr_deadline_of_tail`.  A compiling
reference proof is in `sketches/Skeleton.lean` (exit 0 on 2026-11-29).

## Why normalization is load-bearing

The raw sum has proxy `T v`, so its radius is `√(2 T v log(2/η))`, growing like
`√T`; for fixed `ε` the tail bound tends to `1` as `T → ∞`.  The mean has proxy
`v/T`, so its radius is `√(2 v log(2/η)/T)`, decreasing in `T`.  The tradeoff
"longer deadline ⇒ better accuracy at fixed confidence" is **false** before
normalization and **true** after it.  The task therefore freezes `X_T/T`, not
`X_T`.  The raw form is recorded as the negative result, not the headline.

## Lemma DAG (leaf-first)

```
L1 latency_le                     k + c·⌊(D−k)/c⌋ ≤ D
L2 mean_subgaussian               (iIndepFun + per-step v) ⇒ mean proxy v/T
   L2a sum_subgaussian            Mathlib HasSubgaussianMGF.sum_of_iIndepFun
   L2b normalize                  const_mul (1/T); proxy (1/T)²·(T v) = v/T
L3 abs_tail                       two-sided Chernoff at √(2c log(2/η))
   L3a measure_ge_le              Mathlib one-sided bound
   L3b measureReal_union_le       union of the two tails
   L3c exp algebra                exp(−log(2/η)) = η/2
L4 sr_deadline_mean_tail          L2 + L3 at T = roundsByDeadline k c D   [headline]
L5 sr_deadline_latency            L1
L6 sr_deadline_contract           L4 ∧ L5 (explicit conjunction corollary)
L7 srRadius_antitone              D₁ ≤ D₂ ⇒ r(D₂) ≤ r(D₁)
L8 sr_deadline_epsilon            L4 + sqrt inversion at target ε
L9 sr_deadline_of_tail            L4 with TailBound as a hypothesis
```

### L1 `latency_le`

`c * ((D-k)/c) ≤ D-k` is `Nat.div_mul_le_self` after `mul_comm`; `omega`
closes `k + c*((D-k)/c) ≤ D`.  No positivity of `c` is needed: for `c = 0`
the division is `0`, and the inequality still holds (but then `T = 0` is
excluded by `hT0` in the headline).

### L2 `mean_subgaussian`

- `HasSubgaussianMGF.sum_of_iIndepFun` gives the sum with proxy
  `∑ i ∈ range T, v`, and `simp` turns that into `(T : ℝ≥0) * v`.
- `HasSubgaussianMGF.const_mul (1 / T)` gives the mean with proxy
  `⟨(1/T)², _⟩ * (T * v)`.
- The proxy identity `(1/T)² * (T * v) = v / T` is proved by `ext; push_cast;
  field_simp`.  **Gotcha**: write the proxy as `NNReal.mk ((1/T)^2) _`, not
  `⟨(1/T)^2, _⟩`; the anonymous constructor can leave a `HMul {r // 0 ≤ r}`
  instance unresolved.  Also `rw` does not match `NNReal.mk` against `⟨⟩`, so
  state the intermediate `hthis` with the `NNReal.mk` form before rewriting.
- The function equality `1/T * ∑ = (∑)/T` is `div_eq_mul_inv` plus
  `mul_comm`.

### L3 `abs_tail`

This is FloatLib `tail_delta` re-derived (do **not** claim it):

- `{r ≤ |Y|} ⊆ {r ≤ Y} ∪ {r ≤ -Y}` via `le_abs`.
- `measureReal_union_le` and `measure_ge_le` on `Y` and `-Y` (`.neg`).
- `r = √(2cL)`, `L = log(2/η)`; `Real.sq_sqrt` gives `r² = 2cL`, then
  `-(2cL)/(2c) = -L` (`neg_div`, `field_simp`), and
  `exp(-L) = η/2` (`Real.exp_neg`, `Real.exp_log`).
- `0 < L` follows from `0 < η < 1` (`Real.log_pos`, `one_lt_div`).

**Gotcha**: `rw [harg]` where `harg : 2cL = (√(2cL))²` also rewrites inside
the `√`, producing `√(√…²)`.  Use `hsq : (√(2cL))² = 2cL` and rewrite only
that occurrence.

### L4 `sr_deadline_mean_tail` (headline)

`subst hT`, apply L2 with `T = roundsByDeadline k c D`, then L3 with budget
`v/T`.  The normalization identity is
`2*(v/T)*L = 2*v*L/T`; `simpa [srRadius, div_eq_mul_inv, mul_comm, ...]`.

### L5/L6 latency and contract

`sr_deadline_latency` is L1.  `sr_deadline_contract` is the pair
`⟨L4, by rw [hT]; exact L1⟩`; it is deliberately **not** the headline, because
a bare conjunction hides the fact that the exponent is deadline-indexed.

### L7 `srRadius_antitone`

`roundsByDeadline` is monotone in `D` (`Nat.sub_le_sub_right` then
`Nat.div_le_div_right`).  Since `srRadius` is `√(2vL/T)`, it suffices to show
`2vL/T₂ ≤ 2vL/T₁` for `T₁ ≤ T₂`; `div_le_div_of_nonneg_left` with
`0 ≤ 2vL` and `0 < T₁` closes it.  `0 < L` is again from `0 < η < 1`.

### L8 `sr_deadline_epsilon`

`srRadius_le_of`: `√(2vL/T) ≤ ε ↔ 2vL/T ≤ ε²` (`Real.sqrt_le_left`,
`hε : 0 < ε`), then `2vL ≤ ε² T` by `div_le_iff₀`.  The set
`{ε ≤ |mean|}` is contained in `{r ≤ |mean|}`, so `measureReal_mono` + L4.

### L9 `sr_deadline_of_tail`

One line: `subst hT; exact h _ hT0`.  This is the FloatLib-compatible entry
point: `Certificate.confidence` at budget `T*v` supplies `TailBound`, with no
FloatLib import and no `lakefile` dependency.

## Assumptions and side conditions

| Assumption | Why it is needed | Satisfiable? |
| --- | --- | --- |
| `0 < T` | at `T = 0` Lean's `x/0 = 0` makes the radius `0` and the event `{0 ≤ 0}` the whole space | yes, `T = 100` |
| `0 < v` | at `v = 0`, `HasSubgaussianMGF Y 0` forces `Y =ᵐ 0`, so `{0 ≤ |Y|}` has measure `1 > η` | yes, `v = 1/4` |
| `0 < η < 1` | `log(2/η) > 0`; `η ≥ 1` makes the event trivial or the log nonpositive | yes, `η = 1/10` |
| `iIndepFun X μ` | Hoeffding for the sum | product of fair coins |
| `∀ i < T, HasSubgaussianMGF (X i) v μ` | per-round proxy; FloatLib `Certificate.mgf` supplies it | fair ±1/2 coins, `v = 1/4` |

**Small-`T` vacuity**: with `v = 1/4`, `r(T)² = log(2/η)/(2T)`, so
`r(T) ≥ 1/2` exactly when `T ≤ 2 log(2/η)`.  At `η = 0.05`,
`2 log(2/η) ≈ 5.99`, so `T ≤ 5` is non-informative (the deterministic range
bound `|mean| ≤ 1/2` is stronger).  The informative regime is
`T > 2 log(2/η)` (`T ≥ 6` at `η = 0.05`, where `r ≈ 0.4997`).  The
headline is still true for small `T`, but the audit uses `T = 100` so the
event is neither empty nor full.

## Acceptance plan (G4)

### Vacuity (`audit/vacuity.lean`)

Model: `Ω = Fin 100 → Bool`, `μ = Measure.pi (fun _ => fair coin)`,
`X i ω = if ω i then 1/2 else -1/2` for `i < 100` and `0` otherwise;
`v = 1/4`, `η = 1/10`, `k = 3`, `c = 2`, `D = 203`, hence `T = 100` and
`r = √(2·(1/4)·log 20 / 100) ≈ 0.1224`.

| instance | `ω` | `mean` | claim exercised |
| --- | --- | --- | --- |
| all `true` | `1/2` | `> r` | the tail event is **non-empty** |
| exactly 50 `true` | `0` | `≤ r` | the complement is **non-empty** |
| `T = 1`, all `true` | `1/2` | `r(1) ≈ 1.358 > 1/2` | small-`T` case is true but vacuous |

The file must compile with `lake env lean` exit 0 and `#print axioms` within
`[propext, Classical.choice, Quot.sound]`.  Independence is
`iIndepFun_pi` on `Fin 100` extended by the constant `0`; the per-step MGF is
Mathlib `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` with `a = -1/2`,
`b = 1/2`, `μ[X] = 0`, giving proxy `(‖1‖₊/2)² = 1/4`.

### Mutants (`audit/mutants/*.lean`, each MUST fail `lake env lean`)

1. `mutant_round_up_latency` — replaces `⌊(D−k)/c⌋` by `⌊(D−k)/c⌋ + 1` and
   claims `pipelineLatency k c T ≤ D`.  Killed at `k = 0`, `c = 2`, `D = 3`:
   `T = 2`, latency `4 > 3`.  Shows the floor is load-bearing.
2. `mutant_raw_sum_radius` — states the headline for the **sum**
   `|∑ X_i|` with the mean radius `srRadius v η T`.  Killed at `T = 100`:
   the sum's fluctuations are `√T` times larger; the proof cannot close, and
   the statement is false for the fair-coin witness (all-true gives
   `|∑| = 50`, while the mean radius is `0.122`).  Shows normalization is not
   cosmetic.
3. `mutant_zero_variance` — drops `hv : 0 < v` and instantiates `v = 0` with
   deterministic `X = 0`.  Killed because `srRadius 0 η T = 0` and the event
   `{0 ≤ |0|}` has measure `1 > η`.  Shows the positive-variance premise is
   not decoration.

Optional 4th: `mutant_eta_ge_one` — drops `η < 1` and uses `η = 1`
(`log 2 > 0`, radius positive): the bound is still true, so this is **not** a
mutant; do not include it.

## Risks

| Risk | Mitigation |
| --- | --- |
| Reviewer reads the result as "FloatLib's tail plus arithmetic" | G0 §3.1 states this explicitly; the headline is the deadline curve/inversion, and the tail is cited |
| `iIndepFun_pi` on `Fin 100` extended to `ℕ` is fiddly | blueprint fixes the construction; if it is too costly, use `T = 8` (still informative at `η = 0.05`) or a `Fin T` product with `T = 8` |
| `η`/`log` algebra friction (`exp(-log(2/η)) = η/2`) | already solved in `sketches/Skeleton.lean`; exact tactic script recorded |
| `NNReal.mk` vs `⟨⟩` rewrite failure | use the `hthis` intermediate with the `NNReal.mk` form |
| The task collapses to a corollary | demotion trigger in G0 §7: keep as REFORMALIZATION/engineering and headline the non-normalized negative result |

## Honest scope

- **Not** a new tail inequality.  The tail is Mathlib/FloatLib.
- **Not** a sharp constant; the union-bound factor `2` and the proxy `v` are
  not claimed optimal.
- **Not** a random-latency model.  `T(D)` is deterministic; no coupling
  between SR entropy and cycle count.
- **Not** RTL or cycle-accurate.  `pipelineLatency` is the affine cost model
  `k + cT`; it is not derived from `Core.LatencyRefinement`'s circuit
  semantics (`pipeApprox_latency` has latency `k+1`, a different model).
- **Not** a bit-level SR law; `hsub` is an abstract per-round proxy, and the
  concrete `v = 1/4` instance is supplied by the audit.
- **Not** an optimal scheduler; `⌊(D−k)/c⌋` is the largest fitting round
  count, and the mean error decreases with `T` under the model, so using all
  rounds is weakly optimal.  No claim is made about concurrent jobs or
  queueing.

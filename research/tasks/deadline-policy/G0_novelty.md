# G0 novelty check: `deadline-policy` — deadline-indexed 2:4-vs-dense policy crossover

- **Task id**: `deadline-policy` (issue [#27](https://github.com/kyama17/SilicaMine/issues/27))
- **Date**: 2026-12-01
- **Source**: issue [#27](https://github.com/kyama17/SilicaMine/issues/27)
  "[theme] 期限下の誤差・潜時・コスト三すくみ（end-to-end contract）"
- **Stage-1 survey**: [issue comment](https://github.com/kyama17/SilicaMine/issues/27#issuecomment-7281602959)
  (re-scoped to a policy choice; the three-way tradeoff was dropped there)
- **Probes**: `/tmp/opencode/probe1.lean`, `probe3.lean`, `probe_mask.lean`,
  `bisect2.lean` — the whole headline chain **typechecks today** (see §5), against
  a byte-identical local copy of `srRadius` (the project oleans are not built on
  this host, so the probes cannot import `SilicaMine.Approx.StochasticDeadline`).

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION + artifact**: the error composition is the frozen triangle/softmax-Lipschitz chain; the new content is the *policy decision rule* and its two-sided witnesses |
| Duplicate? | **No** (§3). `mine_map` returns `SIMILAR_EXISTS` because the four *ingredients* are registry targets; the composite is not |
| Mathematical novelty | **None claimed.** The kernel is a rearrangement of two square roots; see §4.6 for exactly how thin it is |
| Artifact novelty | (i) a **computable** policy threshold tied to the deadline index the artifact already owns, (ii) both sides of the iff **witnessed** with concrete parameters, (iii) the corrected composition (the issue's `ε_dot + ε_soft + ε_mask(p)` is false, Stage 1's counterexample) frozen as a non-claim instead of a theorem |
| Both directions witnessed? | **Yes** (§4.5, probed): `T = 1` 2:4 strictly better, `T = 10` dense strictly better, same `(v, η, n, m)` |
| Proceed to G1/Stage 3? | **Yes**, with the non-claims in §7 and the thin-math caveat in §4.6 |
| Kill criteria (issue + Stage 1) | **Not triggered** (§8) |

## 2. What was re-checked, not repeated

Stage 1's five load-bearing claims were verified against the frozen sources.

| Stage-1 claim | Verdict | Evidence |
| --- | --- | --- |
| `B` cancels in `peStepErr`; beat count `K/B` leaves only the `εpe` term decreasing in `B` | **correct**, with a naming warning | `MXFP8Systolic.peStepErr k Sa Sb Ma Mb εa εb εpe = k*(Sa*Sb)*(εa*Mb + Ma*εb + εa*εb) + εpe`; the first factor is the **MX block length**, which the frozen module also calls `k`. Stage 1's `B` *is* that `k`. This new module uses `k` for the **pipeline startup depth**. Do not mix them. |
| cost is not a third axis; `CostRefines` is a deadline relation | **correct** | `research/tasks/rtl-cost/contract.json`; `CostRefines obs D C evt goal := ∀ inp t, evt inp t → ∃ k ≤ D, …`. No value-typed cost exists in the artifact. |
| masking `p` decouples from `T`; the coupling is masking the score operand `W` | **correct** | masking `p` is a post-softmax zeroing: it changes neither the round count nor the radius. `W`-masking changes the accumulated operand, so it shares the same SR rounds. |
| `‖p̃ − p‖₁ ≤ ε_dot`, constant 1, so a separate `ε_soft` double counts | **correct** | `softmax_l1_lipschitz` is stated with constant `1` and the contract records sharpness. |
| mask contributes `2 s₂` ("`√2`/`2` cancellation") | **correct for the `p`-side, wrong bridge for `W`-side** | `Σ_{i∈D(p̃)} p̃_i ≤ √2·√pruneError ≤ √2·√(2 s₂²) = 2 s₂`. For a mask on `W` the sharp bridge is `√2·s₂·‖x‖₂` (§4.3), a factor `√2` smaller. Threshold changes by **2** if the `p`-side value is pasted in — this is mutant 2. |
| `‖δ‖∞` needs a union bound ⇒ `η → η/n` | **correct**, and it needs side conditions Stage 1 omitted | `log(2n/η) > 0` requires `0 < η < 1` **and** `0 < n`; the headline carries all three. |

## 3. Query log

```
python3 scripts/mine_map.py check \
  "deadline-indexed 2:4 sparsity policy crossover softmax score operand" --external
Verdict: SIMILAR_EXISTS (exit 12)
  - [VERIFIED] approx_top2_mask            SilicaMine/Approx/SparseMask.lean
  - [VERIFIED] approx_stochastic_deadline  SilicaMine/Approx/StochasticDeadline.lean
  - [VERIFIED] approx_anytime_refinement   SilicaMine/Approx/AnytimeRefinement.lean
  - [VERIFIED] core_cost_refinement        SilicaMine/Core/CostRefinement.lean
```

`SIMILAR_EXISTS` is the expected verdict and is not a duplicate: the four hits are
the *ingredients* this task composes (mask optimality, deadline index, anytime
policy, deadline cost). None of them states a choice between two policies, and
none of them has a threshold.

Live sources queried on 2026-12-01 (arXiv API, `abs:` queries):

| Query | Hits | Relevant |
| --- | --- | --- |
| `abs:"2:4" AND abs:sparsity AND abs:accuracy AND abs:tradeoff` | 1 | PATCH (learnable tile-level hybrid sparsity, LLM) — empirical |
| `abs:"structured sparsity" AND abs:"formal" AND abs:proof` | **0** | — |
| `abs:"policy selection" AND abs:deadline AND abs:error` | 1 | LLM fine-tuning scheduling — unrelated |

Stage 1's DOI-verified sweep (Timeloop, MAESTRO, QADAM, PROSA/RefinedProsa,
Mishra et al. `2104.08378` for 2:4 = 2× math throughput, Mittal CSUR'16) is the
authoritative prior-art record for this task; the three queries above only check
that nothing *newer* states a certified crossover. Nothing does.

**Gap (precise).** No proof assistant contains "under a deadline, structured
sparsity on the score operand is better **exactly** on one side of a computable
threshold, and both sides are inhabited". The nearest formal objects are the
ingredients themselves. This is a library/decision-rule claim, not a new
inequality.

## 4. The claim, re-derived

### 4.1 Model (frozen)

One attention row `s = W x`, `p = softmax s`, `|ι| = n` logits. A `k`-stage
pipeline with `c` cycles per SR round must finish inside `Bnd` cycles, so

```
T   := roundsByDeadline k c Bnd = (Bnd - k) / c          (frozen, StochasticDeadline)
```

rounds fit. Two policies:

* **dense** — exact `W`, `T` SR rounds;
* **2:4** — `W` masked by the optimal 2:4 mask (two of four magnitudes dropped
  per group), and because 2:4 matmul runs at twice the throughput
  ([Mishra et al., arXiv:2104.08378](https://arxiv.org/abs/2104.08378)) the same
  deadline buys `2T` rounds: `rounds24 k c Bnd := 2 * roundsByDeadline k c Bnd`.

The 2× claim is *modelled*, not re-proved: `rounds24_latency` only checks that
`k + (c/2)·2T ≤ Bnd` when `2 ∣ c`, i.e. that the doubled round count really fits
the same deadline at half the per-round cost. Nothing about hardware.

### 4.2 Deterministic composition: no `ε_soft`

The per-score SR error is controlled simultaneously on all `n` scores by a union
bound, giving the score-level radius

```
r(T) = srRadius v (η/n) T = √( 2 v log(2n/η) / T ) = √(K/T),
K   := crossoverBudget v η n := 2 v log(2n/η).
```

`softmax_l1_lipschitz` (constant **1**) maps a pointwise score error into the ℓ1
weight error with **no extra term**, so

```
‖p̂ − p‖₁ ≤ ‖ŝ − s‖∞ ≤ r(T)   (dense),    ≤ r(2T) + m   (2:4),
```

where `m` is the mask's deterministic score perturbation. `ε_soft` is not a
separate summand — it *is* `r(T)`. Stage 1 is right, and the issue's three-term
formula is not just loose but refutable (Stage 1's counterexample is kept as a
non-claim; we never use the `p`-side form).

Additivity is legitimate because the mask acts on `W` **before** accumulation: the
deterministic mask error and the SR error live on the same operand and are summed
by the triangle inequality, and the confidence `1 − η` is inherited from the SR
part only (the mask term is not probabilistic).

### 4.3 Mask bridge

For a group sorted by non-increasing magnitude, the 2:4 policy drops `{2,3}`; the
`top2-mask` module proves that this is `pruneError`-optimal and that
`w₂² + w₃² ≤ 2 s₂²` with `s₂ := |w 2|`. The induced score perturbation is

```
|Σ_{i∈{2,3}} w_i x_i| ≤ √2 · s₂ · √(Σ_i x_i²) ≤ √2 · s₂ · ‖x‖₂ ,
```

by two-coordinate Cauchy–Schwarz (`|p x + q y| ≤ s(|x|+|y|) ≤ s√2√(x²+y²)`), and
the constant is **attained** at `w = (3,1,1,1)`, `x = (0,0,1,1)/√2`. Hence
`m := maskScoreBound s₂ ‖x‖₂ = √2 s₂ ‖x‖₂` (probed: `two_coord`,
`mask_score_le`).

### 4.4 The crossing threshold

Set `a := √(K/T)`, `b := √(K/(2T)) = a/√2`. Then

```
b + m ≤ a
⟺ m ≤ a (1 − 1/√2)
⟺ m (2 + √2) ≤ a                       [1/(1 − 1/√2) = 2 + √2]
⟺ m² (2 + √2)² ≤ a² = K/T              [both sides ≥ 0]
⟺ T · (6 + 4√2) · m² ≤ K               [(2 + √2)² = 6 + 4√2]
```

so

```
2:4 optimal (weakly)  ⟺  T · (6 + 4√2) · m² ≤ K = 2 v log(2n/η),
```

i.e. `T ≤ K / ((6 + 4√2) m²)`, break-even constant `6 + 4√2 ≈ 11.657`.
**Stage 1's constant is correct**, and the direction is right: a tight deadline
(small `T`) favours 2:4, a loose one favours dense.

### 4.5 Corrections to Stage 1

1. **Constant — confirmed.** `(2 + √2)² = 6 + 4√2`. Check `2·(3+2√2) = 6+4√2`: the
   squared route through `(1+√2)²` and the unsquared route through
   `(1 − 1/√2)² = (3 − 2√2)/2` agree; the cross-factor is exactly 2, which is easy
   to drop by hand. `maskConst_eq` freezes the identity in Lean.
2. **Formal shape — changed.** `⌊(Bnd−k)/c⌋ ≤ K/((6+4√2)m²)` is mathematically
   equivalent but formally worse: it puts a real threshold next to a `Nat` and
   invites a floor/case analysis. The cross-multiplied form
   `(T:ℝ)·(maskConst·m²) ≤ K` needs **no** `Nat.floor` at all, so **there is no case
   split on the threshold** (the requirement-3 question). Only `T > 0` is needed,
   and it is a real hypothesis, not a formality: at `T = 0` the frozen
   `srRadius` evaluates `√(K/0) = √0 = 0` in Lean, i.e. "perfect accuracy". The
   theorem must *exclude* that branch, not reason about it.
3. **The `m` bridge — corrected.** `2 s₂` is the `p`-side quantity, and Stage 1
   itself rejects the `p`-side operator in (a). For `W`-side masking the honest
   value is `√2 s₂ ‖x‖₂`; substituting `2 s₂` inflates the threshold by a factor
   `(2/√2)² = 2`. Frozen as `maskScoreBound` + `mask_score_le`, with `s₂` abstract.
4. **Side conditions — added.** `0 < η < 1`, `0 < n`, `0 < T`, `0 < v`.
5. **Tie handling — stated.** `≤` makes ties optimal on both sides (consistent
   with `top2-mask`'s tie-correct philosophy). Strictness is a companion
   (`policy_crossover_lt`), and the two witnesses use strict inequalities.
6. **`peStepErr`'s `k` is the MX block length**, not the pipeline depth (§2).

### 4.6 How thin the mathematics is

The kernel is a rearrangement of two square roots. Nobody should read this as a
new inequality, and the paper claim must be "the policy decision is a threshold on
the deadline index with constant `(2+√2)²`", not "we prove a new tradeoff". What
is *not* tautological is (i) that the two policies bound **the same** quantity
(ℓ1 error of `p`) through one composition, which is what makes them comparable at
all, (ii) the side of the threshold, and (iii) the existence of witnesses on both
sides — without (iii) the iff would be vacuous and the task should be killed.

### 4.7 Witnesses (concrete, probed)

Parameters `v = 1/2`, `η = 2·e^{−10}`, `n = 1`, `m = 1/2` give
`K = 2·(1/2)·log(2/η) = 10` exactly, `maskConst·m² = (6+4√2)/4 = 1.5 + √2 ≈ 2.914`.

| Side | `T` | threshold | dense `√(K/T)` | 2:4 `√(K/(2T)) + m` | verdict |
| --- | --- | --- | --- | --- | --- |
| 2:4 better | 1 (deadline `k=1, c=1, Bnd=2`) | 2.914 ≤ 10 ✓ | `√10 ≈ 3.162` | `√5 + 1/2 ≈ 2.736` | 2:4 wins by 0.43 |
| dense better | 10 (deadline `Bnd=11`) | 29.14 > 10 ✓ | `√1 = 1` | `√(1/2) + 1/2 ≈ 1.207` | dense wins by 0.21 |

Both are strict, both are in the probed file with clean axioms, so the iff is
**two-sided non-degenerate** and the claim survives its own G4 obligation.

## 5. Feasibility probe (this host, 2026-12-01)

`lake env lean`, Mathlib only (project oleans absent ⇒ local copies of
`srRadius`/`roundsByDeadline`, byte-identical to the frozen definitions), then
re-checked by diff against the frozen source.

| Statement | Status | Axioms |
| --- | --- | --- |
| `crossover {K m} {T}` (kernel of §4.4, keyed on `K`) | **exit 0** | kernel triple |
| `policy_crossover_iff` (headline shape, `srRadius v (η/n)`) | **exit 0** | `[propext, Classical.choice, Quot.sound]` |
| `sparse_witness` (`T = 1`, strict) | **exit 0** | `[propext, Classical.choice, Quot.sound]` |
| `dense_witness` (`T = 10`, strict, via the iff) | **exit 0** | `[propext, Classical.choice, Quot.sound]` |
| `two_coord`, `mask_score_le` (§4.3) | **exit 0** | kernel triple |
| `eta_lt_one`, `log_witness`, `srRadius_witness` | **exit 0** | kernel triple |

Exact names needed (all `Mathlib.Analysis.Real.Sqrt` / `…SpecialFunctions`):

| Need | Name |
| --- | --- |
| `√2·√2 = 2` | `Real.mul_self_sqrt`, `Real.sq_sqrt` |
| `√(2x) = √2·√x` | `Real.sqrt_mul (hx : 0 ≤ x) (y)` |
| monotone sqrt | `Real.sqrt_le_sqrt`, `Real.sqrt_le_sqrt_iff` |
| compare `x` with `√y` | `Real.lt_sqrt (hx : 0 ≤ x)`, `Real.sqrt_lt' (hy : 0 < y)` |
| `x² ≤ y² ↔ \|x\| ≤ \|y\|` | `Real.sq_le_sq` |
| `log` positivity / product / exp | `Real.log_pos`, `Real.log_mul`, `Real.log_exp`, `Real.exp_log`, `Real.exp_zero`, `Real.exp_lt_exp`, `Real.log_le_sub_one_of_pos` |
| division in `ℝ` | `le_div_iff₀`, `div_le_iff₀`, `field_simp` |
| triangle | `abs_add_le`, `abs_mul` |

**Not needed**: `Nat.floor`, `Real.rpow`, measure theory (the tail is inherited,
not re-proved); no case split on `⌊·⌋ = 0`.

Two proof-engineering notes for Stage 3 (worth a `research/memory/failures.jsonl`
row):

* rewriting with a `∀ T, …`-instantiated value lemma
  (`hval : ∀ T, srRadius … T = √(K/T)`) inside a goal whose both sides contain
  `srRadius` **times out at `whnf`** (2 M heartbeats) — the fix is to `set K := …`
  locally and split off `h2T : srRadius … (2*T) = √(K/(2*↑T))` with an explicit
  cast normalisation (`Nat.cast_mul`, `Nat.cast_ofNat`);
* `positivity` cannot prove `0 ≤ √2 − 1` or `0 < 1 + √2`; use `Real.lt_sqrt` to get
  `1 < √2` once and then `linarith`.

## 6. Where the result sits

| Work | What it gives | Why the gap remains |
| --- | --- | --- |
| Mishra et al. `2104.08378`; 2:4 hardware literature | 2:4 = 2× math throughput | an assumption, not a decision rule |
| Timeloop / MAESTRO / QADAM | design-space exploration, measured Pareto fronts | no proof, no threshold, no deadline index |
| PROSA / RefinedProsa | WCET, schedulability, machine-checked | accuracy absent |
| own #2 `softmax_l1_lipschitz`, #4 `top2_mask_optimal`, #5 `sr_deadline_mean_tail`, #9 `CostRefines` | each stage's own inequality/index | no selection rule; each is monotone in its own resource |
| FloatLib | rounding, SR tails | no sparsity, no policy |

The artifact's claim is narrow and checkable: **the four frozen pieces compose
into one decision rule, with both regimes inhabited.**

## 7. Non-claims (frozen into `contract.json`)

1. Real-valued model; no bit-level or MXFP8 block semantics in the policy layer.
2. The SR tail bound is **assumed** (FloatLib `Certificate.confidence` shape via
   `TailBound`), not re-proved; the deadline index is inherited from #5.
3. Independence / sub-Gaussianity assumptions are inherited from the
   `stochastic-deadline` contract unchanged.
4. One attention row, one score matrix `W`; no composition along the sequence
   axis, no multi-head, no batching.
5. No trainability, generalisation, hardware, RTL or energy claim. The 2×
   throughput is a hypothesis (`rounds24`), and `rounds24_latency` only checks the
   deadline arithmetic for even `c`.
6. The 2:4 mask is applied to the **score operand** and its error is the
   unit-metric squared bound (`top2_error_le_two_thirdsq`); no Hessian/OBS
   objective, no quantisation-commutation claim (that is `top2-mask`'s
   counterexample).
7. "Optimal" means *the certified bound is smaller*, not that the true error is
   smaller for every realisation; no minimax or achievability claim.
8. The issue's `ε_dot + ε_soft + ε_mask(p)` composition is **not** claimed — it is
   false (Stage 1's counterexample) and is recorded as a negative result.
9. Large `m` (or small `K`) puts the threshold below 1, i.e. dense wins for every
   feasible deadline; that regime is a legitimate outcome, not a defect.

## 8. Kill-criterion evaluation

| Criterion | Status |
| --- | --- |
| Issue (1): three resources do not couple ⇒ independent optimisation | **not triggered**: `B` is monotone-beneficial and cost *is* the deadline, so the coupling is rank-2 (`T`, policy) — Stage 1 already reduced it; the remaining coupling is real (§4.2) |
| Issue (2): optimum collapses to a finite `decide` table | **not triggered**: the threshold is an inequality in `(v, η, n, m, k, c, Bnd)` |
| Issue (3): composition is only a triangle inequality, the selection does not enter the theorem | **partially at risk, accepted with eyes open**: the composition *is* a triangle inequality + Lipschitz step, but the *selection* is the headline (`policy_crossover_iff`), and §4.6 states the mathematics is thin. This is why the two-sided witnesses are mandatory at G4 |
| Stage 1 (i): mask on `p` ⇒ kill | **not applicable**: mask is on `W` |
| Stage 1 (ii): 2:4 `c/2` cannot be assumed ⇒ kill | **accepted as a hypothesis**: `rounds24` + `rounds24_latency`; if a reviewer rejects exactly-2× throughput, the theorem survives with any `ρ` by replacing `2` in `Is24Optimal` (noted, not implemented) |
| Stage 1 (iii): both-regime witnesses impossible ⇒ kill | **not triggered**: `sparse_witness` and `dense_witness` both typecheck |

**Go.** The honest scale is S–M: a ~250-line module whose value is the decision
rule, the two-sided witnesses and the corrected composition, not a new inequality.

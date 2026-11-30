# Blueprint: `deadline-policy` — deadline-indexed 2:4-vs-dense crossover

## Goal

Freeze the **policy decision rule** for one attention row at a fixed deadline and
prove it end to end:

1. `e2e_l1_le` — a pointwise score error `ε` bounds the weight error
   `∑ |p̂ − p|` by `ε` (the frozen sharp constant `1`), so no `ε_soft` appears;
2. `mask_score_le` — the 2:4 mask on `W` moves a score by at most
   `√2 · s₂ · ‖x‖₂`, and the constant is attained;
3. `policy_crossover_iff` — `Is24Optimal` **iff**
   `T · (maskConst · m²) ≤ crossoverBudget`, `maskConst = 6 + 4√2`;
4. `sparse_witness` / `dense_witness` — concrete parameters on **both** sides,
   realised by actual deadlines `Bnd = 2` and `Bnd = 11`.

## Frozen definitions (`SilicaMine/Approx/DeadlinePolicy.lean`)

```lean
/-- Budget `K = 2 v log(2n/η)`; the union bound over `n` scores is inside. -/
noncomputable def crossoverBudget (v : ℝ≥0) (η : ℝ) (n : ℕ) : ℝ :=
  2 * (v : ℝ) * Real.log (2 * (n : ℝ) / η)

/-- `(2 + √2)² = 2 (1 + √2)²`: the crossover constant. -/
noncomputable def maskConst : ℝ := 6 + 4 * Real.sqrt 2

/-- Per-score radius at confidence `1 − η` over all `n` scores. -/
noncomputable def scoreRadius (v : ℝ≥0) (η : ℝ) (n T : ℕ) : ℝ := srRadius v (η / n) T

/-- Mask-induced ℓ∞ score perturbation `m = √2 s₂ ‖x‖₂`. -/
noncomputable def maskScoreBound (s2 normx : ℝ) : ℝ := Real.sqrt 2 * s2 * normx

/-- Rounds a 2:4 policy completes by the same deadline (2× throughput). -/
def rounds24 (k c D : ℕ) : ℕ := 2 * roundsByDeadline k c D

/-- The 2:4 policy is at least as good as dense at round index `T`. -/
def Is24Optimal (v : ℝ≥0) (η m : ℝ) (n T : ℕ) : Prop :=
  scoreRadius v η n (2 * T) + m ≤ scoreRadius v η n T
```

Headline:

```lean
theorem policy_crossover_iff {v : ℝ≥0} {η m : ℝ} {n T : ℕ}
    (hv : 0 < v) (hη0 : 0 < η) (hη1 : η < 1) (hn : 0 < n) (hm : 0 < m) (hT : 0 < T) :
    Is24Optimal v η m n T ↔ (T : ℝ) * (maskConst * m ^ 2) ≤ crossoverBudget v η n
```

Reading, symbol by symbol:

| Symbol | Meaning | Where it comes from |
| --- | --- | --- |
| `v` | per-round sub-Gaussian proxy of the SR error | frozen `srRadius` |
| `η` | overall confidence `1 − η` | frozen `srRadius` |
| `n` | number of logits in the row | union bound `η ↦ η/n` |
| `T` | `roundsByDeadline k c Bnd` | frozen `roundsByDeadline` |
| `k`, `c`, `Bnd` | startup depth, cycles per round, deadline | frozen `pipelineLatency` / #5 |
| `m` | 2:4 mask's ℓ∞ score perturbation, `√2 s₂ ‖x‖₂` | `maskScoreBound`, `mask_score_le` |
| `s₂` | `\|w 2\|` of a group sorted by decreasing magnitude | frozen `top2-mask` ordering |
| `K` | `crossoverBudget v η n` | `2 v log(2n/η)` |
| `6 + 4√2` | `maskConst`, `≈ 11.657` | `(2 + √2)²` |

`T = 0` is **excluded** by hypothesis: `srRadius v η 0 = √(K/0) = 0` in Lean, i.e.
"infinite accuracy", which is a model artefact, not a feasible policy. This is why
the statement is not made total in `T`.

## Why only one axis survives

`B` (MX block length) is not an axis: in `peStepErr` the block length enters
linearly in the per-beat term and inversely in the beat count `K/B`, so the total
is `K·SaSb(…) + (K/B)·εpe` — decreasing in `B`. Cost is not a second axis either:
the artifact's only cost notion is `CostRefines`, a deadline relation. What
remains is `(T, policy)`, and `T` is pinned by `Bnd` once the policy's per-round
cost is fixed. **The policy is what changes the per-round cost.**

## Lemma DAG (leaf-first)

```
L0 sqrt arithmetic        Real.mul_self_sqrt, Real.sqrt_mul, Real.sq_sqrt, Real.sq_le_sq
   │
   ├── L1 crossover {K m T}            (K/(2T))½ + m ≤ (K/T)½ ↔ T(maskConst·m²) ≤ K   [probed]
   │      │
   │      ├── L2 log bridge            2/(η/n) = 2n/η ⇒ scoreRadius = √(K/T)          [probed]
   │      │      └── L3 policy_crossover_iff                        [headline, probed]
   │      │             ├── L4 deadline_policy_iff  (T := roundsByDeadline k c Bnd)
   │      │             └── L5 policy_crossover_lt  (strict companion)
   │      │
   │      └── L6 witnesses: sparse_witness (T=1), dense_witness (T=10)               [probed]
   │
   ├── L7 two_coord  |p x + q y| ≤ √2 s √(x²+y²)                                       [probed]
   │      └── L8 mask_score_le  ⇒ m = maskScoreBound |w 2| ‖x‖₂                        [probed]
   │             └── L9 mask_score_sharp  (constant attained at w=(3,1,1,1))            [new, easy]
   │
   └── L10 e2e_l1_le  ∑|softmax s' − softmax s| ≤ ε   (frozen softmax_l1_lipschitz)     [not probed: needs project oleans]
          └── L11 e2e_sparse / e2e_dense : the two bounds are bounds on ∑|p̂ − p|
   │
L12 deadline bookkeeping: rounds24_latency (even c), roundsByDeadline_witness
L13 maskConst_eq : maskConst = 2 (1 + √2)²
```

### L1 `crossover` — the kernel

Set `a := √(K/T)`, `b := √(K/(2T))`; then `b = a/√2` (`Real.sqrt_mul` after
`K/T = 2·(K/(2T))`). Chain, exactly as probed:

```
b + m ≤ a
  ↔ (1 + √2) m ≤ b          -- multiply by 1/(1 − 1/√2) = 2 + √2;
                            -- (1+√2)(√2−1) = 1 is the only irrational identity
  ↔ ((1+√2) m)² ≤ b²        -- both sides ≥ 0, sq_le_sq
  ↔ (3 + 2√2) m² ≤ K/(2T)   -- ((1+√2)m)² = (3+2√2)m², b² = K/(2T)
  ↔ T (6 + 4√2) m² ≤ K      -- 2·(3+2√2) = 6+4√2
```

The two irrational identities are discharged by `nlinarith` with the hypothesis
`Real.sqrt 2 * Real.sqrt 2 = 2`. **No floor and no case split on the threshold.**

### L2 `log bridge`

`Real.log (2 / (η/n)) = Real.log (2n/η)` by `congr 1; field_simp` with
`η ≠ 0`, `n ≠ 0`; then `scoreRadius v η n T = √(K/T)` by `unfold srRadius`.

### L3 headline

`set K := crossoverBudget v η n`, derive `0 < K` from `1 < 2n/η`
(`le_div_iff₀` + `0 < η < 1 ≤ n`) and `Real.log_pos`, transfer both `srRadius`
occurrences with a **dedicated** lemma for `2*T` (see the pitfall below), then
apply L1.

**Pitfall (measured, 2 M heartbeats lost).** Rewriting with a
`∀ T, srRadius … T = √(K/T)`-shaped lemma inside a goal whose two sides both
contain `srRadius` times out at `whnf`. Split it:

```lean
have hval : ∀ T : ℕ, srRadius v (η / n) T = Real.sqrt (K / (T : ℝ)) := …
have h2T : srRadius v (η / n) (2 * T) = Real.sqrt (K / (2 * (T : ℝ))) := by
  have := hval (2 * T)
  rwa [show ((2 * T : ℕ) : ℝ) = 2 * (T : ℝ) by rw [Nat.cast_mul, Nat.cast_ofNat]] at this
rw [h2T, hval T]
exact crossover hKpos hm hT
```

Also: `positivity` cannot prove `0 ≤ √2 − 1` or `0 < 1 + √2`; get `1 < √2` from
`Real.lt_sqrt` once and finish with `linarith`.

### L7/L8 mask bridge

`|p x + q y| ≤ s(|x| + |y|) ≤ s √2 √(x² + y²)`, where the second step is
`(|x|+|y|)² ≤ 2(x²+y²)` (`nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x|−|y|)]`)
followed by `Real.sqrt_le_sqrt`. `mask_score_le` instantiates `p = w 2`,
`q = w 3`, `s = |w 2|` under the frozen ordering `|w 3| ≤ |w 2|` and bounds
`x 2² + x 3² ≤ ∑ i, x i²` by `Finset.sum_le_sum_of_subset_of_nonneg`.
`mask_score_sharp` records attainment, so `√2` is not slack.

### L10 composition

`softmax_l1_lipschitz` gives `∑ |softmax (s + δ) − softmax s| ≤ linfNorm δ`;
take `δ := s' − s` and `linfNorm_le` from `∀ j, |s' j − s j| ≤ ε`. This is the
step that makes `Is24Optimal` a statement about the real object and not about two
definitions.

### L12 deadline bookkeeping

`rounds24_latency`: `k + (c/2)·(2T) = k + cT ≤ Bnd` via `Nat.mul_div_cancel'`
under `2 ∣ c`, then the frozen `latency_le`. This is the only place the 2×
throughput hypothesis touches the deadline, and it only *checks* feasibility.

## Witnesses (numbers frozen in the contract)

`v = 1/2`, `η = 2e^{−10}`, `n = 1` ⇒ `K = 10`; `m = 1/2` ⇒ `maskConst·m² = 1.5 + √2`.

| Side | `T` | deadline | dense | 2:4 | strict? |
| --- | --- | --- | --- | --- | --- |
| 2:4 | 1 | `k=1, c=1, Bnd=2` | `√10 = 3.162` | `√5 + 1/2 = 2.736` | yes |
| dense | 10 | `k=1, c=1, Bnd=11` | `1` | `√(1/2) + 1/2 = 1.207` | yes |

Numerics needed: `√5 < 5/2` (`Real.sqrt_lt'`), `3 < √10` (`Real.lt_sqrt`),
`2e^{−10} < 1` (`Real.exp_log` + `Real.log_le_sub_one_of_pos` + `Real.exp_lt_exp`),
`log(2/η) = 10` (`Real.log_exp`). Both witnesses are already machine-checked in
`/tmp/opencode/bisect2.lean` with axioms `[propext, Classical.choice, Quot.sound]`.

## Audit plan (G4)

* `audit/vacuity.lean` — the ten obligations listed in `contract.json`
  `acceptance.vacuity_obligations`, all with concrete numerals.
* `audit/mutants/*.lean` — the three frozen mutants (`mutant_reversed`,
  `mutant_const_62`, `mutant_budget_no_union`), each killed at the stated
  configuration; one `indep_*.lean` mutant is authored at Stage 4 from the
  contract alone. Suggested independent mutant for the reviewer: `m` replaced by
  the `p`-side value `2 s₂` (factor `√2` in `m`, threshold off by 2).
* `scripts/crosscheck/deadline-policy.py` — re-implement
  `2:4 ⟺ T·(6+4√2)m² ≤ 2v log(2n/η)` in exact `fractions` on rational grids and
  check the sign pattern of `√(K/(2T)) + m − √(K/T)` against it, independently of
  Lean. Cheap, and it catches a mis-pasted constant.

## Risk register

| Risk | Mitigation |
| --- | --- |
| the `∀ T` rewrite timeout (R1) | the `set K` + `h2T` recipe above; it is known to work |
| `Real.log`/`Real.exp` numeric side conditions eating the budget | all witness numerics are the four lines listed; nothing else needs `exp`/`log` bounds |
| a reviewer rejecting exact 2× throughput (K4) | `rounds24` is isolated in one definition and one bookkeeping lemma; a `ρ`-parameterised variant is a drop-in replacement, recorded as future work rather than claimed |
| the headline read as deep mathematics | §4.6 of the G0 states it is a rearrangement; the paper-level claim is the decision rule plus two-sided witnesses |

## Budget

`max_rounds: 10`, `max_wall_min: 120`. Leaves: the module is ~250 lines with the
kernel (~60), the bridge (~25), the composition (~10), the witnesses (~40) and
documentation.

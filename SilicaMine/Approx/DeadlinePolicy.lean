import SilicaMine.Approx.SoftmaxSensitivity
import SilicaMine.Approx.SparseMask
import SilicaMine.Approx.StochasticDeadline

/-!
# Deadline-indexed 2:4-versus-dense policy crossover

One attention row has scores `s = W x` and weights `p = softmax s`.  A `k`-stage
pipeline with `c` cycles per stochastic-rounding (SR) round finishes at most
`T = roundsByDeadline k c Bnd` rounds inside a deadline `Bnd` (frozen in
`SilicaMine.Approx.StochasticDeadline`).  Two policies are compared at that
deadline:

* **dense** keeps `W` exact and spends all `T` rounds on SR, with per-score
  radius `√(K/T)` where `K = 2 v log (2n/η)` and the `η ↦ η/n` union bound is
  carried by `K`;
* **2:4** applies the top-2-of-4 mask to `W`, which perturbs each score of the
  row by at most `m = √2 s₂ ‖x‖₂` (`mask_score_le`), and because 2:4 matmul
  runs at twice the throughput the same deadline buys `2T` rounds, so its
  radius is `√(K/(2T)) + m`.

`Is24Optimal` says the certified ℓ1 bound of the 2:4 policy is at most that of
dense.  The headline `policy_crossover_iff` turns the comparison into a
threshold on the round count,

`Is24Optimal v η m n T ↔ T · (6 + 4√2) · m² ≤ 2 v log(2n/η)`,

so a tight deadline favours 2:4 and a loose one favours dense.  The constant is
`(2 + √2)² = 6 + 4√2 ≈ 11.657`.  The statement is the cross-multiplied form, so
no `Nat.floor` and no case split on the threshold is needed; `T = 0` is excluded
because the frozen `srRadius … 0 = 0` reads as "infinite accuracy".

The error composition is the frozen sharp softmax ℓ1 sensitivity (constant `1`)
plus a triangle inequality; the mask constant is the frozen unit-metric squared
bound transported by two-coordinate Cauchy–Schwarz.  The content here is the
decision rule and the two-sided witnesses, not a new inequality.
-/

noncomputable section

set_option autoImplicit false

open scoped NNReal

namespace SilicaMine.Approx

/-! ## Frozen policy data -/

/-- Budget `K = 2 v log(2n/η)`; the union bound over the `n` scores is inside. -/
noncomputable def crossoverBudget (v : ℝ≥0) (η : ℝ) (n : ℕ) : ℝ :=
  2 * (v : ℝ) * Real.log (2 * (n : ℝ) / η)

/-- `(2 + √2)² = 2 (1 + √2)²`: the crossover constant. -/
noncomputable def maskConst : ℝ := 6 + 4 * Real.sqrt 2

/-- Per-score radius at confidence `1 − η` over all `n` scores. -/
noncomputable def scoreRadius (v : ℝ≥0) (η : ℝ) (n T : ℕ) : ℝ :=
  srRadius v (η / n) T

/-- Mask-induced ℓ∞ score perturbation `m = √2 s₂ ‖x‖₂`. -/
noncomputable def maskScoreBound (s2 normx : ℝ) : ℝ :=
  Real.sqrt 2 * s2 * normx

/-- Rounds a 2:4 policy completes by the same deadline (2× throughput). -/
def rounds24 (k c D : ℕ) : ℕ := 2 * roundsByDeadline k c D

/-- The 2:4 policy is at least as good as dense at round index `T`. -/
def Is24Optimal (v : ℝ≥0) (η m : ℝ) (n T : ℕ) : Prop :=
  scoreRadius v η n (2 * T) + m ≤ scoreRadius v η n T

/-! ## The constant -/

/-- `6 + 4√2 = 2 (1 + √2)²`: the hand-expansion identity behind the constant. -/
theorem maskConst_eq : maskConst = 2 * (1 + Real.sqrt 2) ^ 2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold maskConst
  nlinarith

/-- The crossover constant is positive. -/
theorem maskConst_pos : 0 < maskConst := by
  have h0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold maskConst
  linarith

/-! ## The mask bridge -/

/-- Two-coordinate Cauchy–Schwarz: if each coefficient has magnitude at most `s`,
the pair pairing is bounded by `√2 · s · √(x² + y²)`.  The constant `√2` is
attained at `p = q = s = 1`, `x = y = 1/√2`. -/
theorem two_coord (p q x y s : ℝ) (hp : |p| ≤ s) (hq : |q| ≤ s) :
    |p * x + q * y| ≤ Real.sqrt 2 * s * Real.sqrt (x ^ 2 + y ^ 2) := by
  have hs0 : 0 ≤ s := le_trans (abs_nonneg p) hp
  have htri : |p * x + q * y| ≤ |p| * |x| + |q| * |y| := by
    calc |p * x + q * y| ≤ |p * x| + |q * y| := abs_add_le _ _
      _ = |p| * |x| + |q| * |y| := by rw [abs_mul, abs_mul]
  have hcoef : |p| * |x| + |q| * |y| ≤ s * |x| + s * |y| := by
    have h1 : |p| * |x| ≤ s * |x| := mul_le_mul_of_nonneg_right hp (abs_nonneg x)
    have h2 : |q| * |y| ≤ s * |y| := mul_le_mul_of_nonneg_right hq (abs_nonneg y)
    linarith
  have hsq : (|x| + |y|) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]
  have hsum0 : 0 ≤ |x| + |y| := by positivity
  have hle : |x| + |y| ≤ Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2) := by
    have h2 : Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2)
        = Real.sqrt (2 * (x ^ 2 + y ^ 2)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2, Real.le_sqrt hsum0 (by positivity)]
    exact hsq
  calc |p * x + q * y|
      ≤ |p| * |x| + |q| * |y| := htri
    _ ≤ s * |x| + s * |y| := hcoef
    _ = s * (|x| + |y|) := by ring
    _ ≤ s * (Real.sqrt 2 * Real.sqrt (x ^ 2 + y ^ 2)) :=
        mul_le_mul_of_nonneg_left hle hs0
    _ = Real.sqrt 2 * s * Real.sqrt (x ^ 2 + y ^ 2) := by ring

/-- The 2:4 mask on the score operand moves one score by at most
`√2 · s₂ · ‖x‖₂` under the frozen order `|w 3| ≤ |w 2|`. -/
theorem mask_score_le (w x : Fin 4 → ℝ) (h23 : |w 3| ≤ |w 2|) :
    |w 2 * x 2 + w 3 * x 3| ≤
      maskScoreBound |w 2| (Real.sqrt (∑ i, x i ^ 2)) := by
  have hbase := two_coord (w 2) (w 3) (x 2) (x 3) |w 2| le_rfl h23
  have hx23 : x 2 ^ 2 + x 3 ^ 2 ≤ ∑ i, x i ^ 2 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (s := ({2, 3} : Finset (Fin 4))) (t := Finset.univ)
      (f := fun i => x i ^ 2) (by intro i _; simp) (fun i _ _ => sq_nonneg (x i))
    rwa [Finset.sum_pair (f := fun i => x i ^ 2)
      (show (2 : Fin 4) ≠ 3 by decide)] at h
  have hsqrt : Real.sqrt (x 2 ^ 2 + x 3 ^ 2)
      ≤ Real.sqrt (∑ i, x i ^ 2) := Real.sqrt_le_sqrt hx23
  have hnn : (0 : ℝ) ≤ Real.sqrt 2 * |w 2| := by positivity
  have hmono : Real.sqrt 2 * |w 2| * Real.sqrt (x 2 ^ 2 + x 3 ^ 2)
      ≤ Real.sqrt 2 * |w 2| * Real.sqrt (∑ i, x i ^ 2) :=
    mul_le_mul_of_nonneg_left hsqrt hnn
  calc |w 2 * x 2 + w 3 * x 3|
      ≤ Real.sqrt 2 * |w 2| * Real.sqrt (x 2 ^ 2 + x 3 ^ 2) := hbase
    _ ≤ Real.sqrt 2 * |w 2| * Real.sqrt (∑ i, x i ^ 2) := hmono
    _ = maskScoreBound |w 2| (Real.sqrt (∑ i, x i ^ 2)) := by
        unfold maskScoreBound; ring

/-- The mask bound is **attained**: at `w = (3, 1, 1, 1)` and
`x = (0, 0, 1, 1)/√2` the inequality in `mask_score_le` is an equality, so the
`√2` in `m` is not slack. -/
theorem mask_score_sharp :
    |(3 : ℝ) * 0 + 1 * 0 + 1 * (1 / Real.sqrt 2) + 1 * (1 / Real.sqrt 2)|
      = maskScoreBound |(1 : ℝ)| 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 2 := by rw [Real.sqrt_pos]; norm_num
  have hpair : (1 : ℝ) / Real.sqrt 2 + 1 / Real.sqrt 2 = Real.sqrt 2 := by
    field_simp
    nlinarith [hsq]
  have hlhs : (3 : ℝ) * 0 + 1 * 0 + 1 * (1 / Real.sqrt 2) + 1 * (1 / Real.sqrt 2)
      = Real.sqrt 2 := by
    have := hpair
    ring_nf at this ⊢
    exact this
  unfold maskScoreBound
  rw [hlhs, abs_of_nonneg (le_of_lt hpos)]
  ring

/-! ## End-to-end ℓ1 composition -/

/-- A pointwise score error `ε` bounds the weight error `∑ |p̂ − p|` by `ε`
(constant `1`, frozen sharp softmax sensitivity). -/
theorem e2e_l1_le {n : ℕ} [NeZero n] (s s' : Fin n → ℝ) (ε : ℝ)
    (h : ∀ j, |s' j - s j| ≤ ε) :
    (∑ j, |softmax s' j - softmax s j|) ≤ ε := by
  have hshift : s + (s' - s) = s' := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have := softmax_l1_lipschitz_ball s (s' - s) (fun i => by
    simpa [Pi.sub_apply] using h i)
  rwa [hshift] at this

/-! ## The crossover kernel -/

/-- The `log` bridge: the union-bound parameter `η/n` is the same as
`log(2n/η)`. -/
theorem log_bridge {η : ℝ} {n : ℕ} (hη0 : 0 < η) (hn : 0 < n) :
    Real.log (2 / (η / (n : ℝ))) = Real.log (2 * (n : ℝ) / η) := by
  have hn' : ((n : ℝ)) ≠ 0 := ne_of_gt (by exact_mod_cast hn)
  have hη' : η ≠ 0 := ne_of_gt hη0
  congr 1
  field_simp

/-- **Crossover kernel.**  With `a = √(K/T)` and `b = √(K/(2T)) = a/√2`, the
2:4 bound `b + m` is at most the dense bound `a` iff `T (6 + 4√2) m² ≤ K`. -/
theorem crossover {K m : ℝ} {T : ℕ} (hK : 0 < K) (hm : 0 < m) (hT : 0 < T) :
    (Real.sqrt (K / (2 * (T : ℝ))) + m ≤ Real.sqrt (K / (T : ℝ))) ↔
      (T : ℝ) * ((6 + 4 * Real.sqrt 2) * m ^ 2) ≤ K := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by rw [Real.sqrt_pos]; norm_num
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set b : ℝ := Real.sqrt (K / (2 * (T : ℝ))) with hbdef
  set a : ℝ := Real.sqrt (K / (T : ℝ)) with hadef
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = K / (2 * (T : ℝ)) := Real.sq_sqrt (by positivity)
  have haeq : a = Real.sqrt 2 * b := by
    rw [hadef, hbdef,
      show K / (T : ℝ) = 2 * (K / (2 * (T : ℝ))) by field_simp]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hkey : ((1 + Real.sqrt 2) * m) ^ 2 = (3 + 2 * Real.sqrt 2) * m ^ 2 := by
    nlinarith [hsq2]
  have hpos : (0 : ℝ) < (1 + Real.sqrt 2) * m := by
    nlinarith [Real.sqrt_nonneg 2, hm]
  have step1 : (b + m ≤ a) ↔ ((1 + Real.sqrt 2) * m ≤ b) := by
    constructor
    · intro h
      have hc : (0 : ℝ) ≤ 1 + Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
      have hmul := mul_le_mul_of_nonneg_left h hc
      have hb1 : (1 + Real.sqrt 2) * a = (1 + Real.sqrt 2) * b + b := by
        rw [haeq]; nlinarith [hsq2]
      nlinarith [hmul, hb1]
    · intro h
      have hs2 : (1 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hmul := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ Real.sqrt 2 - 1)
      have hid : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by nlinarith [hsq2]
      have h1 : m ≤ (Real.sqrt 2 - 1) * b := by nlinarith [hmul, hid]
      nlinarith [h1, haeq, hsq2, hsqrt2]
  have step2 : ((1 + Real.sqrt 2) * m ≤ b) ↔
      (T : ℝ) * ((6 + 4 * Real.sqrt 2) * m ^ 2) ≤ K := by
    constructor
    · intro h
      have h2 : ((1 + Real.sqrt 2) * m) ^ 2 ≤ b ^ 2 := by nlinarith [h, hb0, hpos]
      rw [hkey, hb2] at h2
      have hmul : (2 * (T : ℝ)) * ((3 + 2 * Real.sqrt 2) * m ^ 2)
          ≤ (2 * (T : ℝ)) * (K / (2 * (T : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have hrhs : (2 * (T : ℝ)) * (K / (2 * (T : ℝ))) = K := by field_simp
      rw [hrhs] at hmul
      nlinarith [hmul, hsq2]
    · intro h
      have hstep : (3 + 2 * Real.sqrt 2) * m ^ 2 ≤ K / (2 * (T : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [h, hsq2]
      have h2 : ((1 + Real.sqrt 2) * m) ^ 2 ≤ b ^ 2 := by rw [hkey, hb2]; exact hstep
      have habs : |(1 + Real.sqrt 2) * m| ≤ |b| := by
        rw [← sq_le_sq]; exact h2
      have hx : |(1 + Real.sqrt 2) * m| = (1 + Real.sqrt 2) * m := abs_of_nonneg (le_of_lt hpos)
      rwa [hx, abs_of_nonneg hb0] at habs
  exact step1.trans step2

/-- **Strict crossover kernel.**  The same chain with `<` on both sides. -/
theorem crossover_lt {K m : ℝ} {T : ℕ} (hK : 0 < K) (hm : 0 < m) (hT : 0 < T) :
    (Real.sqrt (K / (2 * (T : ℝ))) + m < Real.sqrt (K / (T : ℝ))) ↔
      (T : ℝ) * ((6 + 4 * Real.sqrt 2) * m ^ 2) < K := by
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by rw [Real.sqrt_pos]; norm_num
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set b : ℝ := Real.sqrt (K / (2 * (T : ℝ))) with hbdef
  set a : ℝ := Real.sqrt (K / (T : ℝ)) with hadef
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = K / (2 * (T : ℝ)) := Real.sq_sqrt (by positivity)
  have haeq : a = Real.sqrt 2 * b := by
    rw [hadef, hbdef,
      show K / (T : ℝ) = 2 * (K / (2 * (T : ℝ))) by field_simp]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hkey : ((1 + Real.sqrt 2) * m) ^ 2 = (3 + 2 * Real.sqrt 2) * m ^ 2 := by
    nlinarith [hsq2]
  have hpos : (0 : ℝ) < (1 + Real.sqrt 2) * m := by
    nlinarith [Real.sqrt_nonneg 2, hm]
  have step1 : (b + m < a) ↔ ((1 + Real.sqrt 2) * m < b) := by
    constructor
    · intro h
      have hm_lt : m < (Real.sqrt 2 - 1) * b := by nlinarith [haeq, hsq2, h]
      have hmul := mul_lt_mul_of_pos_left hm_lt
        (by linarith [Real.sqrt_nonneg 2] : (0 : ℝ) < Real.sqrt 2 + 1)
      have hid : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by nlinarith [hsq2]
      nlinarith [hmul, hid]
    · intro h
      have hsp : (0 : ℝ) < Real.sqrt 2 - 1 := by
        have : (1 : ℝ) < Real.sqrt 2 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      have hmul := mul_lt_mul_of_pos_left h hsp
      have hid : (Real.sqrt 2 - 1) * (1 + Real.sqrt 2) = 1 := by nlinarith [hsq2]
      have hm_lt : m < (Real.sqrt 2 - 1) * b := by nlinarith [hmul, hid]
      nlinarith [haeq, hm_lt]
  have step2 : ((1 + Real.sqrt 2) * m < b) ↔
      (T : ℝ) * ((6 + 4 * Real.sqrt 2) * m ^ 2) < K := by
    constructor
    · intro h
      have h2 : ((1 + Real.sqrt 2) * m) ^ 2 < b ^ 2 := by
        have hsum : 0 < (1 + Real.sqrt 2) * m + b := by linarith
        have hdiff : (1 + Real.sqrt 2) * m - b < 0 := by linarith
        have hmul := mul_neg_of_pos_of_neg hsum hdiff
        nlinarith [hmul]
      rw [hkey, hb2] at h2
      have hmul : (2 * (T : ℝ)) * ((3 + 2 * Real.sqrt 2) * m ^ 2)
          < (2 * (T : ℝ)) * (K / (2 * (T : ℝ))) :=
        mul_lt_mul_of_pos_left h2 (by positivity)
      have hrhs : (2 * (T : ℝ)) * (K / (2 * (T : ℝ))) = K := by field_simp
      rw [hrhs] at hmul
      nlinarith [hmul, hsq2]
    · intro h
      have hstep : (3 + 2 * Real.sqrt 2) * m ^ 2 < K / (2 * (T : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith [h, hsq2]
      have h2 : ((1 + Real.sqrt 2) * m) ^ 2 < b ^ 2 := by rw [hkey, hb2]; exact hstep
      have habs : |(1 + Real.sqrt 2) * m| < |b| := by
        rw [← sq_lt_sq]; exact h2
      have hx : |(1 + Real.sqrt 2) * m| = (1 + Real.sqrt 2) * m := abs_of_nonneg (le_of_lt hpos)
      rwa [hx, abs_of_nonneg hb0] at habs
  exact step1.trans step2

/-- **Headline.**  The 2:4 policy is at least as good as dense at round index
`T` iff the cross-multiplied threshold inequality holds. -/
theorem policy_crossover_iff {v : ℝ≥0} {η m : ℝ} {n T : ℕ}
    (hv : 0 < v) (hη0 : 0 < η) (hη1 : η < 1) (hn : 0 < n) (hm : 0 < m) (hT : 0 < T) :
    Is24Optimal v η m n T ↔ (T : ℝ) * (maskConst * m ^ 2) ≤ crossoverBudget v η n := by
  have hlog := log_bridge (η := η) (n := n) hη0 hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set K : ℝ := 2 * (v : ℝ) * Real.log (2 * (n : ℝ) / η) with hKdef
  have hKpos : 0 < K := by
    have hv' : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have h1 : (1 : ℝ) < 2 * (n : ℝ) / η := by
      rw [lt_div_iff₀ hη0]
      nlinarith
    have := Real.log_pos h1
    rw [hKdef]; nlinarith
  have hval : ∀ T : ℕ, scoreRadius v η n T = Real.sqrt (K / (T : ℝ)) := by
    intro T
    unfold scoreRadius srRadius
    rw [hlog, ← hKdef]
  have h2T : scoreRadius v η n (2 * T) = Real.sqrt (K / (2 * (T : ℝ))) := by
    have := hval (2 * T)
    rwa [show ((2 * T : ℕ) : ℝ) = 2 * (T : ℝ) by rw [Nat.cast_mul, Nat.cast_ofNat]] at this
  rw [Is24Optimal, h2T, hval T]
  have hK' : crossoverBudget v η n = K := by rw [crossoverBudget, hKdef]
  rw [hK']
  exact crossover hKpos hm hT

/-- The strict companion: a strict threshold inequality gives a strict error
separation. -/
theorem policy_crossover_lt {v : ℝ≥0} {η m : ℝ} {n T : ℕ}
    (hv : 0 < v) (hη0 : 0 < η) (hη1 : η < 1) (hn : 0 < n) (hm : 0 < m) (hT : 0 < T)
    (hlt : (T : ℝ) * (maskConst * m ^ 2) < crossoverBudget v η n) :
    scoreRadius v η n (2 * T) + m < scoreRadius v η n T := by
  have hlog := log_bridge (η := η) (n := n) hη0 hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set K : ℝ := 2 * (v : ℝ) * Real.log (2 * (n : ℝ) / η) with hKdef
  have hKpos : 0 < K := by
    have hv' : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have h1 : (1 : ℝ) < 2 * (n : ℝ) / η := by
      rw [lt_div_iff₀ hη0]
      nlinarith
    have := Real.log_pos h1
    rw [hKdef]; nlinarith
  have hval : ∀ T : ℕ, scoreRadius v η n T = Real.sqrt (K / (T : ℝ)) := by
    intro T
    unfold scoreRadius srRadius
    rw [hlog, ← hKdef]
  have h2T : scoreRadius v η n (2 * T) = Real.sqrt (K / (2 * (T : ℝ))) := by
    have := hval (2 * T)
    rwa [show ((2 * T : ℕ) : ℝ) = 2 * (T : ℝ) by rw [Nat.cast_mul, Nat.cast_ofNat]] at this
  rw [h2T, hval T]
  have hK' : crossoverBudget v η n = K := by rw [crossoverBudget, hKdef]
  rw [hK'] at hlt
  exact (crossover_lt hKpos hm hT).2 hlt

/-! ## Deadline bookkeeping -/

/-- The doubled round count fits the same deadline when `2 ∣ c`. -/
theorem rounds24_latency (k c D : ℕ) (hk : k ≤ D) (hc : 2 ∣ c) :
    k + (c / 2) * rounds24 k c D ≤ D := by
  unfold rounds24 roundsByDeadline
  obtain ⟨d, rfl⟩ := hc
  have h1 : (2 * d) / 2 = d := by omega
  rw [h1]
  have h2 : d * (2 * ((D - k) / (2 * d))) = (2 * d) * ((D - k) / (2 * d)) := by ring
  rw [h2]
  have h3 : (2 * d) * ((D - k) / (2 * d)) ≤ D - k := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  omega

/-- The deadline-indexed companion: instantiate the round index with the frozen
`roundsByDeadline`. -/
theorem deadline_policy_iff {v : ℝ≥0} {η m : ℝ} {n k c Bnd T : ℕ}
    (hv : 0 < v) (hη0 : 0 < η) (hη1 : η < 1) (hn : 0 < n) (hm : 0 < m)
    (hk : k ≤ Bnd) (hT : T = roundsByDeadline k c Bnd) (hT0 : 0 < T) :
    Is24Optimal v η m n T ↔ (T : ℝ) * (maskConst * m ^ 2) ≤ crossoverBudget v η n := by
  subst hT
  exact policy_crossover_iff hv hη0 hη1 hn hm hT0

/-- The two frozen deadline witness values. -/
theorem roundsByDeadline_witness :
    roundsByDeadline 1 1 2 = 1 ∧ roundsByDeadline 1 1 11 = 10 := by
  constructor <;> unfold roundsByDeadline <;> norm_num

/-! ## Witness parameters -/

/-- Witness parameters: `n = 1`, `η = 2e^{−10}` gives `log(2n/η) = 10`. -/
theorem log_witness : Real.log (2 * (1 : ℝ) / (2 * Real.exp (-10))) = 10 := by
  have h : 2 * (1 : ℝ) / (2 * Real.exp (-10)) = Real.exp 10 := by
    rw [Real.exp_neg]
    field_simp
  rw [h, Real.log_exp]

/-- The witness `η = 2e^{−10}` is below `1`. -/
theorem eta_lt_one : (2 : ℝ) * Real.exp (-10) < 1 := by
  have hpos : (0 : ℝ) < 2 * Real.exp (-10) := by positivity
  have hlog : Real.log (2 * Real.exp (-10)) < 0 := by
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero (-10)), Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc (2 : ℝ) * Real.exp (-10) = Real.exp (Real.log (2 * Real.exp (-10))) :=
        (Real.exp_log hpos).symm
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hlog
    _ = 1 := Real.exp_zero

/-- At the witness parameters the score radius is the closed form
`√(10/T)`. -/
theorem scoreRadius_witness (T : ℕ) :
    scoreRadius (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 T = Real.sqrt (10 / (T : ℝ)) := by
  unfold scoreRadius srRadius
  rw [log_bridge (η := 2 * Real.exp (-10)) (n := 1) (by positivity) (by norm_num)]
  have h1 : (((1 : ℕ) : ℝ)) = 1 := by norm_num
  rw [h1, log_witness]
  congr 1
  push_cast
  ring

/-- **Sparse wins under a tight deadline** (`T = 1`, `m = 1/2`). -/
theorem sparse_witness :
    scoreRadius (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 (2 * 1) + 1 / 2
      < scoreRadius (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 1 := by
  rw [scoreRadius_witness 2, scoreRadius_witness 1]
  norm_num only [Nat.cast_ofNat]
  have h5 : Real.sqrt 5 < 5 / 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 5 / 2)]; norm_num
  have h10 : (3 : ℝ) < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  linarith

/-- **Dense wins under a loose deadline** (`T = 10`, `m = 1/2`). -/
theorem dense_witness :
    scoreRadius (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 10
      < scoreRadius (1 / 2 : ℝ≥0) (2 * Real.exp (-10)) 1 (2 * 10) + 1 / 2 := by
  rw [scoreRadius_witness 10, scoreRadius_witness 20]
  norm_num only [Nat.cast_ofNat]
  have h : (1 / 2 : ℝ) < Real.sqrt (1 / 2) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  linarith

end SilicaMine.Approx

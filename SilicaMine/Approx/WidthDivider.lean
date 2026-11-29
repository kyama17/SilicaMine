import Mathlib

set_option autoImplicit false

/-!
# W-bit truncation of the restoring divider

A fixed-point datapath computes `a / b` by shifting the dividend left by `k`
bits and running a restoring divider for `k` steps.  Once its operands fit, the
`k`-step recurrence is exact (FloatLib `natQuotientSteps_div_mod`,
`q_n = (a * 2^n) / den`); the only loss modelled here is what the `W`-bit
shifter destroys *before* the division starts.  The datapath keeps the low `W`
bits of the shifted dividend and then divides:

`widthShiftDiv W k a b = ((a * 2^k) % 2^W) / b`,

read as the fixed-point value `q̂ / 2^k` against the exact value `a / b`.

The results are:

* `width_div_error_eq` — the exact decomposition
  `a/b - q̂/2^k = (m * 2^W + s) / (b * 2^k)` with `m = (a * 2^k) / 2^W` and
  `s = (a * 2^k) % 2^W % b`: the discarded high bits and the division residue
  add up.
* `width_div_feasible` — if the shifted dividend fits (`a * 2^k < 2^W`) the
  truncation is a no-op and the error is strictly below `2^-k`.
* `width_div_sharp` — for a `W`-bit divisor `b ≤ 2^W` the `2^-k` guarantee holds
  exactly on that region: a genuine iff, not just a sufficient condition.
* `width_div_error_le_ratio`, `width_div_error_le_one` — the error never exceeds
  `a/b`, hence never exceeds `1` when `a ≤ b`.
* `width_div_worst` — at `k = W` and `a = b = 2^W - 1` the shifted dividend wraps
  to zero, the divider returns `q̂ = 0` instead of `1`, and the error is exactly
  `1`.
* `width_div_rel` — the relative-error corollary, which additionally needs the
  normalisation `b ≤ a`.

This is an integer-datapath model: no claim is made about rounding (the divider
truncates), about SystemVerilog, timing or synthesis.  The unbounded-`Nat`
invariant is FloatLib's, cited and not re-proved.
-/

namespace SilicaMine.Approx

/-- A `W`-bit shifter feeds a `W`-bit divider: shift left by `k`, keep the low
`W` bits of the shifted dividend, then divide by `b` (floor). -/
def widthShiftDiv (W k a b : Nat) : Nat := ((a * 2 ^ k) % 2 ^ W) / b

/-- Exact error decomposition.  With `X = a * 2^k`, `m = X / 2^W`,
`s = (X % 2^W) % b`, the absolute error of the truncated divider is
`(m * 2^W + s) / (b * 2^k)`: the wrap term and the division residue add. -/
theorem width_div_error_eq {W k a b : Nat} (hb : 0 < b) :
    (a : ℝ) / b - (widthShiftDiv W k a b : ℝ) / 2 ^ k =
      ((((a * 2 ^ k) / 2 ^ W) * 2 ^ W + (a * 2 ^ k) % 2 ^ W % b : ℕ) : ℝ) /
        ((b : ℝ) * 2 ^ k) := by
  have htpos : (0 : ℝ) < 2 ^ k := pow_pos (by norm_num) k
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  set X := a * 2 ^ k
  set m := X / 2 ^ W
  set Y := X % 2 ^ W
  set q := Y / b
  set s := Y % b
  have h1 : 2 ^ W * m + Y = X := Nat.div_add_mod X (2 ^ W)
  have h2 : b * q + s = Y := Nat.div_add_mod Y b
  have hX : X = b * q + (m * 2 ^ W + s) := by
    rw [← h1, ← h2]; ring
  have hq : widthShiftDiv W k a b = q := rfl
  rw [hq]
  have hXa : (X : ℝ) = (a : ℝ) * 2 ^ k := by
    dsimp only [X]; push_cast; rfl
  have hmain : (a : ℝ) / b - (q : ℝ) / 2 ^ k =
      ((X : ℝ) - (b : ℝ) * (q : ℝ)) / ((b : ℝ) * 2 ^ k) := by
    rw [hXa]; field_simp
  rw [hmain]
  have hXc : (b : ℝ) * (q : ℝ) + ((m : ℝ) * (2 : ℝ) ^ W + (s : ℝ)) = (X : ℝ) := by
    rw [hX]; push_cast; ring
  have hcast : ((m * 2 ^ W + s : ℕ) : ℝ) = (m : ℝ) * (2 : ℝ) ^ W + (s : ℝ) := by
    push_cast; ring
  have hnum : (X : ℝ) - (b : ℝ) * (q : ℝ) =
      ((m * 2 ^ W + s : ℕ) : ℝ) := by
    rw [hcast]; linarith
  rw [hnum]

/-- Feasible region: if the shifted dividend fits in `W` bits, truncation is a
no-op and the reported value is within `2^-k` of `a/b`. -/
theorem width_div_feasible {W k a b : Nat} (hb : 0 < b)
    (hfit : a * 2 ^ k < 2 ^ W) :
    |(widthShiftDiv W k a b : ℝ) / 2 ^ k - (a : ℝ) / b| < 1 / 2 ^ k := by
  have htpos : (0 : ℝ) < 2 ^ k := pow_pos (by norm_num) k
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hm : (a * 2 ^ k) / 2 ^ W = 0 := Nat.div_eq_of_lt hfit
  have hY : (a * 2 ^ k) % 2 ^ W = a * 2 ^ k := Nat.mod_eq_of_lt hfit
  have hs : (a * 2 ^ k) % b < b := Nat.mod_lt _ hb
  have hrw := width_div_error_eq (W := W) (k := k) (a := a) (b := b) hb
  have hnonneg : 0 ≤ (a : ℝ) / b - (widthShiftDiv W k a b : ℝ) / 2 ^ k := by
    rw [hrw, hm, hY]
    positivity
  rw [abs_sub_comm, abs_of_nonneg hnonneg, hrw, hm, hY]
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (b : ℝ) * 2 ^ k)]
  have hs' : (((a * 2 ^ k) % b : ℕ) : ℝ) < (b : ℝ) := by exact_mod_cast hs
  have hcalc : (1 / (2 : ℝ) ^ k) * ((b : ℝ) * 2 ^ k) = b := by field_simp
  rw [hcalc]
  simpa using hs'

/-- Sharp threshold: for a `W`-bit divisor `b ≤ 2^W`, the `2^-k` bound holds
exactly on the feasible region. -/
theorem width_div_sharp {W k a b : Nat} (hb : 0 < b) (hbW : b ≤ 2 ^ W) :
    |(widthShiftDiv W k a b : ℝ) / 2 ^ k - (a : ℝ) / b| < 1 / 2 ^ k ↔
      a * 2 ^ k < 2 ^ W := by
  refine ⟨?_, width_div_feasible hb⟩
  intro hlt
  by_contra hge
  push Not at hge
  have htpos : (0 : ℝ) < 2 ^ k := pow_pos (by norm_num) k
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  set X := a * 2 ^ k
  set m := X / 2 ^ W
  set s := X % 2 ^ W % b
  have hm : 1 ≤ m := by
    rw [Nat.one_le_iff_ne_zero]
    intro hzero
    rw [Nat.div_eq_zero_iff_lt (by positivity : (0 : Nat) < 2 ^ W)] at hzero
    omega
  have hrw := width_div_error_eq (W := W) (k := k) (a := a) (b := b) hb
  have hnonneg : 0 ≤ (a : ℝ) / b - (widthShiftDiv W k a b : ℝ) / 2 ^ k := by
    rw [hrw]; positivity
  rw [abs_sub_comm, abs_of_nonneg hnonneg, hrw] at hlt
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (b : ℝ) * 2 ^ k)] at hlt
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hbW' : (b : ℝ) ≤ (2 : ℝ) ^ W := by
    have : (b : ℝ) ≤ ((2 ^ W : ℕ) : ℝ) := by exact_mod_cast hbW
    simpa using this
  have hpow : (0 : ℝ) < (2 : ℝ) ^ W := by positivity
  have hnum : (b : ℝ) ≤ ((m * 2 ^ W + s : ℕ) : ℝ) := by
    have hcast : ((m * 2 ^ W + s : ℕ) : ℝ) = (m : ℝ) * (2 : ℝ) ^ W + (s : ℝ) := by
      push_cast; ring
    rw [hcast]
    nlinarith [show (0 : ℝ) ≤ (s : ℝ) by positivity]
  have hcalc : (1 / (2 : ℝ) ^ k) * ((b : ℝ) * 2 ^ k) = b := by field_simp
  rw [hcalc] at hlt
  linarith

/-- The error never exceeds `a/b`. -/
theorem width_div_error_le_ratio {W k a b : Nat} (hb : 0 < b) :
    |(widthShiftDiv W k a b : ℝ) / 2 ^ k - (a : ℝ) / b| ≤ (a : ℝ) / b := by
  have htpos : (0 : ℝ) < 2 ^ k := pow_pos (by norm_num) k
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hrw := width_div_error_eq (W := W) (k := k) (a := a) (b := b) hb
  have hnonneg : 0 ≤ (a : ℝ) / b - (widthShiftDiv W k a b : ℝ) / 2 ^ k := by
    rw [hrw]; positivity
  rw [abs_sub_comm, abs_of_nonneg hnonneg]
  rw [hrw, div_le_iff₀ (by positivity : (0 : ℝ) < (b : ℝ) * 2 ^ k)]
  have hnat : (a * 2 ^ k) / 2 ^ W * 2 ^ W + (a * 2 ^ k) % 2 ^ W % b ≤ a * 2 ^ k := by
    have h1 : 2 ^ W * ((a * 2 ^ k) / 2 ^ W) + (a * 2 ^ k) % 2 ^ W = a * 2 ^ k :=
      Nat.div_add_mod (a * 2 ^ k) (2 ^ W)
    have h2 : (a * 2 ^ k) % 2 ^ W % b ≤ (a * 2 ^ k) % 2 ^ W := Nat.mod_le _ _
    rw [Nat.mul_comm ((a * 2 ^ k) / 2 ^ W) (2 ^ W)]
    omega
  have hcastR : ((((a * 2 ^ k) / 2 ^ W) * 2 ^ W + (a * 2 ^ k) % 2 ^ W % b : ℕ) : ℝ) ≤
      (a : ℝ) * 2 ^ k := by
    have := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast at this ⊢
    linarith
  have hab : (a : ℝ) / b * ((b : ℝ) * 2 ^ k) = (a : ℝ) * 2 ^ k := by field_simp
  rw [hab]
  exact hcastR

/-- If `a ≤ b` the truncated divider's error never exceeds `1`. -/
theorem width_div_error_le_one {W k a b : Nat} (hb : 0 < b) (hab : a ≤ b) :
    |(widthShiftDiv W k a b : ℝ) / 2 ^ k - (a : ℝ) / b| ≤ 1 := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have h := width_div_error_le_ratio (W := W) (k := k) (a := a) (b := b) hb
  have hle : (a : ℝ) / b ≤ 1 := by
    rw [div_le_one hbpos]
    exact_mod_cast hab
  linarith

/-- Worst case, integer form: at `k = W` with `a = b = 2^W - 1` the
self-dividing numerator wraps to zero, so the truncated divider returns `0`
instead of `1`. -/
theorem width_div_worst_eq_zero (W : Nat) (_hW : 0 < W) :
    widthShiftDiv W W (2 ^ W - 1) (2 ^ W - 1) = 0 := by
  have hmod : (2 ^ W - 1) * 2 ^ W % 2 ^ W = 0 := by
    rw [Nat.mul_comm, Nat.mul_mod_right]
  simp only [widthShiftDiv, hmod, Nat.zero_div]

/-- Worst case, error form: the bound of `width_div_error_le_one` is attained —
the absolute error is exactly `1`. -/
theorem width_div_worst (W : Nat) (hW : 0 < W) :
    |(widthShiftDiv W W (2 ^ W - 1) (2 ^ W - 1) : ℝ) / 2 ^ W - 1| = 1 := by
  rw [width_div_worst_eq_zero W hW]
  simp

/-- Relative-error corollary (needs the normalisation `b ≤ a`, as Stage 1
noted: the absolute form is the honest primary statement). -/
theorem width_div_rel {W k a b : Nat} (hb : 0 < b) (hba : b ≤ a)
    (hfit : a * 2 ^ k < 2 ^ W) :
    |(widthShiftDiv W k a b : ℝ) / 2 ^ k - (a : ℝ) / b| < (1 / 2 ^ k) * ((a : ℝ) / b) := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hapos : (0 : ℝ) < a := by
    have : 0 < a := lt_of_lt_of_le hb hba
    exact_mod_cast this
  have h := width_div_feasible (W := W) (k := k) (a := a) (b := b) hb hfit
  have h1 : (1 : ℝ) ≤ (a : ℝ) / b := by
    rw [le_div_iff₀ hbpos]
    simpa using (by exact_mod_cast hba : (b : ℝ) ≤ (a : ℝ))
  have hle : (1 / 2 ^ k : ℝ) ≤ (1 / 2 ^ k) * ((a : ℝ) / b) := by
    nlinarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ k by positivity]
  linarith

end SilicaMine.Approx

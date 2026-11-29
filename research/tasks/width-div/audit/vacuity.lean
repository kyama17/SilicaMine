import SilicaMine.Approx.WidthDivider

/-!
# Vacuity witnesses for `width-div`

The frozen model must be satisfiable and the theorems non-trivial.  At `W = 8`,
`k = 4` all four regimes are exhibited, each with the reported quotient computed
on the `Nat` side and the real inequality closed by the theorem:

| instance | `a` | `b` | claim exercised |
| --- | --- | --- | --- |
| inside, nonzero residual | 15 | 7 | `q̂ = 34`, error `1/56 < 1/16` |
| inside, exact | 15 | 15 | `q̂ = 16`, error `0` |
| boundary | 16 | 17 | `X = 2^8`, `q̂ = 0`, error `16/17 > 1/16` |
| worst case | `2^W - 1` | `2^W - 1` | `k = W`, error `1` |

If a hypothesis of `width_div_feasible` became unsatisfiable, the first row
would already fail: it supplies explicit witnesses for `0 < b` and
`a * 2^k < 2^W`.
-/

namespace SilicaMine.Approx

/-- Inside the feasible region, nonzero residual: the datapath reports `34`. -/
example : widthShiftDiv 8 4 15 7 = 34 := by decide

/-- ... and the exact decomposition instantiates to a concrete formula. -/
example : ((15 : ℕ) : ℝ) / ((7 : ℕ) : ℝ) -
      (widthShiftDiv 8 4 15 7 : ℝ) / 2 ^ 4 =
    ((((15 * 2 ^ 4) / 2 ^ 8) * 2 ^ 8 + (15 * 2 ^ 4) % 2 ^ 8 % 7 : ℕ) : ℝ) /
      ((7 : ℝ) * 2 ^ 4) :=
  width_div_error_eq (W := 8) (k := 4) (a := 15) (b := 7) (by norm_num)

/-- ... whose right-hand side evaluates to the nonzero error `1/56`. -/
example : ((((15 * 2 ^ 4) / 2 ^ 8) * 2 ^ 8 + (15 * 2 ^ 4) % 2 ^ 8 % 7 : ℕ) : ℝ) /
      ((7 : ℝ) * 2 ^ 4) = 1 / 56 := by
  norm_num

/-- ... which is strictly below `2^-4 = 1/16` (the headline bound). -/
example : |(widthShiftDiv 8 4 15 7 : ℝ) / 2 ^ 4 - (15 : ℝ) / 7| < 1 / 2 ^ 4 :=
  width_div_feasible (by norm_num) (by norm_num)

/-- Inside the feasible region, exact division: the error is zero, not just
small, so the bound is not attained here (`s < b`). -/
example : widthShiftDiv 8 4 15 15 = 16 := by decide

example : |(widthShiftDiv 8 4 15 15 : ℝ) / 2 ^ 4 - (15 : ℝ) / 15| < 1 / 2 ^ 4 :=
  width_div_feasible (by norm_num) (by norm_num)

/-- Boundary: `a * 2^k = 2^8` is *outside* the region and the error `16/17`
exceeds `2^-4`; this is the `→` direction of `width_div_sharp`. -/
example : ¬ (|(widthShiftDiv 8 4 16 17 : ℝ) / 2 ^ 4 -
      ((16 : ℕ) : ℝ) / ((17 : ℕ) : ℝ)| < 1 / 2 ^ 4) := by
  rw [width_div_sharp (W := 8) (k := 4) (a := 16) (b := 17)
    (by norm_num) (by norm_num : 17 ≤ 2 ^ 8)]
  norm_num

/-- The sharp iff is non-vacuous on both sides at the same operands. -/
example : (|(widthShiftDiv 8 4 16 17 : ℝ) / 2 ^ 4 -
      ((16 : ℕ) : ℝ) / ((17 : ℕ) : ℝ)| < 1 / 2 ^ 4) ↔
    16 * 2 ^ 4 < 2 ^ 8 :=
  width_div_sharp (by norm_num) (by norm_num)

/-- `a ≤ b` gives the `≤ 1` bound (attained below). -/
example : |(widthShiftDiv 8 4 15 15 : ℝ) / 2 ^ 4 - (15 : ℝ) / 15| ≤ 1 :=
  width_div_error_le_one (by norm_num) (by norm_num)

/-- Worst case: `k = W = 8`, `a = b = 2^8 - 1` wraps the shifted dividend to
zero, so the divider returns `0` while the exact value is `1`. -/
example : widthShiftDiv 8 8 (2 ^ 8 - 1) (2 ^ 8 - 1) = 0 := by decide

example : |(widthShiftDiv 8 8 (2 ^ 8 - 1) (2 ^ 8 - 1) : ℝ) / 2 ^ 8 - 1| = 1 :=
  width_div_worst 8 (by norm_num)

/-- The relative corollary needs `b ≤ a`; at `b = a = 7`, `a = 15`, `k = 4` it
applies and gives the relative form. -/
example : |(widthShiftDiv 8 4 15 7 : ℝ) / 2 ^ 4 - (15 : ℝ) / 7| <
    (1 / 2 ^ 4) * ((15 : ℝ) / 7) :=
  width_div_rel (by norm_num) (by norm_num) (by norm_num)

end SilicaMine.Approx

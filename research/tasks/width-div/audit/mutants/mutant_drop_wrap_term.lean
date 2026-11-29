/-
MUTANT (must be rejected): the exact decomposition `width_div_error_eq` is
stated with only the division residue, dropping the wrap term `m * 2^W` — the
classic "the discarded high bits are zero" bug.

It is false as soon as the shift wraps: at `W = 8`, `k = 4`, `a = 16`, `b = 17`
the shifted dividend is `2^8`, so `m = 1`, `Y = 0`, `s = 0`; the true error is
`16/17` while the wrap-free right-hand side is `0`.
-/
import SilicaMine.Approx.WidthDivider

namespace SilicaMine.Approx

/-- The mutant's decomposition: the error equals `s / (b * 2^k)` with
`s = (a * 2^k) % 2^W % b`, with the high-bit wrap omitted. -/
theorem mutant_drop_wrap_term :
    (16 : ℝ) / 17 - (widthShiftDiv 8 4 16 17 : ℝ) / 2 ^ 4 =
      (((16 * 2 ^ 4) % 2 ^ 8 % 17 : ℕ) : ℝ) / ((17 : ℝ) * 2 ^ 4) := by
  norm_num [widthShiftDiv]

end SilicaMine.Approx

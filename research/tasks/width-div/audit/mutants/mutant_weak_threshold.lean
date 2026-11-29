/-
MUTANT (must be rejected): the threshold in `width_div_sharp` is weakened from
`<` to `≤`, i.e. the boundary `a * 2^k = 2^W` is claimed to still meet the
`2^-k` bound.

It does not: at `W = 8`, `k = 4`, `a = 16`, `b = 17` the shifted dividend is
exactly `2^8`, which truncates to `0`, so the reported value is `0` while the
exact value is `16/17`; the error `16/17` is far above `2^-4 = 1/16`.  The
inequality in `width_div_sharp` must be strict.
-/
import SilicaMine.Approx.WidthDivider

namespace SilicaMine.Approx

/-- The mutant's claim: the boundary point of the non-strict region is inside
the `2^-k` guarantee. -/
theorem mutant_weak_threshold :
    |(widthShiftDiv 8 4 16 17 : ℝ) / 2 ^ 4 - (16 : ℝ) / 17| < 1 / 2 ^ 4 := by
  norm_num [widthShiftDiv]

end SilicaMine.Approx

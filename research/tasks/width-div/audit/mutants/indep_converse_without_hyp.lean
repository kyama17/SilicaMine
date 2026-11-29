/-
INDEPENDENT MUTANT (reviewer-authored from `contract.json` only; must be
rejected): the converse direction of `width_div_sharp` is claimed to need no
`b ≤ 2^W` hypothesis, i.e. an error below `2^-k` is taken to force
`a * 2^k < 2^W` for every positive divisor.

The `b ≤ 2^W` hypothesis is essential.  With a divisor wider than the datapath
the truncated quotient is `0` while the exact value is already tiny, so the
`2^-k` bound can hold for a *non*-fitting operand.  At `W = 8`, `k = 4`,
`a = 16`, `b = 257 > 2^8`: the shifted dividend is `a * 2^k = 2^8` exactly, the
low `W` bits are `0`, so `q̂ = 0`, and the error is `16/257 ≈ 0.062256`, which
is below `2^-4 = 0.0625` even though `a * 2^k < 2^W` fails (`2^8 < 2^8` is
false).
-/
import SilicaMine.Approx.WidthDivider

namespace SilicaMine.Approx

/-- The mutant's claim: the `2^-k` bound forces the fit condition even when the
divisor exceeds the datapath width (instance `W = 8`, `k = 4`, `a = 16`,
`b = 257`). -/
theorem indep_converse_without_hyp :
    (|(widthShiftDiv 8 4 16 257 : ℝ) / 2 ^ 4 - (16 : ℝ) / 257| < 1 / 2 ^ 4) →
      16 * 2 ^ 4 < 2 ^ 8 := by
  intro h
  norm_num [widthShiftDiv] at h ⊢

end SilicaMine.Approx

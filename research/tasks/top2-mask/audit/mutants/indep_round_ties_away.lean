/-
INDEPENDENT MUTANT (must be rejected), authored at Stage 4 from
`contract.json` only, without looking at any sibling mutant.

Misreading (d): "round to nearest" is read as ties-away-from-zero, the usual
symmetric convention, instead of the frozen ties-towards-`+∞` (`roundToInt x =
⌊x + 1/2⌋`).  Under ties-away, `round(3/2) = 2` still holds but
`round(-(3/2)) = -2` instead of `-1`, which removes the sign asymmetry and
therefore flips the quantisation counterexample: the two masks of
`w = (2,3/2,-3/2,0)` drop quantised masses `4` and `4`, not `1` and `4`.

Killing witness for step `s = 1`: the mutant conclusion
`|q(-(3/2))|² + |q 0|² = 1` is false — `q(-(3/2)) = -2`, so the value is `4`,
and the refuted goal reduces to the arithmetic statement `4 = 1`.  So the
contract's `roundToInt_asym`/`tiebreak_matters` pair really does depend on the
frozen ties-up convention; the counterexample is not convention-independent.
-/
import SilicaMine.Approx.SparseMask

set_option autoImplicit false

namespace SilicaMine.Approx

/-- Round to nearest with ties away from zero (the misreading). -/
noncomputable def roundToIntAway (x : ℝ) : ℤ :=
  if 0 ≤ x then Int.floor (x + 1 / 2) else -Int.floor (-x + 1 / 2)

/-- Quantise with the misread rounding convention. -/
noncomputable def quantizeAway (s x : ℝ) : ℝ := s * (roundToIntAway (x / s) : ℝ)

/-- The misreading's arithmetic: ties-away sends `-(3/2)` to `-2`. -/
example : roundToIntAway (-(3 / 2)) = -2 := by
  unfold roundToIntAway
  norm_num [Int.floor_eq_iff]

/-- The mutant's conclusion at `s = 1`: it claims the asymmetric counterexample
survives ties-away rounding, i.e. `q(-(3/2))² + q(0)² = 1`.  It does not: the
goal reduces to `4 = 1`. -/
example : |quantizeAway 1 (-(3 / 2))| ^ 2 + |quantizeAway 1 0| ^ 2 = 1 := by
  have h : quantizeAway 1 (-(3 / 2)) = -2 := by
    unfold quantizeAway roundToIntAway
    norm_num [Int.floor_eq_iff]
  have h0 : quantizeAway 1 0 = 0 := by
    unfold quantizeAway roundToIntAway
    norm_num [Int.floor_eq_iff]
  rw [h, h0]
  norm_num

end SilicaMine.Approx

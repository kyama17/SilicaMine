import SilicaMine.Approx.SparseMask
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

/-!
# Vacuity witnesses for `top2-mask` (issue #4)

Concrete instances of the frozen statements of `SilicaMine.Approx.SparseMask`.
Every row of the acceptance table in `blueprint.md` appears here:

| instance | `w` | `M` | value exercised |
| --- | --- | --- | --- |
| strict, non-trivial | `(4,3,2,1)` | `{0,1}` | `5 ≤ 25` |
| attainment | `(4,3,2,1)` | `{2,3}` | `5 = 5` |
| kept form | `(4,3,2,1)` | `K = {0,1}` | `25 ≤ 25` |
| exchange | `(4,3,2,1)` | drop `3`, insert `0` | `1 < 16` |
| tie | `(1,1,1,1)` | `{0,1}`, `{2,3}` | both `2 = 2` |
| tie, three optima | `(3,2,2,2)` | `{1,2}`, `{1,3}`, `{2,3}` | all `8 = 8` |
| quantised tie-break | `(2,3/2,-3/2,0)`, `s = 1` | `{2,3}` vs `{1,3}` | dropped masses `1` vs `4` |

The ordering hypotheses are exhibited as inhabited facts, so the file would fail
if a hypothesis became unsatisfiable, and every conclusion is a concrete
non-trivial numeric statement.
-/

namespace SilicaMine.Approx

/-- `w = (4, 3, 2, 1)`: strictly decreasing magnitudes. -/
def w431 : Fin 4 → ℝ := ![4, 3, 2, 1]

/-- `w = (1, 1, 1, 1)`: all magnitudes tied, six optimal masks. -/
def w1111 : Fin 4 → ℝ := ![1, 1, 1, 1]

/-- `w = (3, 2, 2, 2)`: the two smallest magnitudes tie, three optimal masks. -/
def w3222 : Fin 4 → ℝ := ![3, 2, 2, 2]

/-- `w = (2, 3/2, -3/2, 0)`: the quantisation counterexample weights. -/
noncomputable def wTie : Fin 4 → ℝ := ![2, 3 / 2, -(3 / 2), 0]

/-! ## The hypotheses are inhabitable -/

example : |w431 1| ≤ |w431 0| ∧ |w431 2| ≤ |w431 1| ∧ |w431 3| ≤ |w431 2| := by
  norm_num [w431]

example : |w1111 1| ≤ |w1111 0| ∧ |w1111 2| ≤ |w1111 1| ∧ |w1111 3| ≤ |w1111 2| := by
  norm_num [w1111]

example : |w3222 1| ≤ |w3222 0| ∧ |w3222 2| ≤ |w3222 1| ∧ |w3222 3| ≤ |w3222 2| := by
  norm_num [w3222]

/-! ## Strict non-trivial instance: `w = (4,3,2,1)`, `M = {0,1}` -/

/-- Dropping the two largest magnitudes costs `25`, well above the optimal `5`. -/
example : w431 2 ^ 2 + w431 3 ^ 2 ≤ pruneError w431 ({0, 1} : Finset (Fin 4)) :=
  top2_mask_optimal w431 (by norm_num [w431]) (by norm_num [w431]) (by norm_num [w431])
    ({0, 1} : Finset (Fin 4)) (by decide)

/-- The same instance evaluated: the bound is `5 ≤ 25`, strict. -/
example : pruneError w431 ({0, 1} : Finset (Fin 4)) = 25 := by
  norm_num [pruneError, w431]

/-! ## Attainment: `w = (4,3,2,1)`, `M = {2,3}` -/

example : pruneError w431 ({2, 3} : Finset (Fin 4)) = w431 2 ^ 2 + w431 3 ^ 2 :=
  top2_attained w431

example : pruneError w431 ({2, 3} : Finset (Fin 4)) = 5 := by
  rw [top2_attained]
  norm_num [w431]

/-! ## Kept form: `K = {0,1}` keeps the whole top-2 mass -/

example : ∑ i ∈ ({0, 1} : Finset (Fin 4)), w431 i ^ 2 ≤ w431 0 ^ 2 + w431 1 ^ 2 :=
  top2_kept_le w431 (by norm_num [w431]) (by norm_num [w431]) (by norm_num [w431])
    ({0, 1} : Finset (Fin 4)) (by decide)

example : ∑ i ∈ ({0, 1} : Finset (Fin 4)), w431 i ^ 2 = 25 := by
  norm_num [w431]

/-! ## Exchange: dropping `3` and inserting `0` strictly lowers the error -/

example : ∑ k ∈ ({3} : Finset (Fin 4)), w431 k ^ 2 <
    ∑ k ∈ ({3} : Finset (Fin 4)).erase 3, w431 k ^ 2 + w431 0 ^ 2 :=
  exchange_strict w431 ({3} : Finset (Fin 4)) (by decide) (by norm_num [w431])

/-! ## Ties: `w = (1,1,1,1)` makes every mask optimal, so no uniqueness -/

example : pruneError w1111 ({0, 1} : Finset (Fin 4)) =
    pruneError w1111 ({2, 3} : Finset (Fin 4)) := by
  norm_num [pruneError, w1111]

example : pruneError w1111 ({0, 1} : Finset (Fin 4)) = w1111 2 ^ 2 + w1111 3 ^ 2 := by
  norm_num [pruneError, w1111]

/-! ## Three optima: `w = (3,2,2,2)`.  The three masks that drop the two tied
smallest coordinates all attain the value; any mask that drops `index 0` does
not. -/

example : pruneError w3222 ({1, 2} : Finset (Fin 4)) = w3222 2 ^ 2 + w3222 3 ^ 2 := by
  norm_num [pruneError, w3222]

example : pruneError w3222 ({1, 3} : Finset (Fin 4)) = w3222 2 ^ 2 + w3222 3 ^ 2 := by
  norm_num [pruneError, w3222]

example : pruneError w3222 ({2, 3} : Finset (Fin 4)) = w3222 2 ^ 2 + w3222 3 ^ 2 :=
  top2_attained w3222

/-! ## Quantisation does not commute: `w = (2,3/2,-3/2,0)`, step `1` -/

/-- Ties-up rounding is sign-asymmetric. -/
example : (roundToInt (3 / 2) : ℝ) = 2 ∧ (roundToInt (-(3 / 2)) : ℝ) = -1 :=
  roundToInt_asym

/-- The two masks that are optimal on the original weights have quantised
dropped masses `1` and `4`. -/
example : |quantize 1 (-(3 / 2))| ^ 2 + |quantize 1 0| ^ 2 = 1 ∧
    |quantize 1 (3 / 2)| ^ 2 + |quantize 1 0| ^ 2 = 4 :=
  tiebreak_matters

/-- The pre-quantisation order really is the one used by the counterexample:
`|wTie 3| ≤ |wTie 2| ≤ |wTie 1| ≤ |wTie 0|`, and `1.5` ties `-1.5`. -/
example : wTie 3 = 0 ∧ |wTie 2| = |wTie 1| ∧ |wTie 1| ≤ |wTie 0| := by
  norm_num [wTie]

end SilicaMine.Approx

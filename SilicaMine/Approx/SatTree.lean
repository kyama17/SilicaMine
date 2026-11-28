import SilicaMine.Approx.SaturatingAccum

set_option autoImplicit false

/-!
# Saturated reduction trees: one final clamp is optimal

This file formalizes a *reduction tree* of saturating additions and compares it
with the same tree of exact additions.  A tree node adds the values of its two
children; in the saturating evaluation `evalSat M` every internal node clamps
the sum into `[-M, M]` with `satClamp`, while the exact evaluation `evalExact`
ignores the bound.  Leaves are raw addends and may lie outside `[-M, M]`; only
a non-leaf root is guaranteed to land in range.

The main results are:

* `satTree_error_le_penalty` — the difference between the saturating and the
  exact evaluation is at most the sum of the local clamp penalties
  `max 0 (|x| - M)` accumulated over the internal nodes;
* `final_clamp_optimal` — a single final clamp is never worse than any
  distributed saturation tree: for every non-leaf tree, the error of clamping
  the exact sum is at most the error of the saturating tree;
* `distributed_strictly_worse` — the inequality is strict for an explicit tree,
  so distributed saturation is not equivalent to saturating once at the end;
* `penalty_tight_fullTree` — for the all-ones tree the error decomposition is
  attained with equality, so the additive bound is tight.

The optimality statement is a projection fact: `evalSat` lands in `[-M, M]` and
the closest point of that interval to the exact sum is its clamp.  The content
of the formalization is the exact tree-level accounting, the strict witness, and
the tightness, not a new inequality.
-/

namespace SilicaMine.Approx

/-- A finite binary reduction tree of additions.  Leaves carry the addends and
every internal node adds the values of its two subtrees. -/
inductive SatTree where
  /-- A leaf holding a single addend. -/
  | leaf : ℝ → SatTree
  /-- An internal node combining the values of two subtrees. -/
  | node : SatTree → SatTree → SatTree

namespace SatTree

/-- `t.IsNode` holds exactly for internal nodes.  It is the hypothesis that
guarantees the evaluation result is in `[-M, M]`. -/
def IsNode : SatTree → Prop
  | leaf _ => False
  | node _ _ => True

/-- Saturating evaluation: leaves are addends, and every internal node adds its
two subtree values and clamps the result into `[-M, M]`. -/
def evalSat (M : ℝ) : SatTree → ℝ
  | leaf x => x
  | node l r => satClamp M (evalSat M l + evalSat M r)

/-- Exact evaluation: the same tree shape, but additions are performed without
any saturation. -/
def evalExact : SatTree → ℝ
  | leaf x => x
  | node l r => evalExact l + evalExact r

/-- Accumulated saturation penalty of a tree: at each internal node, the amount
`max 0 (|x| - M)` by which the (saturating) subtree sum overflows the bound,
plus the penalties of both subtrees. -/
def penalty (M : ℝ) : SatTree → ℝ
  | leaf _ => 0
  | node l r =>
      max 0 (|evalSat M l + evalSat M r| - M) + penalty M l + penalty M r

/-- The complete tree of depth `d` all of whose leaves are `1`. -/
def fullTree : Nat → SatTree
  | 0 => leaf 1
  | d + 1 => node (fullTree d) (fullTree d)

/-! ### The clamp only moves a point towards the interval -/

/-- Clamping to `[-M, M]` never moves a point further than an already
in-range point `y`: if `-M ≤ y ≤ M`, then `|satClamp M s - s| ≤ |y - s|`. -/
theorem abs_clamp_le_abs_of_mem {M s y : ℝ} (hy : -M ≤ y ∧ y ≤ M) :
    |satClamp M s - s| ≤ |y - s| := by
  have hM : 0 ≤ M := by linarith [hy.1, hy.2]
  have hb := satClamp_bounded M s hM
  by_cases hhi : s ≤ M
  · by_cases hlo : -M ≤ s
    · have hc : satClamp M s = s := satClamp_eq_self M s hlo hhi
      rw [hc, sub_self, abs_zero]
      exact abs_nonneg _
    · have hs : s < -M := by linarith
      have hc : satClamp M s = -M := by
        apply le_antisymm
        · unfold satClamp
          exact max_le le_rfl (le_trans (min_le_right _ _) (le_of_lt hs))
        · exact hb.1
      rw [hc]
      have h1 : |(-M) - s| = -M - s := by
        rw [abs_of_pos]; linarith
      have h2 : |y - s| = y - s := by
        rw [abs_of_pos]; linarith
      linarith [hy.1]
  · have hs : M < s := by linarith
    have hc : satClamp M s = M := by
      apply le_antisymm hb.2
      unfold satClamp
      rw [min_eq_left (le_of_lt hs)]
      exact le_max_right _ _
    rw [hc]
    have h1 : |M - s| = s - M := by
      rw [abs_of_neg] <;> linarith
    have h2 : |y - s| = s - y := by
      rw [abs_of_neg] <;> linarith
    linarith [hy.2]

/-- A non-leaf saturating evaluation is bounded by the saturation bound; leaves
are unconstrained. -/
theorem evalSat_mem {M : ℝ} (hM : 0 ≤ M) {t : SatTree} (ht : t.IsNode) :
    -M ≤ evalSat M t ∧ evalSat M t ≤ M := by
  cases t with
  | leaf x => cases ht
  | node l r => exact satClamp_bounded M _ hM

/-- **Additive error decomposition.**  The error of a saturating tree is at most
the total clamp penalty paid along the tree. -/
theorem satTree_error_le_penalty {M : ℝ} (hM : 0 ≤ M) (t : SatTree) :
    |evalSat M t - evalExact t| ≤ penalty M t := by
  induction t with
  | leaf x => simp [evalSat, evalExact, penalty]
  | node l r ihl ihr =>
      have htri : |satClamp M (evalSat M l + evalSat M r) -
          (evalExact l + evalExact r)| ≤
          |satClamp M (evalSat M l + evalSat M r) -
            (evalSat M l + evalSat M r)| +
          |(evalSat M l + evalSat M r) - (evalExact l + evalExact r)| := by
        rw [show satClamp M (evalSat M l + evalSat M r) -
            (evalExact l + evalExact r) =
            (satClamp M (evalSat M l + evalSat M r) -
              (evalSat M l + evalSat M r)) +
            ((evalSat M l + evalSat M r) - (evalExact l + evalExact r)) by ring]
        exact abs_add_le _ _
      have hsplit : |(evalSat M l + evalSat M r) - (evalExact l + evalExact r)| ≤
          |evalSat M l - evalExact l| + |evalSat M r - evalExact r| := by
        rw [show (evalSat M l + evalSat M r) - (evalExact l + evalExact r) =
            (evalSat M l - evalExact l) + (evalSat M r - evalExact r) by ring]
        exact abs_add_le _ _
      have hpen := satClamp_overflow_penalty M (evalSat M l + evalSat M r) hM
      simp only [evalSat, evalExact, penalty]
      nlinarith [htri, hsplit, ihl, ihr, hpen]

/-- **Final clamping is optimal.**  For every non-leaf tree, clamping the exact
sum once at the end is at least as accurate as saturating at every node. -/
theorem final_clamp_optimal {M : ℝ} (hM : 0 ≤ M) {t : SatTree} (ht : t.IsNode) :
    |satClamp M (evalExact t) - evalExact t| ≤ |evalSat M t - evalExact t| := by
  have hy := evalSat_mem hM ht
  exact abs_clamp_le_abs_of_mem (M := M) (s := evalExact t) (y := evalSat M t) hy

/-- **Strict separation.**  An explicit tree for which the single final clamp is
strictly better than distributed saturation, so the two are not equivalent. -/
theorem distributed_strictly_worse :
    ∃ (M : ℝ) (t : SatTree), 0 < M ∧ t.IsNode ∧
      |satClamp M (evalExact t) - evalExact t| < |evalSat M t - evalExact t| := by
  refine ⟨5, node (node (leaf 10) (leaf (-20))) (leaf 10), by norm_num, trivial, ?_⟩
  norm_num [evalSat, evalExact, satClamp]

/-- The exact evaluation of the all-ones tree of depth `d` is `2 ^ d`. -/
theorem evalExact_fullTree (d : Nat) : evalExact (fullTree d) = (2 : ℝ) ^ d := by
  induction d with
  | zero => simp [fullTree, evalExact]
  | succ d ih =>
      simp [fullTree, evalExact, ih, pow_succ]
      ring

/-- The saturating evaluation of the all-ones tree at bound `1` is always `1`:
the sum `2 ^ d` saturates back to the bound. -/
theorem evalSat_fullTree_one (d : Nat) : evalSat 1 (fullTree d) = 1 := by
  induction d with
  | zero => simp [fullTree, evalSat]
  | succ d ih =>
      simp [fullTree, evalSat, ih]
      norm_num [satClamp]

/-- The penalty of the all-ones tree at bound `1` is `2 ^ d - 1`: one unit is
paid at each internal node, of which there are `2 ^ d - 1`. -/
theorem penalty_fullTree_one (d : Nat) : penalty 1 (fullTree d) = (2 : ℝ) ^ d - 1 := by
  induction d with
  | zero => simp [fullTree, penalty]
  | succ d ih =>
      simp [fullTree, penalty, evalSat_fullTree_one, ih]
      norm_num
      ring

/-- **Tightness.**  For the all-ones tree the additive error bound of
`satTree_error_le_penalty` is attained with equality. -/
theorem penalty_tight_fullTree (d : Nat) :
    |evalSat 1 (fullTree d) - evalExact (fullTree d)| = penalty 1 (fullTree d) := by
  rw [evalSat_fullTree_one, evalExact_fullTree, penalty_fullTree_one]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  rw [abs_of_nonpos (by linarith)]
  ring

end SatTree

end SilicaMine.Approx

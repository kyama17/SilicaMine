import SilicaMine.Approx.SaturatingAccum

/-!
# G2 skeleton: `sat-tree`

Frozen signatures for the saturated reduction tree.  Bodies are left open; this
file lives outside `SilicaMine/` so the production build never sees a
placeholder.  Typecheck with:

    lake env lean research/tasks/sat-tree/sketches/Skeleton.lean
-/

namespace SilicaMine.Approx

inductive SatTree where
  | leaf : ℝ → SatTree
  | node : SatTree → SatTree → SatTree

namespace SatTree

def IsNode : SatTree → Prop
  | leaf _ => False
  | node _ _ => True

def evalSat (M : ℝ) : SatTree → ℝ
  | leaf x => x
  | node l r => satClamp M (evalSat M l + evalSat M r)

def evalExact : SatTree → ℝ
  | leaf x => x
  | node l r => evalExact l + evalExact r

def penalty (M : ℝ) : SatTree → ℝ
  | leaf _ => 0
  | node l r =>
      max 0 (|evalSat M l + evalSat M r| - M) + penalty M l + penalty M r

def fullTree : Nat → SatTree
  | 0 => leaf 1
  | d + 1 => node (fullTree d) (fullTree d)

theorem abs_clamp_le_abs_of_mem {M s y : ℝ} (hy : -M ≤ y ∧ y ≤ M) :
    |satClamp M s - s| ≤ |y - s| := by
  sorry

theorem evalSat_mem {M : ℝ} (hM : 0 ≤ M) {t : SatTree} (ht : t.IsNode) :
    -M ≤ evalSat M t ∧ evalSat M t ≤ M := by
  sorry

theorem satTree_error_le_penalty {M : ℝ} (hM : 0 ≤ M) (t : SatTree) :
    |evalSat M t - evalExact t| ≤ penalty M t := by
  sorry

theorem final_clamp_optimal {M : ℝ} (hM : 0 ≤ M) {t : SatTree} (ht : t.IsNode) :
    |satClamp M (evalExact t) - evalExact t| ≤ |evalSat M t - evalExact t| := by
  sorry

theorem distributed_strictly_worse :
    ∃ (M : ℝ) (t : SatTree), 0 < M ∧ t.IsNode ∧
      |satClamp M (evalExact t) - evalExact t| < |evalSat M t - evalExact t| := by
  sorry

theorem evalExact_fullTree (d : Nat) : evalExact (fullTree d) = (2 : ℝ) ^ d := by
  sorry

theorem evalSat_fullTree_one (d : Nat) : evalSat 1 (fullTree d) = 1 := by
  sorry

theorem penalty_fullTree_one (d : Nat) : penalty 1 (fullTree d) = (2 : ℝ) ^ d - 1 := by
  sorry

theorem penalty_tight_fullTree (d : Nat) :
    |evalSat 1 (fullTree d) - evalExact (fullTree d)| = penalty 1 (fullTree d) := by
  sorry

end SatTree

end SilicaMine.Approx

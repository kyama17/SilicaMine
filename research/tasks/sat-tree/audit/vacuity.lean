import SilicaMine.Approx.SatTree

/-!
# Vacuity witnesses for `sat-tree`

The tree definitions and the four main theorems must have concrete,
non-trivial instances: a saturated tree stays in range, the penalty
decomposition is non-vacuous, final clamping is no worse at the witness, and
the all-ones tree attains the bound.
-/

namespace SilicaMine.Approx
namespace SatTree

/-- A small saturated tree stays inside the clamp range. -/
example :
    -5 ≤ evalSat 5 (node (leaf 3) (leaf 4)) ∧
      evalSat 5 (node (leaf 3) (leaf 4)) ≤ 5 :=
  evalSat_mem (by norm_num) (by trivial)

/-- The penalty decomposition is non-vacuous on the strict witness. -/
example :
    |evalSat 5 (node (node (leaf 10) (leaf (-20))) (leaf 10)) -
      evalExact (node (node (leaf 10) (leaf (-20))) (leaf 10))| ≤
      penalty 5 (node (node (leaf 10) (leaf (-20))) (leaf 10)) :=
  satTree_error_le_penalty (by norm_num) _

/-- Final clamping is no worse than the distributed tree at the witness. -/
example :
    |satClamp 5 (evalExact (node (node (leaf 10) (leaf (-20))) (leaf 10))) -
      evalExact (node (node (leaf 10) (leaf (-20))) (leaf 10))| ≤
      |evalSat 5 (node (node (leaf 10) (leaf (-20))) (leaf 10)) -
        evalExact (node (node (leaf 10) (leaf (-20))) (leaf 10))| :=
  final_clamp_optimal (by norm_num) (by trivial)

/-- The strict separation theorem has a concrete witness. -/
example :
    ∃ (M : ℝ) (t : SatTree), 0 < M ∧ t.IsNode ∧
      |satClamp M (evalExact t) - evalExact t| < |evalSat M t - evalExact t| :=
  distributed_strictly_worse

/-- The all-ones tree attains the penalty bound. -/
example : |evalSat 1 (fullTree 3) - evalExact (fullTree 3)| =
    penalty 1 (fullTree 3) :=
  penalty_tight_fullTree 3

end SatTree
end SilicaMine.Approx

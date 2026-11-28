/-
MUTANT (must be rejected): a leaf value above the clamp bound is claimed to be
in range.

`evalSat 5 (leaf 10) = 10`, which is not ≤ 5.  Leaves are not clamped; only
nodes are.  The specification must reject the claim.
-/
import SilicaMine.Approx.SatTree

namespace SilicaMine.Approx
namespace SatTree

theorem mutant_leaf_bounded :
    -5 ≤ evalSat 5 (leaf 10) ∧ evalSat 5 (leaf 10) ≤ 5 := by
  norm_num [evalSat]

end SatTree
end SilicaMine.Approx

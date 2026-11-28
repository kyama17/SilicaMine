/-
MUTANT (must be rejected): distributed saturation is claimed to be exactly as
good as a final clamp at the strict witness.

The tree error is 5 and the final-clamp error is 0.  The equality is false.
-/
import SilicaMine.Approx.SatTree

namespace SilicaMine.Approx
namespace SatTree

theorem mutant_equality_at_witness :
    |satClamp 5 (evalExact (node (node (leaf 10) (leaf (-20))) (leaf 10))) -
      evalExact (node (node (leaf 10) (leaf (-20))) (leaf 10))| =
      |evalSat 5 (node (node (leaf 10) (leaf (-20))) (leaf 10)) -
        evalExact (node (node (leaf 10) (leaf (-20))) (leaf 10))| := by
  norm_num [evalSat, evalExact, satClamp]

end SatTree
end SilicaMine.Approx

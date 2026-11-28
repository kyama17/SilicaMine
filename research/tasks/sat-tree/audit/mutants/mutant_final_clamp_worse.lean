/-
MUTANT (must be rejected): at the strict witness, the final-clamp error is
claimed to be larger than the distributed tree error.

The exact sum is 0 and the tree returns 5, so the final-clamp error is 0 while
the tree error is 5; the claimed strict inequality is false.
-/
import SilicaMine.Approx.SatTree

namespace SilicaMine.Approx
namespace SatTree

theorem mutant_final_clamp_worse :
    |satClamp 5 (evalExact (node (node (leaf 10) (leaf (-20))) (leaf 10))) -
      evalExact (node (node (leaf 10) (leaf (-20))) (leaf 10))| >
      |evalSat 5 (node (node (leaf 10) (leaf (-20))) (leaf 10)) -
        evalExact (node (node (leaf 10) (leaf (-20))) (leaf 10))| := by
  norm_num [evalSat, evalExact, satClamp]

end SatTree
end SilicaMine.Approx

/-
MUTANT (must be rejected): truncation is claimed to drop the fourth bit as well.

If this mutant were accepted, every nibble-level mask in the approximate
multiplier would be wrong.  `bv_decide` must produce a counterexample.
-/
import SilicaMine.Spec.BVDecideBridge

namespace SilicaMine.Spec

theorem mutant_wrong_trunc_mask (a : BitVec 8) :
    (a &&& 0x0F#8).setWidth 4 = (a &&& 0x07#8).setWidth 4 := by
  bv_decide

end SilicaMine.Spec

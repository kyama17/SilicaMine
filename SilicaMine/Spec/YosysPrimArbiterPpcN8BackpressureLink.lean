import SilicaMine.Core.ModelReduce
import SilicaMine.Spec.YosysPrimArbiterPpcN8Base

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace SilicaMine.Spec

local notation "gStep8" => SilicaMine.Spec.PrimArbiterPpcLargeLink.gStep8
local notation "gOut8" => SilicaMine.Spec.PrimArbiterPpcLargeLink.gOut8

/-- Index lock under backpressure at N=8. -/
theorem primArbiterPpcN8BackpressureLock (s : SilicaMine.Spec.PrimArbiterPpcLargeLink.GState8) (req : BitVec 8)
    (hM : maskTopInv8 s.mask) (hreq : req ≠ 0) :
    (gOut8 (gStep8 s true req false) req false).idx = (gOut8 s req false).idx := by
  rcases s with ⟨mask⟩
  rw [maskTopInv8_iff_bv] at hM
  simp at hM
  model_reduce
  cone_eq

end SilicaMine.Spec

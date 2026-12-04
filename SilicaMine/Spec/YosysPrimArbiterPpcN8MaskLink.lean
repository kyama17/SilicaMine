import SilicaMine.Core.ModelReduce
import SilicaMine.Spec.YosysPrimArbiterPpcN8Base

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

namespace SilicaMine.Spec

local notation "gStep8" => SilicaMine.Spec.PrimArbiterPpcLargeLink.gStep8
local notation "gOut8" => SilicaMine.Spec.PrimArbiterPpcLargeLink.gOut8

/-- Top-closed mask is preserved at N=8; kills the mask-wrap mutant. -/
theorem primArbiterPpcN8MaskTopStep (s : SilicaMine.Spec.PrimArbiterPpcLargeLink.GState8) (req : BitVec 8)
    (ready : Bool) (hM : maskTopInv8 s.mask) :
    maskTopInv8 (gStep8 s true req ready).mask := by
  rcases s with ⟨mask⟩
  rw [maskTopInv8_iff_bv] at hM ⊢
  model_reduce
  cone_eq

end SilicaMine.Spec

/-
MUTANT (must FAIL typecheck): under `valid && !ready` rotate with
`ppc_out << 1` instead of holding the whole `ppc_out`.  Contract witness:
mask=1000, req=0011, ready=false -- the correct mask' is 1111 with idx=0
retained, the mutant gives 1110 and the held winner is lost.
-/

import SilicaMine.Spec.YosysPrimArbiterPpc

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Spec.Gen.PrimArbiterPpcN4

def gStepNoLock (s : GState) (req : BitVec 4) (ready : Bool) : GState :=
  let p := ppcOut s req
  { mask := if req != 0 then
      BitVec.ofBoolListLE [false, p.getLsbD 0, p.getLsbD 1, p.getLsbD 2] -- BUG in !ready
    else s.mask }

example : (out (gStepNoLock ({ mask := 0b1000 } : GState) 0b0011 false) 0b0011 false).idx =
    (out ({ mask := 0b1000 } : GState) 0b0011 false).idx := by
  decide

end SilicaMine.Spec

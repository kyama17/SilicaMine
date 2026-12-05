/-
Vacuity witnesses for `arbiter-liveness` (issue #56), from contract.json
`acceptance.vacuity_traces`.  Three concrete traces, all checked by the
kernel (`decide`); this file must typecheck (exit 0).
-/

import SilicaMine.Spec.YosysPrimArbiterPpc

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Spec.Gen.PrimArbiterPpcN4
open SilicaMine.Spec.PrimArbiterPpcLink

-- Trace 1: N4 idle.  mask=0000, req=0000, ready=true -> valid=false,
-- gnt=0000, mask stays 0000 and top-closed holds.  There is no `hi`
-- witness, hence no bounded-response obligation.
example : maskTopInv (0 : BitVec 4) := by decide
example : (gOut ({ mask := 0 } : GState) 0 true).valid = false := by decide
example : (gOut ({ mask := 0 } : GState) 0 true).gnt = 0 := by decide
example : (gStep ({ mask := 0 } : GState) true 0 true).mask = 0 := by decide

-- Trace 2: N4 grant from mask=1000 with req=0011, ready=true.
-- arb_req=0011, ppc=1111, winner=0001 (idx=0): requester 0 is granted
-- at k=0 and the next mask is 1110 (top-closed).
example : maskTopInv (0b1000 : BitVec 4) := by decide
example : (gOut ({ mask := 0b1000 } : GState) 0b0011 true).gnt = 0b0001 := by decide
example : (gOut ({ mask := 0b1000 } : GState) 0b0011 true).idx = 0 := by decide
example : (gStep ({ mask := 0b1000 } : GState) true 0b0011 true).mask = 0b1110 := by decide

-- Trace 3: N4 backpressure then release.  With ready=false the grant is
-- zero, the whole ppc (1111) is held in the mask and idx=0 is preserved;
-- at the next cycle (absolute time 1) with ready=true requester 0 is
-- granted.  This is a non-trivial bounded-response witness for the
-- state after backpressure.
example : (gOut ({ mask := 0b1000 } : GState) 0b0011 false).gnt = 0 := by decide
example : (gStep ({ mask := 0b1000 } : GState) true 0b0011 false).mask = 0b1111 := by decide
example : (gOut (gStep ({ mask := 0b1000 } : GState) true 0b0011 false) 0b0011 false).idx =
    (gOut ({ mask := 0b1000 } : GState) 0b0011 false).idx := by decide
example : (gOut (gStep ({ mask := 0b1000 } : GState) true 0b0011 false) 0b0011 true).gnt = 0b0001 := by decide

end SilicaMine.Spec

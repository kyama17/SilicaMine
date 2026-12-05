/-
MUTANT (must FAIL typecheck): on `valid && ready` hold the mask instead of
rotating `ppc_out << 1`, i.e. drop priority rotation.  Contract witness:
mask=0000, req=0011, i=1, ready held true -- the correct model grants bit 1
by k<=1, the mutant never rotates and bit 0 stays winning forever.
-/

import SilicaMine.Spec.YosysPrimArbiterPpc

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Spec.Gen.PrimArbiterPpcN4
open SilicaMine.Spec.PrimArbiterPpcLink

def gStepNoRotation (s : GState) (req : BitVec 4) : GState :=
  let p := ppcOut s req
  { mask := if req != 0 then p else s.mask } -- BUG: p held, never rotated

def runNoRotation (s : GState) (req : BitVec 4) : Nat → GState
  | 0 => s
  | k + 1 => gStepNoRotation (runNoRotation s req k) req

example : ∃ k : Fin 5,
    (out (runNoRotation ({ mask := 0 } : GState) 0b0011 k.val) 0b0011 true).gnt.getLsbD 1 = true := by
  decide

end SilicaMine.Spec

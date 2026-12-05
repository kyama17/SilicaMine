/-
Independent mutant (authored from contract.json alone, Stage-3 stand-in;
the Stage-4 reviewer may add further `indep_*.lean` files): the grant decode
is suppressed, i.e. `gnt_o` is always zero.  The contract's bounded-response
witness must refute it.  This file MUST FAIL typecheck.
-/

import SilicaMine.Spec.YosysPrimArbiterPpc

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Spec.Gen.PrimArbiterPpcN4

def outNoGrant (s : GState) (req : BitVec 4) (ready : Bool) : PpcOut :=
  let o := out s req ready
  { o with gnt := 0 }

example : ∃ k : Fin 5,
    (outNoGrant ({ mask := 0 } : GState) 0b0011 true).gnt.getLsbD 0 = true := by
  decide

end SilicaMine.Spec

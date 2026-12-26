/-
MUTANT (must be rejected): the secondary counter never updates (`s' = sct`)
instead of decrementing/wrapping to the complement value.
Killed by `secureFifo_err_zero_of_reachable` / `secureFifo_secure_bridge`:
after a push from the reachable complement state `(0, 3)` the primary moves
to `1` while the secondary stays `3`, so the sum invariant `1 + 3 = 3` fails.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoSecure

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Spec
open SilicaMine.Spec.Gen

private def memAB : Fin 2 → BitVec 8 :=
  fun k => if (k : Nat) = 0 then 0xA5 else 0x5A

private def afterDeassert : SecureFifoState :=
  { wptrPri := 0, wptrSec := 3, rptrPri := 0, rptrSec := 3,
    wErr := false, rErr := false, underRst := false, mem := memAB }

private def pushA5 : FifoInput (BitVec 8) :=
  { inValid := true, inData := 0xA5, outReady := false }

/-- Mutant primary/secondary update: secondary is held constant. -/
private def secureNextCountMutSecondaryConstant (p sct : BitVec 2)
    (incr : Bool) : BitVec 2 × BitVec 2 :=
  let wrapSet : Bool := incr && decide (p.toNat % 2 = 1)
  let setVal : BitVec 2 := if p.toNat < 2 then (2 : BitVec 2) else 0
  let p' : BitVec 2 := if wrapSet then setVal else if incr then p + 1 else p
  let s' : BitVec 2 := sct
  (p', s')

private def secureFifoStepMut (s : SecureFifoState) (rst_n : Bool)
    (i : FifoInput (BitVec 8)) : SecureFifoState :=
  if !rst_n then
    { wptrPri := (0 : BitVec 2), wptrSec := (3 : BitVec 2),
      rptrPri := (0 : BitVec 2), rptrSec := (3 : BitVec 2),
      wErr := false, rErr := false, underRst := true, mem := s.mem }
  else
    let full : Bool := (s.wptrPri.toNat + 2) % 4 == s.rptrPri.toNat
    let empty : Bool := s.wptrPri.toNat == s.rptrPri.toNat
    let push : Bool := i.inValid && !full && !s.underRst
    let pop : Bool := i.outReady && !empty && !s.underRst
    let wnext := secureNextCountMutSecondaryConstant s.wptrPri s.wptrSec push
    let rnext := secureNextCountMutSecondaryConstant s.rptrPri s.rptrSec pop
    { wptrPri := wnext.1, wptrSec := wnext.2,
      rptrPri := rnext.1, rptrSec := rnext.2,
      wErr := decide (s.wptrPri.toNat + s.wptrSec.toNat ≠ 3),
      rErr := decide (s.rptrPri.toNat + s.rptrSec.toNat ≠ 3),
      underRst := false,
      mem := if push then
          Function.update s.mem
            ⟨s.wptrPri.toNat % 2, Nat.mod_lt _ (by decide)⟩ i.inData
        else s.mem }

/-- Under the mutant the next state has primary 1 and secondary 3, violating
the complement sum invariant required by `secureFifo_err_zero_of_reachable`. -/
theorem mutant_secure_fifo_secondary_constant :
    secureFifoReachableInv (secureFifoStepMut afterDeassert true pushA5) := by
  simp [secureFifoReachableInv, secureFifoSumInv, secureFifoStepMut,
    secureNextCountMutSecondaryConstant, afterDeassert, pushA5, memAB]

end SilicaMine.Spec.Mutants

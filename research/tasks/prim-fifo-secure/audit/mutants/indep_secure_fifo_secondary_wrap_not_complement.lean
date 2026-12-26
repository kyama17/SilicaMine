/-
MUTANT (must be rejected): in the deasserted transition, the secondary
counter's wrap-set branch is replaced by `setVal` instead of the complement
`3 - setVal` required by the contract's redundant-counter complement rule.

Authored at Stage 4 from `contract.json` semantics only: the contract requires
`secureFifoSumInv` (primary + secondary = 3 per pointer) to be preserved on
every reachable step, and `secureNextCount` keeps the fixed `prim_count`
wrap-set/secondary-complement behavior.  From the reachable state
`(wptrPri, wptrSec, rptrPri, rptrSec) = (1, 2, 0, 3)` a push moves the primary
to `2` while the mutant leaves the secondary at `2`, so the sum is `4 != 3`.
Killed by `secureFifo_err_zero_of_reachable` / `secureFifo_secure_bridge`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoSecure

set_option autoImplicit false

namespace SilicaMine.Spec.IndependentReviewMutants

open SilicaMine.Protocol
open SilicaMine.Spec
open SilicaMine.Spec.Gen

private def memAB : Fin 2 → BitVec 8 :=
  fun k => if (k : Nat) = 0 then 0xA5 else 0x5A

private def reachableMid : SecureFifoState :=
  { wptrPri := 1, wptrSec := 2, rptrPri := 0, rptrSec := 3,
    wErr := false, rErr := false, underRst := false, mem := memAB }

private def pushA5 : FifoInput (BitVec 8) :=
  { inValid := true, inData := 0xA5, outReady := false }

/-- Mutant counter update: wrap-set secondary is set to `setVal`, not the
complement `3 - setVal`. -/
private def secureNextCountMutWrapSet (p sct : BitVec 2) (incr : Bool) :
    BitVec 2 × BitVec 2 :=
  let wrapSet : Bool := incr && decide (p.toNat % 2 = 1)
  let setVal : BitVec 2 := if p.toNat < 2 then (2 : BitVec 2) else 0
  let p' : BitVec 2 := if wrapSet then setVal else if incr then p + 1 else p
  let s' : BitVec 2 :=
    if wrapSet then setVal
    else if incr then
      if sct.toNat = 0 then (0 : BitVec 2) else sct - 1
    else sct
  (p', s')

/-- Mutant transition using the broken secondary wrap-set rule. -/
private def secureFifoStepMutWrapSet (s : SecureFifoState) (rst_n : Bool)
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
    let wnext := secureNextCountMutWrapSet s.wptrPri s.wptrSec push
    let rnext := secureNextCountMutWrapSet s.rptrPri s.rptrSec pop
    { wptrPri := wnext.1, wptrSec := wnext.2,
      rptrPri := rnext.1, rptrSec := rnext.2,
      wErr := decide (s.wptrPri.toNat + s.wptrSec.toNat ≠ 3),
      rErr := decide (s.rptrPri.toNat + s.rptrSec.toNat ≠ 3),
      underRst := false,
      mem := if push then
          Function.update s.mem
            ⟨s.wptrPri.toNat % 2, Nat.mod_lt _ (by decide)⟩ i.inData
        else s.mem }

/-- The kill: the contract requires the post-push state from a reachable
complement state to remain complement-invariant; the mutant yields 2 + 2 = 4. -/
theorem indep_secure_fifo_secondary_wrap_not_complement :
    secureFifoReachableInv (secureFifoStepMutWrapSet reachableMid true pushA5) := by
  simp [secureFifoReachableInv, secureFifoSumInv, secureFifoStepMutWrapSet,
    secureNextCountMutWrapSet, reachableMid, pushA5]

end SilicaMine.Spec.IndependentReviewMutants

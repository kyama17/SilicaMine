/-
MUTANT (must be rejected): `secureNextCount` leaves the primary pointer
unchanged (`p' = p`) on an increment instead of advancing it (wrap-set).
Killed by `secureFifo_one_step_projection` / `secureFifo_secure_bridge`:
`Gen.PrimFifoD2.step` advances `wptr` on a push, and the complement sum
invariant breaks because the secondary counter still decrements.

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

/-- Mutant primary/secondary update: primary never increments (`p' = p`). -/
private def secureNextCountMutPrimaryNoIncr (p sct : BitVec 2) (incr : Bool) :
    BitVec 2 × BitVec 2 :=
  let wrapSet : Bool := incr && decide (p.toNat % 2 = 1)
  let setVal : BitVec 2 := if p.toNat < 2 then (2 : BitVec 2) else 0
  let p' : BitVec 2 := p
  let s' : BitVec 2 :=
    if wrapSet then (3 : BitVec 2) - setVal
    else if incr then
      if sct.toNat = 0 then (0 : BitVec 2) else sct - 1
    else sct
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
    let wnext := secureNextCountMutPrimaryNoIncr s.wptrPri s.wptrSec push
    let rnext := secureNextCount s.rptrPri s.rptrSec pop
    { wptrPri := wnext.1, wptrSec := wnext.2,
      rptrPri := rnext.1, rptrSec := rnext.2,
      wErr := decide (s.wptrPri.toNat + s.wptrSec.toNat ≠ 3),
      rErr := decide (s.rptrPri.toNat + s.rptrSec.toNat ≠ 3),
      underRst := false,
      mem := if push then
          Function.update s.mem
            ⟨s.wptrPri.toNat % 2, Nat.mod_lt _ (by decide)⟩ i.inData
        else s.mem }

/-- Under the mutant, the pushed primary pointer stays 0 while frozen
`Gen.PrimFifoD2.step` advances `wptr` to 1; the projection equality fails. -/
theorem mutant_secure_fifo_primary_no_incr :
    secureFifoToGState (secureFifoStepMut afterDeassert true pushA5) =
        Gen.PrimFifoD2.step (secureFifoToGState afterDeassert) true pushA5 ∧
      (secureFifoStepMut afterDeassert true pushA5).wptrPri = 1 := by
  simp [secureFifoStepMut, secureNextCountMutPrimaryNoIncr,
    secureFifoToGState, Gen.PrimFifoD2.step, afterDeassert, pushA5, memAB]

end SilicaMine.Spec.Mutants

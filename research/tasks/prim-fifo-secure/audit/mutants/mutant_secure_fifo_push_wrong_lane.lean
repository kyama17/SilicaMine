/-
MUTANT (must be rejected): the deasserted push writes `inData` to the wrong
storage lane `(wptrPri + 1) % 2` instead of `wptrPri % 2`.
Killed by `secureFifo_one_step_projection`: frozen `Gen.PrimFifoD2.step`
writes `Function.update` at the lane `wptr.toNat % 2`.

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

private def push3C : FifoInput (BitVec 8) :=
  { inValid := true, inData := 0x3C, outReady := false }

/-- Mutant transition: push writes the next lane instead of the selected one. -/
private def secureFifoStepMut (s : SecureFifoState) (rst_n : Bool)
    (i : FifoInput (BitVec 8)) : SecureFifoState :=
  if !rst_n then
    secureFifoStep s rst_n i
  else
    let base := secureFifoStep s rst_n i
    let full : Bool := (s.wptrPri.toNat + 2) % 4 == s.rptrPri.toNat
    let push : Bool := i.inValid && !full && !s.underRst
    if push then
      { base with
        mem := Function.update s.mem
          ⟨(s.wptrPri.toNat + 1) % 2, Nat.mod_lt _ (by decide)⟩ i.inData }
    else base

/-- Under the mutant, lane 0 is not written (`0xA5` remains) and lane 1 is
overwritten with `0x3C`, so the projection differs from `Gen.PrimFifoD2.step`. -/
theorem mutant_secure_fifo_push_wrong_lane :
    secureFifoToGState (secureFifoStepMut afterDeassert true push3C) =
        Gen.PrimFifoD2.step (secureFifoToGState afterDeassert) true push3C ∧
      (secureFifoStepMut afterDeassert true push3C).mem 0 = 0x3C ∧
      (secureFifoStepMut afterDeassert true push3C).mem 1 = 0x5A := by
  simp [secureFifoStepMut, secureFifoStep, secureNextCount,
    secureFifoToGState, Gen.PrimFifoD2.step, afterDeassert, push3C, memAB]

end SilicaMine.Spec.Mutants

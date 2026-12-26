/-
MUTANT (must be rejected): the reset branch clears the reset-less `$dff`
storage to zero instead of holding `mem`.
Killed by `secureFifo_one_step_projection`: frozen `Gen.PrimFifoD2.step` holds
`mem` on the reset branch, so the projection state differs on reset.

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

private def preReset : SecureFifoState :=
  { wptrPri := 2, wptrSec := 1, rptrPri := 3, rptrSec := 0,
    wErr := true, rErr := true, underRst := false, mem := memAB }

private def pushA5 : FifoInput (BitVec 8) :=
  { inValid := true, inData := 0xA5, outReady := false }

/-- Mutant transition: reset clears the reset-less storage to zero. -/
private def secureFifoStepMut (s : SecureFifoState) (rst_n : Bool)
    (i : FifoInput (BitVec 8)) : SecureFifoState :=
  if !rst_n then
    { (secureFifoStep s rst_n i) with mem := fun _ => 0 }
  else
    secureFifoStep s rst_n i

/-- Under the mutant, the reset step's projection mem differs from frozen
`Gen.PrimFifoD2.step` (which holds `0xA5` in lane 0). -/
theorem mutant_secure_fifo_reset_clears_storage :
    secureFifoToGState (secureFifoStepMut preReset false pushA5) =
        Gen.PrimFifoD2.step (secureFifoToGState preReset) false pushA5 ∧
      (secureFifoStepMut preReset false pushA5).mem 0 = 0xA5 := by
  simp [secureFifoStepMut, secureFifoStep, secureFifoToGState,
    Gen.PrimFifoD2.step, preReset, pushA5, memAB]

end SilicaMine.Spec.Mutants

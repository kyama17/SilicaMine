/-
MUTANT (must be rejected): the reset branch sets both secondary counters to
`00` and `underRst` to `false`, instead of the pinned active-low `$adff` ARST
values (`secondary = 11`, `underRst = 1`).
Killed by `secureFifo_err_zero_of_reachable` / `secureFifo_one_step_projection`
and the reset-branch vacuity witness: the complement sum invariant fails
(`0 + 0 != 3`) and the projection disagrees with `Gen.PrimFifoD2.step`.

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

private def idleIn : FifoInput (BitVec 8) :=
  { inValid := false, inData := 0x00, outReady := false }

/-- Mutant transition: wrong ARST secondary/underRst in the reset branch. -/
private def secureFifoStepMut (s : SecureFifoState) (rst_n : Bool)
    (i : FifoInput (BitVec 8)) : SecureFifoState :=
  if !rst_n then
    { wptrPri := (0 : BitVec 2), wptrSec := (0 : BitVec 2),
      rptrPri := (0 : BitVec 2), rptrSec := (0 : BitVec 2),
      wErr := false, rErr := false, underRst := false, mem := s.mem }
  else
    secureFifoStep s rst_n i

/-- The mutant reset state violates the contract's ARST values and the
reachable invariant; the projection branch also differs on `underRst`. -/
theorem mutant_secure_fifo_reset_wrong_arst :
    let s := secureFifoStepMut preReset false idleIn
    s.wptrSec = 3 ∧ s.underRst = true ∧ secureFifoReachableInv s := by
  simp [secureFifoStepMut, preReset, idleIn, secureFifoReachableInv,
    secureFifoSumInv, memAB]

end SilicaMine.Spec.Mutants

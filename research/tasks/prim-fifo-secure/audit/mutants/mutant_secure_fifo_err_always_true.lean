/-
MUTANT (must be rejected): the registered write-pointer error bit `wErr` is
always set true instead of being computed from the redundant-counter sum.
Killed by `secureFifo_err_zero_of_reachable` / `secureFifo_secure_bridge`:
the reachable invariant requires `wErr = false` and `secureFifoErr = false`.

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

/-- Mutant transition: `wErr` is forced true in every branch. -/
private def secureFifoStepMut (s : SecureFifoState) (rst_n : Bool)
    (i : FifoInput (BitVec 8)) : SecureFifoState :=
  if !rst_n then
    { wptrPri := (0 : BitVec 2), wptrSec := (3 : BitVec 2),
      rptrPri := (0 : BitVec 2), rptrSec := (3 : BitVec 2),
      wErr := true, rErr := false, underRst := true, mem := s.mem }
  else
    let full : Bool := (s.wptrPri.toNat + 2) % 4 == s.rptrPri.toNat
    let empty : Bool := s.wptrPri.toNat == s.rptrPri.toNat
    let push : Bool := i.inValid && !full && !s.underRst
    let pop : Bool := i.outReady && !empty && !s.underRst
    let wnext := secureNextCount s.wptrPri s.wptrSec push
    let rnext := secureNextCount s.rptrPri s.rptrSec pop
    { wptrPri := wnext.1, wptrSec := wnext.2,
      rptrPri := rnext.1, rptrSec := rnext.2,
      wErr := true,
      rErr := decide (s.rptrPri.toNat + s.rptrSec.toNat ≠ 3),
      underRst := false,
      mem := if push then
          Function.update s.mem
            ⟨s.wptrPri.toNat % 2, Nat.mod_lt _ (by decide)⟩ i.inData
        else s.mem }

/-- Under the mutant, `secureFifoErr` is true after a reachable push step. -/
theorem mutant_secure_fifo_err_always_true :
    secureFifoErr (secureFifoStepMut afterDeassert true pushA5) = false ∧
      secureFifoReachableInv (secureFifoStepMut afterDeassert true pushA5) := by
  simp [secureFifoErr, secureFifoReachableInv, secureFifoSumInv,
    secureFifoStepMut, secureNextCount, afterDeassert, pushA5, memAB]

end SilicaMine.Spec.Mutants

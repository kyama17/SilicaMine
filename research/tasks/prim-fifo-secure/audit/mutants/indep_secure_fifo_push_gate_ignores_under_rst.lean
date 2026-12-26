/-
MUTANT (must be rejected): the deasserted push/pop gates drop the
`!s.underRst` guard, allowing a push or pop during the one-cycle post-reset
`underRst` window.  Contract: `push := inValid && !full && !underRst`,
`pop := outReady && !empty && !underRst`, and the one-step projection of the
step must equal frozen `Gen.PrimFifoD2.step` (which blocks both while
`underRst = true`).

Authored at Stage 4 from `contract.json` only.  From the post-reset state
(`wptrPri=0, wptrSec=3, rptrPri=0, rptrSec=3, underRst=true`) with an active
`inValid` input, the mutant advances `wptrPri` and writes storage while the
frozen generated step keeps both unchanged; the one-step projection fails.
Killed by `secureFifo_one_step_projection` / `secureFifo_secure_bridge`.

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

private def postReset : SecureFifoState :=
  { wptrPri := 0, wptrSec := 3, rptrPri := 0, rptrSec := 3,
    wErr := false, rErr := false, underRst := true, mem := memAB }

private def push3C : FifoInput (BitVec 8) :=
  { inValid := true, inData := 0x3C, outReady := false }

/-- Mutant transition: deasserted push/pop gates ignore `underRst`. -/
private def secureFifoStepMutNoUnderRstGate (s : SecureFifoState) (rst_n : Bool)
    (i : FifoInput (BitVec 8)) : SecureFifoState :=
  if !rst_n then
    { wptrPri := (0 : BitVec 2), wptrSec := (3 : BitVec 2),
      rptrPri := (0 : BitVec 2), rptrSec := (3 : BitVec 2),
      wErr := false, rErr := false, underRst := true, mem := s.mem }
  else
    let full : Bool := (s.wptrPri.toNat + 2) % 4 == s.rptrPri.toNat
    let empty : Bool := s.wptrPri.toNat == s.rptrPri.toNat
    let push : Bool := i.inValid && !full
    let pop : Bool := i.outReady && !empty
    let wnext := secureNextCount s.wptrPri s.wptrSec push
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

/-- The kill: contract one-step projection must match `Gen.PrimFifoD2.step`,
which blocks push while `underRst = true`; the mutant advances `wptrPri` and
writes storage. -/
theorem indep_secure_fifo_push_gate_ignores_under_rst :
    secureFifoToGState (secureFifoStepMutNoUnderRstGate postReset true push3C) =
      Gen.PrimFifoD2.step (secureFifoToGState postReset) true push3C := by
  simp [secureFifoStepMutNoUnderRstGate, secureFifoToGState,
    Gen.PrimFifoD2.step, secureNextCount, postReset, push3C, memAB]

end SilicaMine.Spec.IndependentReviewMutants

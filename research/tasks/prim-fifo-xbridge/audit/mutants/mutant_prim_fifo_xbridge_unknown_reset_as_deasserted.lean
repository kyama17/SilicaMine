/-
MUTANT (must be rejected): an unknown reset port (`.x`/`.z`) is silently
treated as the deasserted branch `.one` instead of the conservative all-`.x`
branch.
Killed by `primFifoXBridge_unknown_reset_obs_failure`: unknown reset `.x` at
cycle 0 must leave output observation unknown (`primFifoXBridgeObs = 1`).

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Spec.PrimFifoXBridge

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Spec

/-- Mutant transition: unknown reset takes the deasserted branch. -/
def primFifoXShadowStepMutUnknownAsDeasserted
    (s : PrimFifoXShadowState) (rst_n : FourState)
    (i : FifoInput (BitVec 8)) : PrimFifoXShadowState :=
  if rst_n = .zero ∨ rst_n = .one then
    primFifoXShadowStep s rst_n i
  else
    primFifoXShadowStep s .one i

def primFifoXBridgeRunMut (s0 : PrimFifoXShadowState)
    (inp : Nat → PrimFifoXBridgeInput) : Nat → PrimFifoXShadowState
  | 0 => s0
  | t + 1 => primFifoXShadowStepMutUnknownAsDeasserted
      (primFifoXBridgeRunMut s0 inp t) (inp t).rst_n (inp t).inp

/-- The mutant replaces the explicit conservative all-`.x` unknown-reset
branch by the deasserted branch, so it cannot equal the pinned unknown-reset
transition; the required unknown-reset observer witness therefore fails. -/
theorem mutant_prim_fifo_xbridge_unknown_reset_as_deasserted
    (s : PrimFifoXShadowState) (i : FifoInput (BitVec 8)) :
    primFifoXShadowStepMutUnknownAsDeasserted s .x i =
      primFifoXShadowStep s .x i := by
  simp [primFifoXShadowStepMutUnknownAsDeasserted]

end SilicaMine.Spec.Mutants

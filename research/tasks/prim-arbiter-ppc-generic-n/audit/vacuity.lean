/-
Vacuity witnesses for `prim-arbiter-ppc-generic-n` (issue #66), instantiated
from `contract.json` `acceptance.vacuity_traces`.  Every claim below is a
concrete kernel computation (`decide` over the generic closed forms), so this
file must typecheck with exit 0.  Bit notation is low-endian: `0b1000 : BitVec 4`
is bit 3, and `ppcMaskTop N m` says each asserted bit forces the next higher
bit (so the top bit is unconstrained).

Trace 2 note: under `getLsbD` the lone N=3 MSB mask `0b100` is *top-closed*
(the top bit has no successor); the contract prose's "100 fails" is a
bit-order slip.  The genuine non-top-closed N=3 mask is `0b010`, used below.
-/

import Mathlib
import SilicaMine.Spec.PpcArbiterGeneric

set_option autoImplicit false
set_option linter.unusedVariables false

-- Expose the finite quantifier of `ppcMaskTop` to instance search after unfolding.
attribute [instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

namespace PpcArbiterGenericVacuity

open SilicaMine.Spec.PpcArbiterGeneric

/-! ### Trace 1: N=1 trivial (Fin (1-1) = Fin 0) -/

example : ppcMaskTop 1 (0 : BitVec 1) := by
  unfold ppcMaskTop
  decide
example : ppcMaskTop 1 (1 : BitVec 1) := by
  unfold ppcMaskTop
  decide
example (m : BitVec 1) (req : BitVec 1) (ready : Bool) (hM : ppcMaskTop 1 m) :
    ppcMaskTop 1 (ppcStep 1 ({ mask := m, idx := 0 } : PpcState 1) true req ready).mask :=
  ppcMaskTop_step 1 ({ mask := m, idx := 0 } : PpcState 1) req ready hM

/-! ### Trace 2: N=3 non-power-of-two -/

def s3 : PpcState 3 := { mask := 0b110, idx := 0 }

example : ppcMaskTop 3 (0b110 : BitVec 3) := by
  unfold ppcMaskTop
  decide
example : ¬ ppcMaskTop 3 (0b010 : BitVec 3) := by
  unfold ppcMaskTop
  decide
example : (ppcStep 3 s3 true 0b010 true).mask = 0b100 := by decide
example : ppcMaskTop 3 (ppcStep 3 s3 true 0b010 true).mask := by
  unfold ppcMaskTop
  decide

/-! ### Trace 3: N=4 bridge / ready cases -/

def s4 : PpcState 4 := { mask := 0b1000, idx := 0 }
def reqLow4 : BitVec 4 := 0b0011

example : ppcMaskTop 4 s4.mask := by
  unfold ppcMaskTop
  decide
example : arbReq 4 s4.mask reqLow4 = 0b0011 := by decide
example : ppcPrefix 4 (arbReq 4 s4.mask reqLow4) = 0b1111 := by decide
example : (ppcOut 4 s4 reqLow4).gnt = 0b0001 := by decide
example : (ppcStep 4 s4 true reqLow4 true).mask = 0b1110 := by decide
example : ppcMaskTop 4 (ppcStep 4 s4 true reqLow4 true).mask := by
  unfold ppcMaskTop
  decide
example : (ppcStep 4 s4 true reqLow4 false).mask = 0b1111 := by decide
example : (ppcStep 4 s4 true reqLow4 false).idx = s4.idx := by decide

example : (ppcStep 4 s4 true reqLow4 true).mask =
    (SilicaMine.Spec.PrimArbiterPpcLink.gStep ⟨s4.mask⟩ true reqLow4 true).mask :=
  ppcStep_bridge4_mask s4 reqLow4 true
example : (ppcOut 4 s4 reqLow4).gnt.getLsbD 0 =
    (SilicaMine.Spec.PrimArbiterPpcLink.gOut ⟨s4.mask⟩ reqLow4 true).gnt.getLsbD 0 :=
  ppcOut_bridge4_gnt s4 reqLow4 ⟨0, by decide⟩
example : (SilicaMine.Spec.PrimArbiterPpcLink.gOut
      (SilicaMine.Spec.PrimArbiterPpcLink.gStep ⟨s4.mask⟩ true reqLow4 false) reqLow4 false).idx =
    (SilicaMine.Spec.PrimArbiterPpcLink.gOut ⟨s4.mask⟩ reqLow4 false).idx :=
  SilicaMine.Spec.primArbiterPpc_backpressure_lock ⟨s4.mask⟩ reqLow4 (by decide) (by decide)

/-! ### Trace 4: N=8 granting cycle refutes the bare rank `<` -/

def s8 : PpcState 8 := { mask := 0b10000000, idx := 0 }
def req8 : BitVec 8 := 0b00000011

example : (ppcOut 8 s8 req8).gnt.getLsbD 0 = true := by decide
example : ppcRank 8 s8.mask ⟨0, by decide⟩ = 1 := by decide
example : ppcRank 8 (ppcStep 8 s8 true req8 true).mask ⟨0, by decide⟩ = 7 := by decide
example : ¬ ppcRank 8 (ppcStep 8 s8 true req8 true).mask ⟨0, by decide⟩ <
    ppcRank 8 s8.mask ⟨0, by decide⟩ := by decide
example : (ppcOut 8 s8 req8).gnt.getLsbD 0 = true ∨
    ppcRank 8 (ppcStep 8 s8 true req8 true).mask ⟨0, by decide⟩ <
      ppcRank 8 s8.mask ⟨0, by decide⟩ :=
  ppcRank_step 8 s8 req8 ⟨0, by decide⟩ (by unfold ppcMaskTop; decide) (by decide)

end PpcArbiterGenericVacuity

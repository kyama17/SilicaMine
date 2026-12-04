-- A/B benchmark arm: `simp + decide`.
-- The SAME four representative regression laws as bench/model_arm.lean
-- (2 EDP=1 + 2 N=8), same oleans and host.  Both arms use kernel
-- `decide +revert` as the terminal, so the comparison isolates model_reduce.
import SilicaMine.Spec.YosysPrimArbiterPpcLarge

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace ModelReduceBenchSimpArm

open SilicaMine.Spec
open SilicaMine.Spec.Gen.PrimArbiterPpcN4Edp1Dw8
open SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0

local notation "gStep4" => SilicaMine.Spec.PrimArbiterPpcLargeLink.gStep4
local notation "gOut4" => SilicaMine.Spec.PrimArbiterPpcLargeLink.gOut4
local notation "gStep8" => SilicaMine.Spec.PrimArbiterPpcLargeLink.gStep8
local notation "gOut8" => SilicaMine.Spec.PrimArbiterPpcLargeLink.gOut8

abbrev S4 := SilicaMine.Spec.PrimArbiterPpcLargeLink.GState4
abbrev S8 := SilicaMine.Spec.PrimArbiterPpcLargeLink.GState8

example (s : S4) (req : BitVec 4) (data : Fin 4 → BitVec 8) (hreq : req ≠ 0) :
    (gOut4 s req data true).data =
      data ⟨(gOut4 s req data true).idx.toNat, by omega⟩ &&& 1 := by
  simp [hw_simp]
  intro h
  exact (hreq h).elim

example (s : S4) (req : BitVec 4) (ready : Bool) (hM : maskTopInv4 s.mask) :
    maskTopInv4 (gStep4 s true req ready).mask := by
  rcases s with ⟨mask⟩
  rw [maskTopInv4_iff_bv] at hM ⊢
  simp at hM
  simp [hw_simp]
  decide +revert

example (s : S8) (req : BitVec 8) (ready : Bool) (hM : maskTopInv8 s.mask) :
    maskTopInv8 (gStep8 s true req ready).mask := by
  rcases s with ⟨mask⟩
  rw [maskTopInv8_iff_bv] at hM ⊢
  simp at hM
  simp [hw_simp]
  decide +revert

example (s : S4) (req : BitVec 4) (data : Fin 4 → BitVec 8) (ready : Bool) :
    onehot0_4 (gOut4 s req data ready).gnt := by
  rcases s with ⟨mask⟩
  rw [onehot0_4_iff_bv]
  simp [hw_simp]
  clear data
  decide +revert

end ModelReduceBenchSimpArm

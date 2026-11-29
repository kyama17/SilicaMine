/-
MUTANT (must be rejected): the claim that the constant-shift relation holds at
shift `l = 1` with zero error, i.e. that the cycle-local request specification
is met at one cycle of latency.

False on AW at 3, W at 4: the implementation's B-valid bit is true at cycle 5
while the specification's cycle-4 B-valid bit is false (AW is not offered at
cycle 4), so the error at `t = 4` is 1, not 0.
-/
import SilicaMine.Spec.RtlCost

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

theorem mutant_const_shift_one :
    bObs (AddrW := 4) (DataW := 8)
        ((axi4LiteSlaveCircuit 4 8).eval
          (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 1) (4 + 1)) =
      bObs (AddrW := 4) (DataW := 8)
        (axiWriteSpec (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 1) 4) := by
  have h1 : bObs (AddrW := 4) (DataW := 8)
      ((axi4LiteSlaveCircuit 4 8).eval
        (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 1) (4 + 1)) = 1 := by
    rw [bObs_eq_one_iff, show 4 + 1 = 3 + 1 + 1 by omega]
    exact (axi_write_cost_eq (0 : BitVec 4) (0 : BitVec 8) 3 1 (3 + 1 + 1)).mpr rfl
  have h0 : bObs (AddrW := 4) (DataW := 8)
      (axiWriteSpec (awFirstStream (0 : BitVec 4) (0 : BitVec 8) 3 1) 4) = 0 := by
    have h43 : (4 : Nat) ≠ 3 := by norm_num
    rw [bObs_eq_zero_iff]
    simp [axiWriteSpec, awFirstStream, h43]
  rw [h1, h0]
  norm_num

end SilicaMine.Spec

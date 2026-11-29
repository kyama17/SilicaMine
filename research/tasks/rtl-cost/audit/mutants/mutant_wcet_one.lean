/-
MUTANT (must be rejected): `axi_write_wcet` with the bound `S + 1` replaced by
`1`, i.e. every write completes within one cycle whatever the skew.

False at `u = 0, c = 1`, where the B-valid bit is false at cycles 0 and 1 and
true at cycle 2, so no `k ≤ 1` works.
-/
import SilicaMine.Spec.RtlCost

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

theorem mutant_wcet_one (AddrW DataW : Nat) (u S : Nat) :
    ∃ k, k ≤ 1 ∧
      bObs (AddrW := AddrW) (DataW := DataW)
        ((axi4LiteSlaveCircuit AddrW DataW).eval (awFirstStream 0 0 u S) (u + k)) = 1 := by
  obtain ⟨k, hk, hobs⟩ := axi_write_wcet (AddrW := AddrW) (DataW := DataW) u S
  exact ⟨k, by omega, hobs⟩

end SilicaMine.Spec

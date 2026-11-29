/-
MUTANT (must be rejected): `axi_write_cost_eq` with the conclusion `j = u + 1`,
i.e. an AW-first write completes one cycle after the AW beat whatever the skew.

False at `u = 3, c = 1`, where the B-valid bit is true at cycle 5 and false at
cycle 4: the cost is `u + c + 1`, not `u + 1`.
-/
import SilicaMine.Spec.RtlCost

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

theorem mutant_cost_one (AddrW DataW : Nat) (a : BitVec AddrW) (d : BitVec DataW)
    (u c : Nat) :
    ∀ j, ((axi4LiteSlaveCircuit AddrW DataW).eval (awFirstStream a d u c) j).b.valid
      = true ↔ j = u + 1 := by
  intro j
  constructor
  · intro h
    have h' := (axi_write_cost_eq a d u c j).mp h
    omega
  · intro h
    have h' : j = u + c + 1 := by omega
    exact (axi_write_cost_eq a d u c j).mpr h'

end SilicaMine.Spec

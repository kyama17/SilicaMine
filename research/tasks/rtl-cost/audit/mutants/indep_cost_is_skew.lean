/-
MUTANT (must be rejected): `axi_write_cost_eq` with the conclusion `j = u + c`.
Read from the contract alone, "a write whose W beat trails AW by `c` cycles costs
`1 + c`" invites the misreading that the *response* sits in the cycle where the
W beat arrives, i.e. that the cost is the skew `c` with no separate commit cycle.

Refuted at `u = 0, c = 0`: AW and W arrive together, yet the B-valid bit is
false at cycle 0 and true at cycle 1, so the only response cycle is `u + c + 1`,
not `u + c`.  Likewise at `u = 3, c = 2` the response is at cycle 6, not 5.
-/
import SilicaMine.Spec.RtlCost

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

theorem indep_cost_is_skew (AddrW DataW : Nat) (a : BitVec AddrW) (d : BitVec DataW)
    (u c : Nat) :
    ∀ j, ((axi4LiteSlaveCircuit AddrW DataW).eval (awFirstStream a d u c) j).b.valid
      = true ↔ j = u + c := by
  intro j
  constructor
  · intro h
    have h' := (axi_write_cost_eq a d u c j).mp h
    omega
  · intro h
    have h' : j = u + c + 1 := by omega
    exact (axi_write_cost_eq a d u c j).mpr h'

end SilicaMine.Spec

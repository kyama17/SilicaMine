/-
MUTANT (must be rejected): `axi_write_costRefines` with the deadline `S + 1`
replaced by `S`, i.e. the WCET of a write whose W beat is at most `S` cycles
late taken to be the skew itself rather than `1 + skew`.  This is the
deadline-relation form of the off-by-one in the commit cycle: the transaction
is priced as ending when W arrives, not one cycle later when the response is on
the wire.

Refuted at `t = 0, c = S = 0`: the event stream offers AW and W together at
cycle 0, the deadline `S = 0` only admits the witness `k = 0` (`c ≤ S`), but the
B-valid bit is false at cycle 0 and true at cycle 1, so no `k ≤ 0` reproduces
the goal `1`.  At `S = 1, c = 1` the response is at cycle 2 while the mutant
allows only `k ≤ 1`.
-/
import SilicaMine.Spec.RtlCost

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

theorem indep_wcet_bound_skew (AddrW DataW S : Nat) :
    CostRefines (bObs (AddrW := AddrW) (DataW := DataW)) S
      (axi4LiteSlaveCircuit AddrW DataW)
      (fun inp t =>
        ∃ c, c ≤ S ∧ inp = awFirstStream (0 : BitVec AddrW) (0 : BitVec DataW) t c)
      (fun _ _ => 1) := by
  intro inp t hev
  obtain ⟨c, hcS, rfl⟩ := hev
  refine ⟨c, by omega, ?_⟩
  rw [bObs_eq_one_iff]
  exact (axi_write_cost_eq (0 : BitVec AddrW) (0 : BitVec DataW) t c (t + c)).mpr
    (by omega)

end SilicaMine.Spec

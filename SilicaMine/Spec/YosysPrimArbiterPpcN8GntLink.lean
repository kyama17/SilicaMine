import SilicaMine.Core.ModelReduce
import SilicaMine.Spec.YosysPrimArbiterPpcN8Helpers

/-
N=8 grant one-hot-or-zero link (issue #52).  The concrete bit-trick fact is
established by a 256-case kernel decision over the arbReq word
(`n8_arb_winner_onehot0`), not by a 131072-case enumeration of the state/input
space, which would exhaust the 7.6 GiB host.  No extra axiom, no native
computation.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace SilicaMine.Spec

local notation "gOut8" => SilicaMine.Spec.PrimArbiterPpcLargeLink.gOut8

theorem primArbiterPpcN8GntOnehot0 (s : SilicaMine.Spec.PrimArbiterPpcLargeLink.GState8) (req : BitVec 8) (ready : Bool) :
    onehot0_8 (gOut8 s req ready).gnt := by
  rw [onehot0_8_iff_bv]
  rcases s with ⟨mask⟩
  model_reduce
  simp [hw_simp]
  by_cases h : ready
  · simp [h]
    exact n8_arb_winner_onehot0 (if mask &&& req = 0 then req else mask &&& req)
  · simp [h]

end SilicaMine.Spec

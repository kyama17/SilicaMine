/-!
Frozen Stage-1/2 first lemma for `model-reduce-bench` (issue #52).

This file is outside `SilicaMine/` and is NOT part of the production build.
It records the exact frozen statement from `contract.json` for the Stage-4
reviewer.  Stage 3 reports STUCK on this statement: the pinned #50 shim
declares `data_i` as one `[DW-1:0]` word, so the netlist's EDP=1 datapath is
`data_o = zeroExtend(data_i[idx])` (a single bit), not a full-word select
`data_i[idx] : BitVec 8`.  Proving the frozen statement would require a
different shim/JSON pin and a new G0.

The faithful, kernel-checked law proved in
`SilicaMine/Spec/YosysPrimArbiterPpcLarge.lean` (same signature, explicit
`&&& 1`) is also recorded below.
-/

import Mathlib

set_option autoImplicit false

-- Frozen (Stage-1/2) statement -- NOT PROVED, STUCK against the pinned shim:
--
-- theorem primArbiterPpcData_eq (s : GState) (req : BitVec 4)
--     (data : Fin 4 → BitVec 8) (hreq : req ≠ 0) :
--     (gOut s req data true).data =
--       data ⟨(gOut s req data true).idx.toNat, by omega⟩ := by
--   model_reduce
--   cone_eq

-- Faithful Stage-3 law (compiled in the link module, `#print axioms` clean):
--
-- theorem primArbiterPpcData_eq (s : GState4) (req : BitVec 4)
--     (data : Fin 4 → BitVec 8) (hreq : req ≠ 0) :
--     (gOut4 s req data true).data =
--       data ⟨(gOut4 s req data true).idx.toNat, by omega⟩ &&& 1 := by
--   ...

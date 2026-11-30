import SilicaMine.Spec.YosysSkid

/-!
# Independent mutant `indep_out_data_ungated` — must FAIL to compile

Authored at Stage 4 from `contract.json` only (the frozen name map, the
`$adff`/`$mux`/`$not` cell rules, and the statement of `yosysSkid_out`), not
from the emitted term in `Spec/Gen/SkidDw1.lean`.

Mutation: the netlist port `out_data` is a plain wire carrying `main_data_q`,
so the emitted model exposes `outData := some s.mainData` unconditionally and
drops the `out_valid` gate on the frozen `SkidOutput.outData : Option` field.
This is the natural reading of a Yosys JSON that only knows bit vectors; the
contract (`transcription_obligations`) says the `Option` payload is gated by
the `out_valid` cone.

Refuting state: `s = {mainValid = false, mainData = 1, skidValid = false,
skidData = 0}`.  `rtlSkidOut s` has `outValid = false` and
`outData = none`, while the mutant has `outData = some 1`, so the frozen
`yosysSkid_out` statement below is false.
-/

set_option autoImplicit false

namespace YosysSkidAudit

open SilicaMine.Spec
open SilicaMine.Protocol

/-- The mutated output cone: `out_data` is treated as an ungated wire. -/
def badOut (s : RtlSkidState (BitVec 1)) : SkidOutput (BitVec 1) :=
  { outValid := s.mainValid
    outData := some s.mainData
    inReady := !s.skidValid }

/-- The `yosysSkid_out` equality for the mutant.  This must fail. -/
theorem indep_out_data_ungated (s : RtlSkidState (BitVec 1)) :
    badOut s = rtlSkidOut s := by
  obtain ⟨mv, md, sv, sd⟩ := s
  revert mv md sv sd
  decide

end YosysSkidAudit

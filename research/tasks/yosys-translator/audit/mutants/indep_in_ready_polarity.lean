import SilicaMine.Spec.YosysSkid

/-!
# Independent mutant `indep_in_ready_polarity` — must FAIL to compile

Authored at Stage 4 from `contract.json` only (the frozen name map, the
`$adff`/`$mux`/`$not` cell rules, and the statement of `yosysSkid_out`), not
from the emitted term in `Spec/Gen/SkidDw1.lean`.

Mutation: the `$not` cell feeding `in_ready` is dropped, so the emitted model
uses `inReady := s.skidValid` instead of the netlist's
`in_ready = ~skid_valid_q`.  In this Moore model `in_ready` is a pure output
(the state update reads the register `Q` bits directly), so the mutation is
confined to the output cone and `yosysSkid_out` is the frozen statement that
must reject it.

Refuting state: `s = {mainValid = false, mainData = 0, skidValid = false,
skidData = 0}`.  `rtlSkidOut s` has `inReady = true`, the mutant has
`inReady = false` (polarity dropped); `s = {false,0,true,0}` shows the mirror
image, so the two models disagree on 16 of the 16 states' `inReady` bit.
-/

set_option autoImplicit false

namespace YosysSkidAudit

open SilicaMine.Spec
open SilicaMine.Protocol

/-- The mutated output cone: the `$not` on the `in_ready` wire is dropped. -/
def badOut (s : RtlSkidState (BitVec 1)) : SkidOutput (BitVec 1) :=
  { outValid := s.mainValid
    outData := if s.mainValid then some s.mainData else none
    inReady := s.skidValid }

/-- The `yosysSkid_out` equality for the mutant.  This must fail. -/
theorem indep_in_ready_polarity (s : RtlSkidState (BitVec 1)) :
    badOut s = rtlSkidOut s := by
  obtain ⟨mv, md, sv, sd⟩ := s
  revert mv md sv sd
  decide

end YosysSkidAudit

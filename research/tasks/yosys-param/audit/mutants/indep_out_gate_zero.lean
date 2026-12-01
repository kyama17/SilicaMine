import SilicaMine.Spec.YosysSkidParamLink

/-!
# Independent mutant `indep_out_gate_zero` -- must FAIL to compile

Authored at Stage 4 from `contract.json` only (the output obligation in
`nl_spec`: the generated module has `out at SkidOutput (BitVec W)`;
`transcription_obligations`: "the output ports are combinational cones of the
state only (Moore); `outData` is gated by the `out_valid` cone to form the
frozen `SkidOutput` Option interface").

Mutation: instead of the `none` of the frozen `SkidOutput` interface, the
payload is gated to the zero word, i.e. `outData := some (if s.mainValid then
s.mainData else BitVec.ofNat W 0)`.  `outValid` and `inReady` are unchanged,
so a mutant is only visible through the `none` side of the gate -- the case the
contract's vacuity witness (3') is there to pin down.

Refuting witness: `W = 5`, `s = {mainValid := false, mainData := 19,
skidValid := false, skidData := 0}`.  `yosysSkidParam_out` (contract
`formal.output_statement`) requires `outData = none` (the payload is hidden
while `out_valid` is low); the mutant yields `some 0`.  Any state with a
non-zero `mainData` and `mainValid = false` refutes it, at every width; `W = 5`
is used so that `none` and `some 0` are distinguishable as values rather than
as the same empty bit-vector.
-/

set_option autoImplicit false

namespace YosysSkidParamAudit

open SilicaMine.Spec
open SilicaMine.Protocol

/-- The mutated output cone: the `out_valid` gate is replaced by a zero word, so
the payload is always present as a `some`. -/
def badOut {W : Nat} (s : RtlSkidState (BitVec W)) : SkidOutput (BitVec W) :=
  { outValid := s.mainValid
    outData := some (if s.mainValid then s.mainData else BitVec.ofNat W 0)
    inReady := (!s.skidValid) }

/-- The `yosysSkidParam_out` equality at the refuting witness: correct is
`outData = none`, the mutant gives `outData = some 0`. -/
theorem indep_out_gate_zero :
    badOut (W := 5)
        { mainValid := false, mainData := 19, skidValid := false, skidData := 0 } =
      rtlSkidOut (α := BitVec 5)
        { mainValid := false, mainData := 19, skidValid := false, skidData := 0 } := by
  decide

end YosysSkidParamAudit

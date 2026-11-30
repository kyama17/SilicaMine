import SilicaMine.Spec.YosysSkid

/-!
# Mutant `mutant_pmux_fallback` — must FAIL to compile

Mutation: the `$pmux` `$procmux$34` fallback `A` (the `2'b01` default case) for
`skid_valid_q` is replaced by `B[0]`'s value on the witness, i.e. `1` instead
of the correct `0`.

Witness: `s = {mainValid=false, mainData=0, skidValid=true, skidData=1}`
(`2'b01`), quiet input `{inValid=false, inData=0, outReady=false}`.  The
correct `skidValid` is `false`; the mutant returns `true`, so the
`yosysSkid_step` statement below is false and `decide` must reject it.
-/

set_option autoImplicit false

namespace YosysSkidAudit

open SilicaMine.Spec
open SilicaMine.Protocol

/-- The mutated step: the `skid_valid_q` `$pmux` fallback is `true`. -/
def badStep (s : RtlSkidState (BitVec 1)) (rst_n : Bool)
    (i : SkidInput (BitVec 1)) : RtlSkidState (BitVec 1) :=
  { mainValid := (if rst_n then (if ((s.skidValid == true) && (s.mainValid == true)) then (if i.outReady then true else s.mainValid) else (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then (if i.inValid then true else false) else s.mainValid) else (if (!(s.skidValid || s.mainValid)) then (if i.inValid then true else s.mainValid) else true))) else false),
    mainData := (if rst_n then (if ((s.skidValid == true) && (s.mainValid == true)) then (if i.outReady then s.skidData else s.mainData) else (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then (if i.inValid then i.inData else s.mainData) else s.mainData) else (if (!(s.skidValid || s.mainValid)) then (if i.inValid then i.inData else s.mainData) else s.skidData))) else 0),
    skidValid := (if rst_n then (if ((s.skidValid == true) && (s.mainValid == true)) then (if i.outReady then false else s.skidValid) else (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then s.skidValid else (if i.inValid then true else s.skidValid)) else (if (!(s.skidValid || s.mainValid)) then s.skidValid else true))) else false),
    skidData := (if rst_n then (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then s.skidData else (if i.inValid then i.inData else s.skidData)) else s.skidData) else 0) }

/-- The `yosysSkid_step` equality for the mutant.  This must fail. -/
theorem mutant_pmux_fallback (s : RtlSkidState (BitVec 1))
    (i : SkidInput (BitVec 1)) : badStep s true i = rtlSkidStep s i := by
  obtain ⟨mv, md, sv, sd⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  revert mv md sv sd iv id ory
  decide

end YosysSkidAudit

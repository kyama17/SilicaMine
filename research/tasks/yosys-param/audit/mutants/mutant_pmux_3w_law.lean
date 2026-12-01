import SilicaMine.Spec.YosysSkidParamLink

/-!
# Mutant `mutant_pmux_3w_law` -- must FAIL to compile

Mutation: the width law maps the `3*DATA_W` port `$procmux$19.B`
(`S_WIDTH = 3`, `WIDTH = DATA_W`) to a single `W` word, so only the
`2'b11` arm survives and the `2'b10` / `00` arms collapse to the pmux
fallback `A = skid_data_q`.  This is exactly the failure the family fit
prevents: at a single width `3*W` and `W` are different numbers, so the
law is checkable only on the family.

Refuting witness: `W = 5`, `s = {mainValid := true, mainData := 5,
skidValid := false, skidData := 0}`, `i = {inValid := true, inData := 21,
outReady := true}`.

The correct model gives `mainData = 21` (the new beat is accepted); the mutant gives `mainData = 0` (= `skidData`).  The
`yosysSkidParam_step` equality instantiated at this witness is therefore false,
so `decide` must reject it.  This is a refutation of the *mutation*, not a typo:
the rest of the mutated term is the emitted body verbatim.
-/

set_option autoImplicit false

namespace YosysSkidParamAudit

open SilicaMine.Spec
open SilicaMine.Protocol

instance (W : Nat) : DecidableEq (RtlSkidState (BitVec W)) := fun a b =>
  decidable_of_iff
    ((a.mainValid, a.skidValid, a.mainData, a.skidData) =
      (b.mainValid, b.skidValid, b.mainData, b.skidData))
    (by
      rcases a with ⟨a1, a2, a3, a4⟩
      rcases b with ⟨b1, b2, b3, b4⟩
      simp [RtlSkidState.mk.injEq, and_left_comm])

/-- The mutated transition: `$procmux$19.B` is read as one `W` word, so `mainData` becomes
`if s.skidValid && s.mainValid then (if i.outReady then s.skidData else s.mainData)
else s.skidData`. -/
def badStep {W : Nat} (s : RtlSkidState (BitVec W)) (rst_n : Bool)
    (i : SkidInput (BitVec W)) : RtlSkidState (BitVec W) :=
  { mainValid := (if rst_n then (if ((s.skidValid == true) && (s.mainValid == true)) then (if i.outReady then true else s.mainValid) else (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then (if i.inValid then true else false) else s.mainValid) else (if (!(s.skidValid || s.mainValid)) then (if i.inValid then true else s.mainValid) else true))) else false),
    mainData := (if rst_n then (if ((s.skidValid == true) && (s.mainValid == true)) then (if i.outReady then s.skidData else s.mainData) else s.skidData) else BitVec.ofNat W 0),
    skidValid := (if rst_n then (if ((s.skidValid == true) && (s.mainValid == true)) then (if i.outReady then false else s.skidValid) else (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then s.skidValid else (if i.inValid then true else s.skidValid)) else (if (!(s.skidValid || s.mainValid)) then s.skidValid else false))) else false),
    skidData := (if rst_n then (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then s.skidData else (if i.inValid then i.inData else s.skidData)) else s.skidData) else BitVec.ofNat W 0) }

/-- The `yosysSkidParam_step` equality at the refuting witness. -/
theorem mutant_pmux_3w_law :
    badStep (W := 5) { mainValid := true, mainData := 5, skidValid := false, skidData := 0 }
        true { inValid := true, inData := 21, outReady := true } =
      rtlSkidStep (α := BitVec 5) { mainValid := true, mainData := 5, skidValid := false, skidData := 0 }
        { inValid := true, inData := 21, outReady := true } := by
  decide

end YosysSkidParamAudit

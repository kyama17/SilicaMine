import SilicaMine.Spec.YosysSkidParamLink

/-!
# Mutant `mutant_data_mux_select` -- must FAIL to compile

Mutation: the data `$mux` `$procmux$23` (`A = main_data_q`, `B = in_data`,
`S = in_valid`) ignores its select and returns `B` (`inData`), so the
`2'b10` arm of `mainData` becomes `if i.outReady then i.inData else s.mainData`.

Refuting witness: `W = 5`, `s = {mainValid := true, mainData := 5,
skidValid := false, skidData := 0}`, `i = {inValid := false, inData := 21,
outReady := true}`.

The correct model gives `mainData = 5` (the payload register holds while `in_valid` is low); the mutant gives `mainData = 21` (= `inData`).  The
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

/-- The mutated transition: `mainData` in the `2'b10` arm takes `i.inData` whenever `outReady`,
regardless of `in_valid`. -/
def badStep {W : Nat} (s : RtlSkidState (BitVec W)) (rst_n : Bool)
    (i : SkidInput (BitVec W)) : RtlSkidState (BitVec W) :=
  { mainValid := (if rst_n then (if ((s.skidValid == true) && (s.mainValid == true)) then (if i.outReady then true else s.mainValid) else (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then (if i.inValid then true else false) else s.mainValid) else (if (!(s.skidValid || s.mainValid)) then (if i.inValid then true else s.mainValid) else true))) else false),
    mainData := (if rst_n then (if ((s.skidValid == true) && (s.mainValid == true)) then (if i.outReady then s.skidData else s.mainData) else (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then i.inData else s.mainData) else (if (!(s.skidValid || s.mainValid)) then (if i.inValid then i.inData else s.mainData) else s.skidData))) else BitVec.ofNat W 0),
    skidValid := (if rst_n then (if ((s.skidValid == true) && (s.mainValid == true)) then (if i.outReady then false else s.skidValid) else (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then s.skidValid else (if i.inValid then true else s.skidValid)) else (if (!(s.skidValid || s.mainValid)) then s.skidValid else false))) else false),
    skidData := (if rst_n then (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then s.skidData else (if i.inValid then i.inData else s.skidData)) else s.skidData) else BitVec.ofNat W 0) }

/-- The `yosysSkidParam_step` equality at the refuting witness. -/
theorem mutant_data_mux_select :
    badStep (W := 5) { mainValid := true, mainData := 5, skidValid := false, skidData := 0 }
        true { inValid := false, inData := 21, outReady := true } =
      rtlSkidStep (α := BitVec 5) { mainValid := true, mainData := 5, skidValid := false, skidData := 0 }
        { inValid := false, inData := 21, outReady := true } := by
  decide

end YosysSkidParamAudit

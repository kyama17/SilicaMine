import SilicaMine.Spec.YosysSkidParamLink

/-!
# Mutant `mutant_reset_polarity_w` -- must FAIL to compile

Mutation: every `$adff` of the family has `ARST_POLARITY = 0`
(active-low `rst_n`), but the mutated mode reads it as `1` at symbolic
width, i.e. the step becomes `if rst_n then init else D` instead of
`if rst_n then D else init`.  The polarity is a per-register parameter,
not a width: it must be read from the family, never inferred from `W`.

Refuting witness: `W = 5`, `s = {mainValid := true, mainData := 5,
skidValid := false, skidData := 0}`, `i = {inValid := false, inData := 0,
outReady := false}`,
`rst_n = true` (reset deasserted).

The correct model gives `mainValid = true` (reset deasserted keeps the state); the mutant gives `mainValid = false` (it loads the reset value).  The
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

/-- The mutated transition: reset is applied when `rst_n` is true instead of low. -/
def badStep {W : Nat} (s : RtlSkidState (BitVec W)) (rst_n : Bool)
    (i : SkidInput (BitVec W)) : RtlSkidState (BitVec W) :=
  genStepParam s (!rst_n) i

/-- The `yosysSkidParam_step` equality at the refuting witness. -/
theorem mutant_reset_polarity_w :
    badStep (W := 5) { mainValid := true, mainData := 5, skidValid := false, skidData := 0 }
        true { inValid := false, inData := 0, outReady := false } =
      rtlSkidStep (α := BitVec 5) { mainValid := true, mainData := 5, skidValid := false, skidData := 0 }
        { inValid := false, inData := 0, outReady := false } := by
  decide

end YosysSkidParamAudit

import SilicaMine.Spec.YosysSkidParamLink

/-!
# Independent mutant `indep_reset_sync` -- must FAIL to compile

Authored at Stage 4 from `contract.json` only (the `$adff` rule in
`emission.cell_semantics` and the reset obligation in
`transcription_obligations`: "each `$adff` is reset per register from its own
`ARST_POLARITY`/`ARST_VALUE` ... all four are active-low reset-to-zero").

Mutation: the reset is treated as *synchronous*, i.e. it is not part of the
netlist transition at all but only of a separate post-reset state (the
`always @(posedge clk)` style reading of `rst_n`).  Concretely the four
`if rst_n then <D> else <reset value>` arms of the emitted body collapse to the
`then` branch, so `badStep s rst_n i` no longer depends on `rst_n`.  The rest
of the mutated term is the emitted body verbatim.

Refuting witness: `W = 5`, `s = {mainValid := true, mainData := 5,
skidValid := true, skidData := 7}`, `i = {inValid := true, inData := 12,
outReady := true}`, `rst_n = false`.  `yosysSkidParam_reset` (contract
`formal.reset_statement`) requires this to be `genInitParam 5` =
`{false, 0, false, 0}`; the mutant yields the normal next state
`{true, 7, false, 7}` (`mainData` takes `skidData`, `skidValid` drains).  The
mismatch is not a width artefact: any state with a non-zero payload refutes the
mutant at any `W`, and `W = 5` is used so that the payload is visibly not the
reset constant.
-/

set_option autoImplicit false

namespace YosysSkidParamAudit

open SilicaMine.Spec
open SilicaMine.Protocol

/-- `RtlSkidState` is a four-field record; this is the only instance `decide`
needs here (neither the hand model nor the generated one derives it). -/
instance (W : Nat) : DecidableEq (RtlSkidState (BitVec W)) := fun a b =>
  decidable_of_iff
    ((a.mainValid, a.skidValid, a.mainData, a.skidData) =
      (b.mainValid, b.skidValid, b.mainData, b.skidData))
    (by
      rcases a with ⟨a1, a2, a3, a4⟩
      rcases b with ⟨b1, b2, b3, b4⟩
      simp [RtlSkidState.mk.injEq, and_left_comm])

/-- The mutated transition: the emitted body with the `rst_n` mux removed, so
the asynchronous reset never loads `ARST_VALUE` into the state. -/
def badStep {W : Nat} (s : RtlSkidState (BitVec W)) (rst_n : Bool)
    (i : SkidInput (BitVec W)) : RtlSkidState (BitVec W) :=
  let _ := rst_n
  { mainValid := (if ((s.skidValid == true) && (s.mainValid == true)) then (if i.outReady then true else s.mainValid) else (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then (if i.inValid then true else false) else s.mainValid) else (if (!(s.skidValid || s.mainValid)) then (if i.inValid then true else s.mainValid) else true))),
    mainData := (if ((s.skidValid == true) && (s.mainValid == true)) then (if i.outReady then s.skidData else s.mainData) else (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then (if i.inValid then i.inData else s.mainData) else s.mainData) else (if (!(s.skidValid || s.mainValid)) then (if i.inValid then i.inData else s.mainData) else s.skidData))),
    skidValid := (if ((s.skidValid == true) && (s.mainValid == true)) then (if i.outReady then false else s.skidValid) else (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then s.skidValid else (if i.inValid then true else s.skidValid)) else (if (!(s.skidValid || s.mainValid)) then s.skidValid else false))),
    skidData := (if ((s.skidValid == false) && (s.mainValid == true)) then (if i.outReady then s.skidData else (if i.inValid then i.inData else s.skidData)) else s.skidData) }

/-- The `yosysSkidParam_reset` equality at the refuting witness: correct is
`genInitParam 5 = {false, 0, false, 0}`, the mutant gives
`{true, 7, false, 7}`. -/
theorem indep_reset_sync :
    badStep (W := 5) { mainValid := true, mainData := 5, skidValid := true, skidData := 7 }
        false { inValid := true, inData := 12, outReady := true } =
      genInitParam 5 := by
  decide

end YosysSkidParamAudit

import SilicaMine.Spec.YosysSkid

/-!
# Mutant `mutant_reset_polarity` — must FAIL to compile

Mutation: the `$adff` `ARST_POLARITY = 0` is ignored; reset is treated as
active-high, i.e. the next state is `if !rst_n then D else ARST_VALUE` instead
of `if rst_n then D else ARST_VALUE`.

Witness: `s = {mainValid=true, mainData=1, skidValid=false, skidData=0}`,
`i = {inValid=false, inData=0, outReady=false}`, `rst_n = true`.  The correct
model keeps `{true,1,false,0}`; the mutant loads `init {false,0,false,0}`, so
the `yosysSkid_step` statement below is false and `decide` must reject it.
-/

set_option autoImplicit false

namespace YosysSkidAudit

open SilicaMine.Spec
open SilicaMine.Protocol

/-- The mutated step: reset applied when `rst_n` is **true** (wrong polarity). -/
def badStep (s : RtlSkidState (BitVec 1)) (rst_n : Bool)
    (i : SkidInput (BitVec 1)) : RtlSkidState (BitVec 1) :=
  genStep s (!rst_n) i

/-- The `yosysSkid_step` equality for the mutant.  This must fail. -/
theorem mutant_reset_polarity (s : RtlSkidState (BitVec 1))
    (i : SkidInput (BitVec 1)) : badStep s true i = rtlSkidStep s i := by
  obtain ⟨mv, md, sv, sd⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  revert mv md sv sd iv id ory
  decide

end YosysSkidAudit

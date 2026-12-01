import SilicaMine.Spec.YosysFifoParamLink

/-!
# Mutant `mutant_count_width_one` -- must FAIL to compile

Mutation (contract `acceptance.mutant_targets[1]`): the occupancy counter is
updated at `COUNT_W = 1` and zero-extended to 2 bits, i.e. `$add`/`$sub` are
emitted at the *pointer* width instead of the 2-bit counter width, so the
counter wraps at 2 instead of 4.

Refuting witness: `W = 5`, `s = {head=0, tail=1, count=1, mem=[3,9]}`,
`i = {inValid=true, inData=17, outReady=false}` (push only).  The correct count
update is `1 + 1 = 2` at `BitVec 2`; the mutant computes `1 + 1 = 0` at
`BitVec 1` and zero-extends, giving 0.  The equation below is the
`yosysFifoParam_step` obligation on the `count` field at that witness, so it is
*false* for the mutant and `decide` must reject it.  The `W = 1` analogue
(`count = 1`, push only) fails too.

This is a refutation of the mutation, not a typo: `badStep` is the emitted
transition with only the counter width changed.
-/

set_option autoImplicit false

namespace YosysFifoParamAudit

open SilicaMine.Spec
open SilicaMine.Spec.YosysFifoParam
open SilicaMine.Protocol

/-- The two-word memory `[a, b]`. -/
def mem2 {W : Nat} (a b : BitVec W) : Fin (fifoDepth 1) → BitVec W :=
  fun k => if (k : Nat) = 0 then a else b

/-- The mutated transition: the counter arithmetic is done at `BitVec 1` and
zero-extended to the emitted `BitVec 2`. -/
def badStep {W : Nat} (s : GState W) (rst_n : Bool)
    (i : FifoInput (BitVec W)) : GState W :=
  let push := i.inValid && decide (s.count.toNat < 2)
  let pop := i.outReady && decide (0 < s.count.toNat)
  let c1 : BitVec 1 := BitVec.setWidth 1 s.count
  let next : BitVec 1 :=
    if push && !pop then c1 + 1 else if pop && !push then c1 - 1 else c1
  { gStep s rst_n i with
    count := if rst_n then BitVec.setWidth 2 next else 0 }

/-- The refuting state: one entry, written through `tail = 1`. -/
def s5 : GState 5 := { head := 0, tail := 1, count := 1, mem := mem2 3 9 }

/-- The refuting input: push only, so the counter increments. -/
def i5 : FifoInput (BitVec 5) := { inValid := true, inData := 17, outReady := false }

/-- The `yosysFifoParam_step` obligation on `count` at the refuting witness:
correct is 2, the mutant gives 0. -/
theorem mutant_count_width_one :
    (badStep s5 true i5).count = (rtlFifoStep 1 (toRtl s5) i5).count := by
  decide

end YosysFifoParamAudit

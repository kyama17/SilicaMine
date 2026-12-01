import SilicaMine.Spec.YosysFifoParamLink

/-!
# Mutant `mutant_write_always_zero` -- must FAIL to compile

Mutation (contract `acceptance.mutant_targets[2]`): the memory write ignores
`tail` and always updates index 0, i.e. the checked fold of the two `$dff` words
(L9) is replaced by the guess `mem[0] <= inData`.

Refuting witness: `W = 5`, `s = {head=0, tail=1, count=1, mem=[0,0]}`,
`i = {inValid=true, inData=17, outReady=false}` (push only).  The correct next
memory is `[0,17]` (the write goes through `tail = 1`); the mutant gives
`[17,0]`.  The equation below is the `yosysFifoParam_step` obligation on
`mem[1]` at that witness, so it is *false* for the mutant and `decide` must
reject it.  The `W = 1` analogue with `inData = 1` fails too.

This is a refutation of the mutation, not a typo: `badStep` is the emitted
transition with only the write index changed; the reset hold is kept, so the
kill is due to the write and not to a missing hold on `rst_n`.
-/

set_option autoImplicit false

namespace YosysFifoParamAudit

open SilicaMine.Spec
open SilicaMine.Spec.YosysFifoParam
open SilicaMine.Protocol

/-- The two-word memory `[a, b]`. -/
def mem2 {W : Nat} (a b : BitVec W) : Fin (fifoDepth 1) → BitVec W :=
  fun k => if (k : Nat) = 0 then a else b

/-- Index `0` of the generated memory. -/
def idx0 : Fin (fifoDepth 1) := ⟨0, by simp [fifoDepth]⟩

/-- Index `1` of the generated memory. -/
def idx1 : Fin (fifoDepth 1) := ⟨1, by simp [fifoDepth]⟩

/-- The mutated transition: the memory write always updates index 0. -/
def badStep {W : Nat} (s : GState W) (rst_n : Bool)
    (i : FifoInput (BitVec W)) : GState W :=
  let push := i.inValid && decide (s.count.toNat < 2)
  { gStep s rst_n i with
    mem := if rst_n && push then Function.update s.mem idx0 i.inData else s.mem }

/-- The refuting state: one entry, `tail = 1`, empty memory. -/
def s5 : GState 5 := { head := 0, tail := 1, count := 1, mem := mem2 0 0 }

/-- The refuting input: push only, `inData = 17`. -/
def i5 : FifoInput (BitVec 5) := { inValid := true, inData := 17, outReady := false }

/-- The `yosysFifoParam_step` obligation on `mem[1]` at the refuting witness:
correct is 17, the mutant gives 0. -/
theorem mutant_write_always_zero :
    (badStep s5 true i5).mem idx1 = (rtlFifoStep 1 (toRtl s5) i5).mem idx1 := by
  decide

end YosysFifoParamAudit

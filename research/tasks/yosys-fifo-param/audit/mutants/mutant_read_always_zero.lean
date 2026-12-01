import SilicaMine.Spec.YosysFifoParamLink

/-!
# Mutant `mutant_read_always_zero` -- must FAIL to compile

Mutation (contract `acceptance.mutant_targets[0]`): the read `$pmux` ignores
`head` and always selects `mem[0]`, i.e. the generated output becomes

`outData := if 0 < count then some (mem[0]) else none`

instead of `some (if head = 1 then mem 1 else mem 0)`.  This is the reading a
per-instance transcription makes when it misses that `$pmux$77.S` is
`{head_q, !head_q}` and not a constant.

Refuting witness: `W = 5`, `s = {head=1, tail=0, count=2, mem=[3,17]}`.  The
correct `outData` is `some 17` (the read pointer addresses the second word);
the mutant gives `some 3`.  The equation below is the `yosysFifoParam_out`
obligation at that witness, so it is *false* for the mutant and `decide` must
reject it.  The same witness at `W = 1` with `mem = [1,0]` also fails, so the
kill is not a width artefact.

This is a refutation of the mutation, not a typo: the rest of `badOut` is the
emitted output cone verbatim (`outValid`, `inReady`, and the `Option` gate).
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

/-- The mutated output cone: the read mux is pinned to `mem[0]`. -/
def badOut {W : Nat} (s : GState W) : FifoOutput (BitVec W) :=
  { outValid := decide (0 < s.count.toNat)
    outData := if 0 < s.count.toNat then some (s.mem idx0) else none
    inReady := decide (s.count.toNat < 2) }

/-- The refuting state: `head` addresses the second word. -/
def s5 : GState 5 := { head := 1, tail := 0, count := 2, mem := mem2 3 17 }

/-- A pop-capable input; the read cone is Moore-shaped, so it does not matter. -/
def i5 : FifoInput (BitVec 5) := { inValid := false, inData := 0, outReady := true }

/-- The `yosysFifoParam_out` obligation at the refuting witness: correct is
`some 17`, the mutant gives `some 3`. -/
theorem mutant_read_always_zero :
    (badOut s5).outData = (rtlFifoOut 1 (toRtl s5) i5).outData := by
  decide

end YosysFifoParamAudit

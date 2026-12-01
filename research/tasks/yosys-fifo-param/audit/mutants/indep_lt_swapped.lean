import SilicaMine.Spec.YosysFifoParamLink

/-!
# Independent mutant `indep_lt_swapped` -- must FAIL to compile

Authored at Stage 4 from `contract.json` only.  The `$lt` cell
`$lt$rtl/sync_fifo.sv:34$31` computes `in_ready = count_q < DEPTH`: the contract
fixes its A port to the 2-bit counter and its B port to the zero-extended
32-bit literal `DEPTH = 2` (`translation.produced_terms.push`,
`L11_multibit_control`: "`$lt` is an unsigned `toNat` comparison against a
literal").  The generated `out` therefore has

`inReady := decide (s.count.toNat < 2)`.

Mutation: the operands are swapped, so the comparison reads
`2 < count` (`B < A`).  This is a plausible transcription slip: both operands
are control-class and both have the right *kind* of width, so only the
direction of the inequality distinguishes them.

Refuting witness: `W = 5`, `s = {head=0, tail=0, count=0, mem=[3,17]}`.
The correct `inReady` is `true` (an empty FIFO accepts a beat); the mutant
gives `false`.  The obligation below is the `inReady` component of
`yosysFifoParam_out` at that state and width, so it is *false* for the mutant
and `decide` must reject it.  The same witness refutes the swap at every width;
`W = 5` is used to match the other FIFO mutant witnesses.
-/

set_option autoImplicit false

namespace YosysFifoParamAudit

open SilicaMine.Spec
open SilicaMine.Spec.YosysFifoParam
open SilicaMine.Protocol

/-- The two-word memory `[a, b]` of the generated state at `DEPTH = 2`. -/
def mem2 {W : Nat} (a b : BitVec W) : Fin (fifoDepth 1) → BitVec W :=
  fun k => if (k : Nat) = 0 then a else b

/-- Index `0` of the generated memory. -/
def idx0 : Fin (fifoDepth 1) := ⟨0, by simp [fifoDepth]⟩

/-- Index `1` of the generated memory. -/
def idx1 : Fin (fifoDepth 1) := ⟨1, by simp [fifoDepth]⟩

/-- The mutated output cone: the read mux and the valid gate are the emitted
ones, but `in_ready` compares `DEPTH < count` instead of `count < DEPTH`. -/
def badOut {W : Nat} (s : GState W) : FifoOutput (BitVec W) :=
  { outValid := decide (0 < s.count.toNat)
    outData :=
      if decide (0 < s.count.toNat) then
        some (if s.head = 1 then s.mem idx1 else s.mem idx0)
      else none
    inReady := decide (2 < s.count.toNat) }

/-- The refuting state: empty (`count = 0`), with a non-empty memory. -/
def s5 : GState 5 := { head := 0, tail := 0, count := 0, mem := mem2 3 17 }

/-- A pop-capable input; the output cone is Moore-shaped. -/
def i5 : FifoInput (BitVec 5) := { inValid := false, inData := 0, outReady := true }

/-- The `inReady` component of `yosysFifoParam_out` at the witness: correct
`true`, the swapped mutant gives `false`. -/
theorem indep_lt_swapped :
    (badOut s5).inReady = (rtlFifoOut 1 (toRtl s5) i5).inReady := by
  decide

end YosysFifoParamAudit

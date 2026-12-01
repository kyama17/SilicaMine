import SilicaMine.Spec.YosysFifoParamLink

/-!
# Independent mutant `indep_reset_clears_mem` -- must FAIL to compile

Authored at Stage 4 from `contract.json` only.  The reset equality
(`formal.reset_statement`, `yosysFifoParam_reset`) says that with `rst_n` low
the generated step clears the control and **holds** the memory:

`gStep s false i = {head := 0, tail := 0, count := 0, mem := s.mem}`

because the two `$dff` words carry no reset (contract L8; `translation.produced_terms`
has the memory write gated by `rst_n && push`, so the reset branch leaves `mem`
alone).  The RTL has the same convention: `mem` is not assigned in the
`if (!rst_n)` branch of `rtl/sync_fifo.sv`.

Mutation: the reset branch clears the memory to the `gInit` zero word, i.e. it
treats the `$dff` array as if it had an `ARST_VALUE`.  This is the most common
misreading of a Yosys `$dff` word, and the contract calls it out explicitly as
a convention rather than an RTL fact.

Refuting witness: `W = 5`, `s = {head=1, tail=0, count=2, mem=[3,9]}`,
`rst_n = false`.  The correct `mem[1]` is `9`; the mutant gives `0`.  The
obligation below is the memory component of `yosysFifoParam_reset` at that
state and width, so it is *false* for the mutant and `decide` must reject it.
-/

set_option autoImplicit false

namespace YosysFifoParamAudit

open SilicaMine.Spec
open SilicaMine.Spec.YosysFifoParam
open SilicaMine.Protocol

/-- The two-word memory `[a, b]` of the generated state at `DEPTH = 2`. -/
def mem2 {W : Nat} (a b : BitVec W) : Fin (fifoDepth 1) → BitVec W :=
  fun k => if (k : Nat) = 0 then a else b

/-- Index `1` of the generated memory. -/
def idx1 : Fin (fifoDepth 1) := ⟨1, by simp [fifoDepth]⟩

/-- The mutated transition: identical to `gStep`, except that the reset branch
zeroes the memory instead of holding it. -/
def badStep {W : Nat} (s : GState W) (rst_n : Bool)
    (i : FifoInput (BitVec W)) : GState W :=
  let good := gStep s rst_n i
  { good with mem := if rst_n then good.mem else fun _ => 0 }

/-- The refuting state: a non-empty memory at `count = 2`. -/
def s5 : GState 5 := { head := 1, tail := 0, count := 2, mem := mem2 3 9 }

/-- A reset-cycle input; the memory branch ignores the input. -/
def i5 : FifoInput (BitVec 5) := { inValid := true, inData := 17, outReady := true }

/-- The memory component of `yosysFifoParam_reset` at the witness: correct
`mem[1] = 9`, the mutant gives `0`. -/
theorem indep_reset_clears_mem :
    (badStep s5 false i5).mem idx1 = (s5.mem idx1) := by
  decide

end YosysFifoParamAudit

import SilicaMine.Spec.YosysFifoParamLink

/-!
# Vacuity witness for `yosys-fifo-param` (symbolic `DATA_W`, `DEPTH = 2`)

Concrete evaluations of the **generated** model
(`SilicaMine/Spec/YosysFifoParam.lean`, emitted once at `{W : Nat}` from the
six-member Yosys 0.33 family) at `W = 1` and `W = 5`.  Every state below has a
**non-empty memory**, so a model that collapsed the array, dropped the write,
or always read word 0 cannot pass: these are evaluations of the generated
`step`/`out`, not `rfl` against the hand model.

Two widths are exercised (contract `acceptance.two_width_requirement`):
`W = 5` is the width used by the mutant witnesses and `W = 1` is the narrowest
legal member of the fitted family.  Both read addresses, a write to each word,
full and empty, and the reset-holds-memory case appear.

Matches `contract.json` `acceptance.vacuity_content` (there is no separate
`vacuity_obligations` key in this contract; the list below is that entry, item
by item):

1. `W = 5`, `s = {head=0, tail=1, count=1, mem=[3,9]}`,
   `i = {inValid=true, inData=17, outReady=false}`: `count = 2`, `tail = 0`,
   `mem[1] = 17`, `mem[0] = 3` unchanged (a write through `tail`);
2. `s = {head=1, tail=0, count=2, mem=[3,17]}` gives
   `outData = some 17` (the read mux follows `head`);
3. `s = {head=0, tail=0, count=2, mem=[3,17]}` with a pop-only input moves
   `head` to 1 and leaves the memory unchanged;
4. `rst_n = false` clears the control and **holds** the memory (`mem[1] = 9`,
   not 0) -- the `$dff` words have no reset;
5. `W = 1`, `s = {head=1, tail=1, count=1, mem=[1,0]}` gives
   `outData = some 0`, and a pop-only step gives `head = 0`, `count = 0`;
6. `count = 2` gives `inReady = false` and `outValid = true` (full), `count = 0`
   gives `outData = none` and `inReady = true` (empty);
7. a push-only step at `count = 1` writes `mem[1] = 1` at `W = 1`.
-/

set_option autoImplicit false

namespace YosysFifoParamAudit

open SilicaMine.Spec
open SilicaMine.Protocol

/-- The two-word memory `[a, b]` of the generated `GState` at `DEPTH = 2`. -/
def mem2 {W : Nat} (a b : BitVec W) : Fin (fifoDepth 1) → BitVec W :=
  fun k => if (k : Nat) = 0 then a else b

/-- Index `0` of the generated memory. -/
def idx0 : Fin (fifoDepth 1) := ⟨0, by simp [fifoDepth]⟩

/-- Index `1` of the generated memory. -/
def idx1 : Fin (fifoDepth 1) := ⟨1, by simp [fifoDepth]⟩

/-! ## `W = 5` -/

/-- (1) A push-only step at `{head=0, tail=1, count=1, mem=[3,9]}` writes
`inData = 17` to `mem[1]`, advances `tail` to 0 (1-bit wrap) and raises the
occupancy to 2; `mem[0]` is untouched. -/
example :
    (gStep (W := 5)
        { head := 0, tail := 1, count := 1, mem := mem2 3 9 }
        true { inValid := true, inData := 17, outReady := false }).count = 2 := by
  simp [gStep, YosysFifoParam.step]

example :
    (gStep (W := 5)
        { head := 0, tail := 1, count := 1, mem := mem2 3 9 }
        true { inValid := true, inData := 17, outReady := false }).tail = 0 := by
  simp [gStep, YosysFifoParam.step]

example :
    (gStep (W := 5)
        { head := 0, tail := 1, count := 1, mem := mem2 3 9 }
        true { inValid := true, inData := 17, outReady := false }).mem idx1 = 17 := by
  simp [gStep, YosysFifoParam.step]
  rw [Function.update_apply]
  simp [idx1, fifoDepth]

example :
    (gStep (W := 5)
        { head := 0, tail := 1, count := 1, mem := mem2 3 9 }
        true { inValid := true, inData := 17, outReady := false }).mem idx0 = 3 := by
  simp [gStep, YosysFifoParam.step]
  rw [Function.update_apply]
  simp [idx0, mem2, fifoDepth]

/-- (2) The read mux follows `head`: with `head = 1` the output is the second
word `17`, not the first word `3`. -/
example :
    (gOut (W := 5)
        { head := 1, tail := 0, count := 2, mem := mem2 3 17 }).outData =
      some 17 := by
  simp [gOut, YosysFifoParam.out, mem2]

/-- (3) A pop-only step at `{head=0, tail=0, count=2, mem=[3,17]}` moves `head`
to 1, lowers the occupancy and does not write the memory. -/
example :
    (gStep (W := 5)
        { head := 0, tail := 0, count := 2, mem := mem2 3 17 }
        true { inValid := false, inData := 0, outReady := true }).head = 1 := by
  simp [gStep, YosysFifoParam.step]

example :
    (gStep (W := 5)
        { head := 0, tail := 0, count := 2, mem := mem2 3 17 }
        true { inValid := false, inData := 0, outReady := true }).mem idx1 = 17 := by
  simp [gStep, YosysFifoParam.step, idx1, mem2, fifoDepth]

/-- (4) `rst_n = false` clears the control and **holds** the memory: `mem[1]`
is still 9, not the `init` zero.  This is the reset convention (L8), not an
RTL fact. -/
example :
    (gStep (W := 5)
        { head := 1, tail := 0, count := 2, mem := mem2 3 9 }
        false { inValid := true, inData := 17, outReady := true }).mem idx1 = 9 := by
  simp [gStep, YosysFifoParam.step, idx1, mem2, fifoDepth]

example :
    gStep (W := 5)
        { head := 1, tail := 0, count := 2, mem := mem2 3 9 }
        false { inValid := true, inData := 17, outReady := true } =
      { head := 0, tail := 0, count := 0, mem := mem2 3 9 } := by
  simp [gStep, YosysFifoParam.step]

/-- (6) Full: `count = 2` deasserts `inReady` and asserts `outValid`. -/
example :
    gOut (W := 5) { head := 0, tail := 0, count := 2, mem := mem2 3 17 } =
      { outValid := true, outData := some 3, inReady := false } := by
  simp [gOut, YosysFifoParam.out, mem2]

/-! ## `W = 1` -/

/-- (5) `W = 1`, `{head=1, tail=1, count=1, mem=[1,0]}`: the read mux returns
the zero word at index 1 (`some 0`), so a model that always reads `mem[0]`
would return `some 1` here. -/
example :
    (gOut (W := 1)
        { head := 1, tail := 1, count := 1, mem := mem2 1 0 }).outData =
      some 0 := by
  simp [gOut, YosysFifoParam.out, mem2]

/-- (5) A pop-only step at the same state moves `head` from 1 to 0 and empties
the FIFO. -/
example :
    (gStep (W := 1)
        { head := 1, tail := 1, count := 1, mem := mem2 1 0 }
        true { inValid := false, inData := 0, outReady := true }).head = 0 := by
  simp [gStep, YosysFifoParam.step]

example :
    (gStep (W := 1)
        { head := 1, tail := 1, count := 1, mem := mem2 1 0 }
        true { inValid := false, inData := 0, outReady := true }).count = 0 := by
  simp [gStep, YosysFifoParam.step]

/-- (6) Empty: `count = 0` hides the payload (`none`) and asserts `inReady`. -/
example :
    gOut (W := 1) { head := 0, tail := 0, count := 0, mem := mem2 1 0 } =
      { outValid := false, outData := none, inReady := true } := by
  simp [gOut, YosysFifoParam.out]

/-- (7) A push-only step at `count = 1` writes `mem[1] = 1` at `W = 1`
(`tail = 1` addresses the second word). -/
example :
    (gStep (W := 1)
        { head := 0, tail := 1, count := 1, mem := mem2 0 0 }
        true { inValid := true, inData := 1, outReady := false }).mem idx1 = 1 := by
  simp [gStep, YosysFifoParam.step]
  rw [Function.update_apply]
  simp [idx1, fifoDepth]

/-- (7') The same step leaves `mem[0]` at 0, so the write went to `tail`, not
to word 0. -/
example :
    (gStep (W := 1)
        { head := 0, tail := 1, count := 1, mem := mem2 0 0 }
        true { inValid := true, inData := 1, outReady := false }).mem idx0 = 0 := by
  simp [gStep, YosysFifoParam.step]
  rw [Function.update_apply]
  simp [idx0, mem2, fifoDepth]

end YosysFifoParamAudit

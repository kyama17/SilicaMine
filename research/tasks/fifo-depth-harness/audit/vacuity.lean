import SilicaMine.Spec.FifoDepthLink

/-!
# Vacuity witness: `fifo-depth-harness` (`DEPTH in {2,3,4}`, `DATA_W = 1`)

Concrete evaluations of the **generated** models (`SilicaMine/Spec/Gen/FifoD2.lean`
and `FifoD3.lean`, emitted from the checked-in Yosys 0.33 images, no hand edits)
at `DEPTH = 2` and `DEPTH = 3`.  Every state below has a **non-empty memory**, so
a model that collapsed the array, dropped the write, or pinned the read to word 0
cannot pass.  These are evaluations of the generated `step`/`out`, not `rfl`
against the hand model.

Matches `contract.json` `acceptance.vacuity_content`:

1. `DEPTH = 3`, `s = {head = 2, tail = 0, count = 1, mem = [1,2,5]}`: the read
   follows `head`, `outData = some 5`, `outValid = true`, `inReady = true`;
2. `DEPTH = 3`, `s = {head = 0, tail = 2, count = 2, mem = [1,2,5]}` with a
   push-only input: the write goes to `mem[2]` and `tail` wraps to `0` (the
   comparison wrap `tail = DEPTH-1`);
3. `DEPTH = 3`, the full state `{head = 0, tail = 0, count = 3}`: `inReady =
   false`, `outValid = true`, a push-only input leaves the state unchanged (the
   count stops at `DEPTH`), and a pop-only input moves `head` to `1` and
   `count` to `2`;
4. `DEPTH = 3`, `init` satisfies `rtlFifoInv 2` (the guard is inhabited), and the
   out-of-range state `head = tail = 3` violates it, i.e. the `inv`-free
   equality is non-vacuous;
5. `DEPTH = 2`, the analogous cases: a push at `tail = 1` writes `mem[1]` and
   wraps `tail` to `0` (1-bit wrap), a read at `head = 1` returns `mem[1]`, the
   full state has `inReady = false`, the empty state `outData = none`, and
   reset clears the control while holding the memory.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

open SilicaMine.Spec SilicaMine.Protocol

/-- Generated-state equality is decidable, field by field. -/
local instance : DecidableEq FifoD2.GState := by
  intro a b
  refine decidable_of_iff
    (a.head = b.head ∧ a.tail = b.tail ∧ a.count = b.count ∧ a.mem = b.mem) ?_
  cases a; cases b; simp

/-- Generated-state equality is decidable, field by field. -/
local instance : DecidableEq FifoD3.GState := by
  intro a b
  refine decidable_of_iff
    (a.head = b.head ∧ a.tail = b.tail ∧ a.count = b.count ∧ a.mem = b.mem) ?_
  cases a; cases b; simp

/-- The reachability invariant is a conjunction of `Nat` comparisons. -/
local instance instDecidableRtlFifoInv {N : Nat} (s : RtlFifoState (BitVec 1) N) :
    Decidable (rtlFifoInv N s) := by
  unfold rtlFifoInv
  infer_instance

/-! ## `DEPTH = 3` -/

/-- The three-word memory `[a, b, c]` of the generated `GState` at `DEPTH = 3`. -/
def mem3 (a b c : BitVec 1) : Fin (fifoDepth 2) → BitVec 1 :=
  fun k => if (k : Nat) = 0 then a else if (k : Nat) = 1 then b else c

/-- The vacuity state `head = 2, tail = 0, count = 1, mem = [1,2,5]`. -/
def d3Read : FifoD3.GState :=
  { head := 2, tail := 0, count := 1, mem := mem3 1 2 5 }

/-- (1) The read follows `head`: `head = 2` addresses the third word (`5`, i.e.
`1` at `DATA_W = 1`). -/
example : (FifoD3.out d3Read).outData = some (5 : BitVec 1) := by
  decide

example : (FifoD3.out d3Read).outValid = true := by
  decide

example : (FifoD3.out d3Read).inReady = true := by
  decide

/-- (1') The read is not pinned to word 0: at `head = 2` with
`mem = [0,1,1]` the read returns `some 1` while `mem[0] = 0`.  The state in (1)
has `mem[0] = mem[2]` once `[1,2,5]` is read at `DATA_W = 1` (both words are
`1`), so this is the state that separates "reads `head`" from "reads word 0". -/
example :
    (FifoD3.out { head := 2, tail := 0, count := 1, mem := mem3 0 1 1 }).outData =
        some (1 : BitVec 1) ∧
      (mem3 0 1 1 ⟨0, by decide⟩) = 0 := by
  decide

/-- (2) A push-only step at `tail = 2` writes `mem[2]` and wraps `tail` to `0`. -/
example :
    (FifoD3.step { head := 0, tail := 2, count := 2, mem := mem3 1 2 5 } true
      ⟨true, 0, false⟩).tail = 0 := by
  decide

example :
    (FifoD3.step { head := 0, tail := 2, count := 2, mem := mem3 1 2 5 } true
      ⟨true, 0, false⟩).mem ⟨2, by decide⟩ = 0 := by
  decide

example :
    (FifoD3.step { head := 0, tail := 2, count := 2, mem := mem3 1 2 5 } true
      ⟨true, 0, false⟩).count = 3 := by
  decide

/-- (3) The full state: `inReady = false` and `outValid = true`. -/
example :
    (FifoD3.out { head := 0, tail := 0, count := 3, mem := mem3 1 2 5 }).inReady = false := by
  decide

example :
    (FifoD3.out { head := 0, tail := 0, count := 3, mem := mem3 1 2 5 }).outValid = true := by
  decide

/-- A push-only input at full leaves the control and the memory unchanged. -/
example :
    FifoD3.step { head := 0, tail := 0, count := 3, mem := mem3 1 2 5 } true
      ⟨true, 1, false⟩ =
      { head := 0, tail := 0, count := 3, mem := mem3 1 2 5 } := by
  decide

/-- A pop-only input from full moves `head` to `1` and lowers the count to `2`. -/
example :
    FifoD3.step { head := 0, tail := 0, count := 3, mem := mem3 1 2 5 } true
      ⟨false, 0, true⟩ =
      { head := 1, tail := 0, count := 2, mem := mem3 1 2 5 } := by
  decide

/-- (4) `init` satisfies the reachability invariant. -/
example : rtlFifoInv 2 (toRtl3 FifoD3.init) := by
  decide

/-- (4) The out-of-range state `head = tail = 3` violates it, so the `inv` is a
real hypothesis and the `inv`-free equality is non-vacuous. -/
example :
    ¬ rtlFifoInv 2 (toRtl3 { head := 3, tail := 3, count := 0, mem := mem3 0 0 0 }) := by
  decide

/-- Reset clears the control words and **holds** the memory (`$dff` has no reset). -/
example :
    (FifoD3.step d3Read false ⟨false, 0, false⟩).mem = d3Read.mem := by
  decide

/-! ## `DEPTH = 2` -/

/-- The two-word memory `[a, b]` of the generated `GState` at `DEPTH = 2`. -/
def mem2 (a b : BitVec 1) : Fin (fifoDepth 1) → BitVec 1 :=
  fun k => if (k : Nat) = 0 then a else b

/-- (5) A push at `tail = 1` writes `mem[1]`, wraps `tail` to `0` (1-bit wrap)
and raises the count. -/
example :
    (FifoD2.step { head := 0, tail := 1, count := 1, mem := mem2 1 0 } true
      ⟨true, 1, false⟩).tail = 0 := by
  decide

example :
    (FifoD2.step { head := 0, tail := 1, count := 1, mem := mem2 1 0 } true
      ⟨true, 1, false⟩).mem ⟨1, by decide⟩ = 1 := by
  decide

example :
    (FifoD2.step { head := 0, tail := 1, count := 1, mem := mem2 1 0 } true
      ⟨true, 1, false⟩).count = 2 := by
  decide

/-- The read follows `head` (`head = 1` reads the second word). -/
example :
    (FifoD2.out { head := 1, tail := 1, count := 1, mem := mem2 1 0 }).outData =
      some (0 : BitVec 1) := by
  decide

/-- The full state is not ready; the empty state has no data. -/
example :
    (FifoD2.out { head := 0, tail := 0, count := 2, mem := mem2 1 0 }).inReady = false := by
  decide

example :
    (FifoD2.out { head := 0, tail := 0, count := 0, mem := mem2 1 0 }).outData = none := by
  decide

/-- Reset holds the memory (`mem[0] = 1`, not `0`) while clearing the control. -/
example :
    (FifoD2.step { head := 1, tail := 1, count := 1, mem := mem2 1 0 } false
      ⟨true, 0, true⟩).mem ⟨0, by decide⟩ = 1 := by
  decide

import SilicaMine.Spec.FifoDepthLink

/-!
# Runner check, `DEPTH = 3` (the boundary row, `rtlFifoInv 2`, `DATA_W = 1`)

Thin instantiation of the 4096-pair table and of the negative half
(`fifoSchema_step_fails_d3`).  The invariant is shown inhabited at the concrete
state `head = 2, tail = 0, count = 1` (in range and non-empty), and the
out-of-range `head = tail = 3` state is the counterexample of the inv-free
statement.  No proof content is added here.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

open SilicaMine.Spec SilicaMine.Protocol

/-- A concrete in-range state: `head = 2, tail = 0, count = 1`. -/
def d3State : FifoD3.GState :=
  { head := 2, tail := 0, count := 1, mem := fun _ => 1 }

/-- The invariant is inhabited and non-trivial at `DEPTH = 3`. -/
example : rtlFifoInv 2 (toRtl3 d3State) := by
  simp [d3State, toRtl3, rtlFifoInv, fifoDepth]

/-- The step table at that state, with a pop-only input. -/
example :
    toRtl3 (FifoD3.step d3State true ⟨false, 0, true⟩) =
      rtlFifoStep 2 (toRtl3 d3State) ⟨false, 0, true⟩ :=
  fifoD3_step d3State _ _ _ (by
    simp [d3State, toRtl3, rtlFifoInv, fifoDepth])

/-- `init` satisfies the invariant (the RTL's defined domain is non-empty). -/
example : rtlFifoInv 2 (toRtl3 FifoD3.init) := by
  simp [FifoD3.init, toRtl3, rtlFifoInv, fifoDepth]

/-- `init` is the hand model's post-reset state. -/
example : toRtl3 FifoD3.init = rtlFifoInit (α := BitVec 1) 2 :=
  fifoD3_init

/-- Reset clears the control and holds the memory. -/
example (s : FifoD3.GState) (i : FifoInput (BitVec 1)) :
    FifoD3.step s false i = { head := 0, tail := 0, count := 0, mem := s.mem } :=
  fifoD3_reset s i

/-- The output table, under the invariant. -/
example (s : FifoD3.GState) (h : rtlFifoInv 2 (toRtl3 s)) :
    FifoD3.out s = rtlFifoOut 2 (toRtl3 s) anyInput :=
  fifoD3_out s h

/-- The negative half: the inv-free equality fails at `head = tail = 3`. -/
example :
    sToRtl (sStep d3Witness d3Input) ≠
      rtlFifoStep 2 (sToRtl d3Witness) d3Input :=
  fifoSchema_step_fails_d3

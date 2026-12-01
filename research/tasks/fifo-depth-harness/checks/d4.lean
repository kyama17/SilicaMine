import SilicaMine.Spec.FifoDepthLink

/-!
# Runner check, `DEPTH = 4` (the deepest inv-free row, `DATA_W = 1`)

Thin instantiation of the 16384-pair headline table.  The library proof is one
kernel `decide` over 2048 states and 8 inputs; this file only pins the statement
at concrete states (including the unreachable `count = 7` and the pointer wrap
`head = 3`), so a weakened hypothesis or a changed decode fails to elaborate.
No proof content is added here.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

open SilicaMine.Spec SilicaMine.Protocol

/-- The step table at the pointer wrap `head = tail = 3`, full. -/
example :
    toRtl4 (FifoD4.step { head := 3, tail := 3, count := 4, mem := fun _ => 1 } true
      ⟨true, 1, true⟩) =
    rtlFifoStep 3 (toRtl4 { head := 3, tail := 3, count := 4, mem := fun _ => 1 })
      ⟨true, 1, true⟩ :=
  fifoD4_step _ _ _ _

/-- The step table at the unreachable `count = 7` (still a generated state). -/
example :
    toRtl4 (FifoD4.step { head := 0, tail := 0, count := 7, mem := fun _ => 0 } true
      ⟨false, 0, true⟩) =
    rtlFifoStep 3 (toRtl4 { head := 0, tail := 0, count := 7, mem := fun _ => 0 })
      ⟨false, 0, true⟩ :=
  fifoD4_step _ _ _ _

/-- `init` is the hand model's post-reset state. -/
example : toRtl4 FifoD4.init = rtlFifoInit (α := BitVec 1) 3 :=
  fifoD4_init

/-- Reset clears the control and holds the memory. -/
example (s : FifoD4.GState) (i : FifoInput (BitVec 1)) :
    FifoD4.step s false i = { head := 0, tail := 0, count := 0, mem := s.mem } :=
  fifoD4_reset s i

/-- The output table, unconditional at `DEPTH = 4`. -/
example (s : FifoD4.GState) :
    FifoD4.out s = rtlFifoOut 3 (toRtl4 s) anyInput :=
  fifoD4_out s

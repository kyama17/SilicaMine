import SilicaMine.Spec.FifoDepthLink

/-!
# Runner check, `DEPTH = 2` (calibration row, `DATA_W = 1`)

This file is what the `fifo-depth-harness` CI job elaborates after the library
has been built.  It is deliberately thin: it imports
`SilicaMine/Spec/FifoDepthLink.lean` (where the 512-state-input check lives) and
instantiates each checked table at concrete states, so a broken statement, a
weakened hypothesis or a missing row is a hard elaboration failure rather than a
silent skip.

The table itself is `fifoD2_step` (512 pairs, no hypothesis), proved by `decide`
in the library.  This file contributes no proof content.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000

open SilicaMine.Spec SilicaMine.Protocol

/-- The step table at a full state (`count = 2 = DEPTH`) with a pop-only input. -/
example :
    toRtl2 (FifoD2.step { head := 1, tail := 1, count := 2, mem := fun _ => 1 } true
      ⟨false, 0, true⟩) =
    rtlFifoStep 1 (toRtl2 { head := 1, tail := 1, count := 2, mem := fun _ => 1 })
      ⟨false, 0, true⟩ :=
  fifoD2_step _ _ _ _

/-- The step table at an empty state with a push-only input. -/
example :
    toRtl2 (FifoD2.step { head := 0, tail := 1, count := 0, mem := fun _ => 0 } true
      ⟨true, 1, false⟩) =
    rtlFifoStep 1 (toRtl2 { head := 0, tail := 1, count := 0, mem := fun _ => 0 })
      ⟨true, 1, false⟩ :=
  fifoD2_step _ _ _ _

/-- `init` is the hand model's post-reset state. -/
example : toRtl2 FifoD2.init = rtlFifoInit (α := BitVec 1) 1 :=
  fifoD2_init

/-- Reset clears the control and holds the memory. -/
example (s : FifoD2.GState) (i : FifoInput (BitVec 1)) :
    FifoD2.step s false i = { head := 0, tail := 0, count := 0, mem := s.mem } :=
  fifoD2_reset s i

/-- The output table, unconditional at `DEPTH = 2`. -/
example (s : FifoD2.GState) :
    FifoD2.out s = rtlFifoOut 1 (toRtl2 s) anyInput :=
  fifoD2_out s

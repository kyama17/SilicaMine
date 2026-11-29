/-
MUTANT (must be rejected): the combinational `out_data` returns
`some (mem head_q)` even when the FIFO is empty, instead of gating on
`out_valid` and returning `none`.

Refuting values: the post-reset state (`count = 0`, `head = 0`) with
`mem 0 = false`.  `fifoOut` gives `outData = none` (the abstract queue is `[]`),
while the mutant gives `outData = some false`, so `rtlFifo_out_eq` fails at the
init state.  (`out_valid = 0` makes `mem[head_q]` a don't-care in the RTL; the
gating is part of the specification.)
-/
import SilicaMine.Spec.RtlSyncFifo

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- Ungated output: `out_data = mem head` even when empty. -/
def badOut (N : Nat) (s : RtlFifoState Bool N) (_i : FifoInput Bool) : FifoOutput Bool where
  outValid := decide (0 < s.count)
  outData := some (s.mem ⟨s.head % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩)
  inReady := decide (s.count < fifoDepth N)

/-- The mutant claims `rtlFifo_out_eq` at the init state; `decide` refutes it
because the abstract `outData` is `none` and the mutant value is `some false`. -/
theorem mutant_empty_read :
    (badOut 2 (rtlFifoInit (α := Bool) 2)
        { inValid := false, inData := false, outReady := false }).outData =
      (fifoOut 2 (rtlFifoAbs 2 (rtlFifoInit (α := Bool) 2))).outData := by
  decide

end SilicaMine.Spec

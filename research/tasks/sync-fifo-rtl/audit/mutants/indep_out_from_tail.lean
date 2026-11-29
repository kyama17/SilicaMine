/-
MUTANT (must be rejected, reviewer-authored from `contract.json` alone):
`out_data` reads `mem[tail_q]` instead of `mem[head_q]`.  The contract says the
combinational output is `out_data = mem[head_q]`, and the abstraction emits the
queue from `head`; reading the write pointer is a plausible pointer-confusion
misreading (the RTL comment calls `head_q` the pop pointer and `tail_q` the
push pointer).

Refuting state: `N = 2` (`D = 3`), `head = 1`, `tail = 0`, `count = 2`
(invariant: `tail = (head + count) % D = (1 + 2) % 3 = 0`), `mem k = (k = 0)`.
The true output data is `mem[head] = mem 1 = false` (`fifoOut`'s `outData =
some (mem 1)`), the mutant output is `mem[tail] = mem 0 = true`, so
`rtlFifo_out_eq` is false at this invariant state.  Both `out_valid`s agree, so
the refutation isolates the data path, not the empty-FIFO gate.
-/
import SilicaMine.Spec.RtlSyncFifo

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- Outputs with `outData` read from the tail cell. -/
def badOut (N : Nat) (s : RtlFifoState Bool N) (_i : FifoInput Bool) : FifoOutput Bool where
  outValid := decide (0 < s.count)
  outData :=
    if 0 < s.count then
      some (s.mem ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩)
    else none
  inReady := decide (s.count < fifoDepth N)

/-- The mutant claims `rtlFifo_out_eq` with the tail cell as `outData`;
`decide` refutes it (`some true` versus `some false`). -/
theorem indep_out_from_tail :
    (badOut 2 { head := 1, tail := 0, count := 2, mem := fun k => k.val == 0 }
        { inValid := false, inData := false, outReady := true }).outData =
      (fifoOut 2 (rtlFifoAbs 2
        { head := 1, tail := 0, count := 2, mem := fun k => k.val == 0 })).outData := by
  decide

end SilicaMine.Spec

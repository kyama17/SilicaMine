/-
MUTANT (must be rejected): the pointer wrap is the truncating model
`(p + 1) % 2 ^ PTR_W` with `PTR_W = max 1 ($clog2 DEPTH)` instead of the RTL
comparison wrap `(p == DEPTH-1) ? 0 : p+1`.

The reference RTL does **not** truncate.  Refuting values: `N = 2` (`D = 3`),
`head = 2`, `tail = 1`, `count = 2` is invariant
(`tail = (head + count) % D = (2 + 2) % 3 = 1`); a pop at the full head
(`out_ready = 1`) gives the mutant head `(2 + 1) % 2 ^ max 1 (clog 2 3) = 3`,
so `head < D` fails and `rtlFifo_inv_step` is false for the mutant.
-/
import SilicaMine.Spec.RtlSyncFifo

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- Truncating pointer wrap: `(p + 1) mod 2^PTR_W`. -/
def badWrap (N p : Nat) : Nat :=
  (p + 1) % 2 ^ max 1 (Nat.clog 2 (fifoDepth N))

/-- `rtlFifoStep` with the truncating wrap. -/
def badStep (N : Nat) (s : RtlFifoState Bool N) (i : FifoInput Bool) :
    RtlFifoState Bool N :=
  let push := rtlFifoPush N s i
  let pop := rtlFifoPop N s i
  { head := if pop then badWrap N s.head else s.head
    tail := if push then badWrap N s.tail else s.tail
    count := if push then (if pop then s.count else s.count + 1)
             else (if pop then s.count - 1 else s.count)
    mem := if push then
        Function.update s.mem ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩ i.inData
      else s.mem }

/-- The mutant claims `rtlFifo_inv_step`; `decide` refutes it because the head
after the pop is `3`, outside `[0:D) = [0:3)`. -/
theorem mutant_wrap :
    rtlFifoInv 2 (badStep 2
      { head := 2, tail := 1, count := 2, mem := fun _ => false }
      { inValid := false, inData := false, outReady := true }) := by
  unfold rtlFifoInv
  decide

end SilicaMine.Spec

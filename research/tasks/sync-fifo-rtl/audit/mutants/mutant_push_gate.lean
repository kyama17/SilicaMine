/-
MUTANT (must be rejected): `in_ready` (the capacity gate) uses `count <= DEPTH`
instead of `count < DEPTH`, so the buffer accepts a beat while full.

Refuting values: `N = 1` (`D = 2`), the full state `head = 0`, `tail = 0`,
`count = 2`, `in_valid = 1`, `out_ready = 0`.  The mutant pushes a third beat:
`count' = 3` and the mutant abstraction has length `3`, while
`fifoStep 1 [false, false] i` does not push (abstract `inReady = decide (2 < 2)
= false`) and stays `[false, false]`.  The mutant abstraction is
`[true, false, true] = [in_data, false, in_data]`, so `rtlFifo_one_step` fails.
-/
import SilicaMine.Spec.RtlSyncFifo

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- Capacity gate with `<=` instead of `<`. -/
def badPush (N : Nat) (s : RtlFifoState Bool N) (i : FifoInput Bool) : Bool :=
  i.inValid && decide (s.count ≤ fifoDepth N)

/-- `rtlFifoStep` with the wrong capacity gate. -/
def badStep (N : Nat) (s : RtlFifoState Bool N) (i : FifoInput Bool) :
    RtlFifoState Bool N :=
  let push := badPush N s i
  let pop := rtlFifoPop N s i
  { head := if pop then rtlFifoWrap N s.head else s.head
    tail := if push then rtlFifoWrap N s.tail else s.tail
    count := if push then (if pop then s.count else s.count + 1)
             else (if pop then s.count - 1 else s.count)
    mem := if push then
        Function.update s.mem ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩ i.inData
      else s.mem }

/-- The mutant claims `rtlFifo_one_step` at the full state; `decide` refutes the
queue equality (mutant length `3` versus abstract length `2`). -/
theorem mutant_push_gate :
    rtlFifoAbs 1 (badStep 1
      { head := 0, tail := 0, count := 2, mem := fun _ => false }
      { inValid := true, inData := true, outReady := false }) =
      fifoStep 1 (rtlFifoAbs 1
        { head := 0, tail := 0, count := 2, mem := fun _ => false })
        { inValid := true, inData := true, outReady := false } := by
  decide

end SilicaMine.Spec

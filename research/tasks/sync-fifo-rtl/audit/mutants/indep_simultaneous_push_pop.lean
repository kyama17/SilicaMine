/-
MUTANT (must be rejected, reviewer-authored from `contract.json` alone):
the occupancy update misreads the RTL `unique case ({push, pop})` as a
push-priority `if`, so a simultaneous push and pop increments `count`.

The contract says the count is "incremented on push-only, decremented on
pop-only and held on simultaneous push+pop or idle".

Refuting state: `N = 2` (`D = 3`), `head = 0`, `tail = 2`, `count = 2`
(invariant: `tail = (head + count) % D = (0 + 2) % 3 = 2`), `mem k = (k = 1)`,
input `in_valid = 1`, `in_data = 1`, `out_ready = 1` (a beat leaves and one
enters).  The true transition pops `mem 0`, pushes `in_data` at `tail = 2`, and
keeps `count = 2`; the mutant increments to `count = 3`.  Its abstraction is
`[mem 1, mem 2, mem 0] = [true, true, false]` (length `3`) while
`fifoStep 2 [true, true] i` stays `[true, true]` (length `2`), so the
mutant `rtlFifo_one_step` is false.
-/
import SilicaMine.Spec.RtlSyncFifo

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- `rtlFifoStep` with a push-priority count update. -/
def badStep (N : Nat) (s : RtlFifoState Bool N) (i : FifoInput Bool) :
    RtlFifoState Bool N :=
  let push := rtlFifoPush N s i
  let pop := rtlFifoPop N s i
  { head := if pop then rtlFifoWrap N s.head else s.head
    tail := if push then rtlFifoWrap N s.tail else s.tail
    count := if push then s.count + 1
             else (if pop then s.count - 1 else s.count)
    mem := if push then
        Function.update s.mem ⟨s.tail % fifoDepth N, Nat.mod_lt _ (fifoDepth_pos N)⟩ i.inData
      else s.mem }

/-- The mutant claims the one-step queue equality at a simultaneous push+pop;
`decide` refutes it (mutant length `3` versus abstract length `2`). -/
theorem indep_simultaneous_push_pop :
    rtlFifoAbs 2 (badStep 2
      { head := 0, tail := 2, count := 2, mem := fun k => k.val == 1 }
      { inValid := true, inData := true, outReady := true }) =
      fifoStep 2 (rtlFifoAbs 2
        { head := 0, tail := 2, count := 2, mem := fun k => k.val == 1 })
        { inValid := true, inData := true, outReady := true } := by
  decide

end SilicaMine.Spec

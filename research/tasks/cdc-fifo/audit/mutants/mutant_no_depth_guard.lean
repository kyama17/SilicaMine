/-
MUTANT (must be rejected): the claim that the writer may push without the
occupancy guard and still respect the depth.

The mutant step drops the `pushed.length - pops.length < depth` test.  Two
consecutive writer ticks at depth 1 then store two values, so the claimed
occupancy bound is false.
-/
import SilicaMine.Protocol.CdcFifo

namespace SilicaMine.Protocol

/-- Writer step without the depth guard. -/
def unguardedPush (inp : Nat → Nat) (s : CdcState Nat) : CdcState Nat :=
  { s with pushed := s.pushed ++ [inp s.pushed.length] }

theorem mutant_no_depth_guard :
    (unguardedPush (fun k => k) (unguardedPush (fun k => k) ⟨[], []⟩)).pushed.length
      ≤ 1 := by
  decide

end SilicaMine.Protocol

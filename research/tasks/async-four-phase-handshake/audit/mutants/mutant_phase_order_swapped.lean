/-
MUTANT (must be rejected): `HsPhaseMut` swaps the acknowledged phase 2 and
ack-pending-lowering phase 3 labels (mapping `(true,true)` to 3 instead of 2).
The contract's `hs_step_phase` requires `capture` to take phase 1→2; under the
mutated phase map it maps 1→3, breaking `HsPhaseStep`.  Killed by
`hs_step_phase` and the headline phase clause.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.AsyncHandshake

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Mutants

open SilicaMine.Protocol.AsyncHandshake

/-- Mutant phase map: swaps labels 2 and 3. -/
def HsPhaseMut (s : HsState) : Nat :=
  if s.req = true then
    (if s.ack = true then 3 else 1)
  else
    (if s.ack = true then 2 else 0)

/-- The kill: `capture` from phase 1 must land in phase 2 by the contract's
`HsPhaseStep`; the swapped map lands in phase 3, so the correspondence fails. -/
theorem mutant_phase_order_swapped :
    HsPhaseStep HsEvent.capture
      (HsPhaseMut { req := true, ack := false, data := false, rxData := false })
      (HsPhaseMut { req := true, ack := true, data := false, rxData := false }) := by
  simp [HsPhaseStep, HsPhaseMut]

end SilicaMine.Protocol.AsyncHandshake.Mutants

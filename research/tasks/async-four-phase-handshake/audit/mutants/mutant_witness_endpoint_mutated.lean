/-
MUTANT (must be rejected): the concrete `ack = true` endpoint witness is
mutated to endpoint `(true, true, true, false)` with `rxData = false`,
contradicting `hs_ack_endpoint_witness`
(`[setData true, raiseReq, capture] → (true, true, true, true)`) and the capture
safety invariant.  Killed by `hs_ack_endpoint_witness` and
`hs_complete_transaction_witness`.

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.AsyncHandshake

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Mutants

open SilicaMine.Protocol.AsyncHandshake

/-- The kill: the frozen 3-event endpoint trace reaches `(true,true,true,true)`,
not the mutated endpoint with `rxData = false`; reusing the contract trace
proof fails with a target type mismatch. -/
theorem mutant_witness_endpoint_mutated :
    HsTrace hsInit
      [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture]
      { req := true, ack := true, data := true, rxData := false } := by
  exact hs_ack_endpoint_witness.1

end SilicaMine.Protocol.AsyncHandshake.Mutants

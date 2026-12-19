/-
INDEPENDENT MUTANT (must be rejected), authored at Stage 4 from contract
semantics only: `xbarOutMut` decodes `mresp i := s.resp && decide (i = s.respOwner + 1)`
instead of routing to `respOwner`.  Then, whenever a response is presented,
it is routed to the wrong master (the successor index) and not to the recorded
`respOwner`.

Contract `nl_spec` / `xbar_response_exactly_one` requires that `resp = true`
routes to the unique in-range `owner i = respOwner` with `mresp i = true`
and every `j ≠ i` having `mresp j = false`.  At the concrete `N = 2` witness
response cycle 3 (`resp = true`, `respOwner = 0`), the contract requires
`mresp 0 = true`; the mutant gives `mresp 0 = false` (and `mresp 1 = true`).

`lake env lean` must exit non-zero; the audit counts this file as killed.
-/
import SilicaMine.Protocol.Axi4LiteCrossbar

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbar.IndepMutants

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar

private def xbarOutMut (s : XbarState) : XbarOutput :=
  { mresp := fun i => s.resp && decide (i = s.respOwner + 1) }

/-- Contract kill: the witness response at cycle 3 must be routed to
`respOwner = 0`; the mutant routes it to index 1 only. -/
theorem indep_xbarOut_routes_neighbor_not_respOwner :
    (xbarOutMut (xbarRun 2 xbar_witness_input 3)).mresp 0 = true := by
  decide

end SilicaMine.Protocol.Axi4LiteCrossbar.IndepMutants

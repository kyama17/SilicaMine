/-
MUTANT (must be rejected): the one-stage map is claimed to meet the
specification with latency zero.

`mapApprox` is a Moore machine, so at cycle 0 it outputs `f init + e` while the
specification is `f (inp 0)`.  With `init = 0`, `f = id`, `e = 1/4`, and the
constant stream 1, the gap is 3/4 > 1/4.  Dropping the latency shift is
unsound.
-/
import SilicaMine.Core.LatencyRefinement

set_option autoImplicit false

namespace SilicaMine.Core

theorem mutant_zero_latency :
    LatencyRefines id (1 / 4) 0 (mapApprox id (1 / 4) 0)
      (fun inp t => inp t) := by
  intro inp t
  norm_num [mapApprox, SeqCircuit.eval, SeqCircuit.run]

end SilicaMine.Core

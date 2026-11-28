/-
MUTANT (must be rejected): a `k + 1`-stage pipeline is claimed to have
latency `k`.

For `k = 2` (three stages), `f = id`, `e = 0`, constant stream 1, the output
at cycle 2 is the input from cycle -1, i.e. the initial register, not the
cycle-0 input.  The claimed latency is one cycle short.
-/
import SilicaMine.Core.LatencyRefinement

set_option autoImplicit false

namespace SilicaMine.Core

theorem mutant_latency_k :
    LatencyRefines id 0 2 (pipeApprox 2 id (fun _ => 0) 0)
      (fun inp t => (id^[3]) (inp t)) := by
  intro inp t
  norm_num [pipeApprox, mapApprox, SeqCircuit.seq, SeqCircuit.eval,
    SeqCircuit.run, SeqCircuit.run_succ]

end SilicaMine.Core

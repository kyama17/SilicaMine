/-
MUTANT (must be rejected): the pipeline error is claimed to be the first
stage's error alone, independent of the number of stages.

For `k = 1` (two stages), `f = id`, `e = 1/4`, constant stream 0, the output
at cycle 2 is `1/2`, so the error is `1/2 > 1/4`.  Errors accumulate with the
stage count.
-/
import SilicaMine.Core.LatencyRefinement

set_option autoImplicit false

namespace SilicaMine.Core

theorem mutant_first_stage_only :
    LatencyRefines id (1 / 4) 2 (pipeApprox 1 id (fun _ => 1 / 4) 0)
      (fun inp t => inp t) := by
  intro inp t
  norm_num [pipeApprox, mapApprox, SeqCircuit.seq, SeqCircuit.eval,
    SeqCircuit.run, SeqCircuit.run_succ]

end SilicaMine.Core

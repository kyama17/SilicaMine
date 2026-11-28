import SilicaMine.Core.LatencyRefinement

set_option autoImplicit false

/-!
# Vacuity witnesses for `latency-refinement`

The relation, the register rule, the serial rule and the pipeline theorem must
have concrete, non-trivial instances.  The last example is a negative control:
with the latency index dropped the one-stage bound is false, so the shift is
doing real work.
-/

namespace SilicaMine.Core

open scoped BigOperators

/-- The one-stage approximation is non-vacuous at `f = id`, `e = 1/4`. -/
example : LatencyRefines id (1 / 4) 1 (mapApprox id (1 / 4) 0)
    (fun inp t => inp t) :=
  mapApprox_latency id (1 / 4) 0 (by norm_num)

/-- The concrete per-stage budget sums to `3/4` for three stages. -/
example : (∑ _i ∈ Finset.range 3, (1 / 4 : ℝ)) = 3 / 4 := by
  norm_num [Finset.sum_range_succ]

/-- A three-cycle delay line with `1/4` error per stage has error `3/4`. -/
example : LatencyRefines id (∑ _i ∈ Finset.range 3, (1 / 4 : ℝ)) 3
    (pipeApprox 2 id (fun _ => 1 / 4) 0) (fun inp t => inp t) :=
  pipeApprox_latency 2 id (fun _ => 1 / 4) 0 (by intro a b; simp) (by intro _; norm_num)

/-- The halving pipeline satisfies the Lipschitz hypothesis, so the theorem
applies to a non-identity stage. -/
example : LatencyRefines id (∑ _i ∈ Finset.range 3, (1 / 4 : ℝ)) 3
    (pipeApprox 2 (fun x => x / 2) (fun _ => 1 / 4) 0)
    (fun inp t => ((fun x => x / 2)^[3]) (inp t)) := by
  refine pipeApprox_latency 2 (fun x => x / 2) (fun _ => 1 / 4) 0 ?_ ?_
  · intro a b
    rw [← sub_div, abs_div]
    norm_num
  · intro _
    norm_num

/-- Inserting a register after a stage costs one cycle and no error. -/
example : LatencyRefines id (1 / 4) 2
    ((mapApprox id (1 / 4) 0).seq (register 0)) (fun inp t => inp t) :=
  latencyRefines_register id (mapApprox_latency id (1 / 4) 0 (by norm_num)) 0

/-- Concrete register behaviour: the value read at cycle `t + 1` is the input
at cycle `t`. -/
example : (register (7 : ℝ)).eval (fun t => (t : ℝ)) 3 = 2 := by
  norm_num [register, SeqCircuit.eval, SeqCircuit.run, SeqCircuit.run_succ]

/-- Negative control: the one-stage map does **not** meet the specification
with latency zero.  Dropping the shift is unsound, so `LatencyRefines` is not
a vacuous restatement of `ApproxRefines`. -/
example : ¬ LatencyRefines id (1 / 4) 0 (mapApprox id (1 / 4) 0)
    (fun inp t => inp t) := by
  intro h
  have h0 := h (fun _ => 1) 0
  norm_num [mapApprox, SeqCircuit.eval, SeqCircuit.run] at h0

end SilicaMine.Core

import SilicaMine.Core.LatencyRefinement

set_option autoImplicit false

/-!
# Deadline-indexed cost refinement

`LatencyRefines` relates a circuit to a *stream specification* at a fixed shift
`l`: the implementation's cycle `t + l` is compared with the specification's
cycle `t`.  That form cannot price a transaction whose completion time depends on
the input (e.g. an AXI4-Lite write whose W beat trails the AW beat by `c`
cycles): the shift is a constant of the relation, not a function of the stream.

This file adds the deadline-indexed alternative `CostRefines`.  An event
predicate `evt` selects the cycles at which a transaction is issued; from such a
cycle `t` the implementation must exhibit the abstract post-condition `goal inp t`
at some cycle `t + k` with `k ≤ D`.  The witness `k` may depend on the stream and
on `t`, so variable and stall-dependent costs are expressible, while the bound
`D` is still a single certified number (the WCET of the transaction class).

The companions show the relation is well behaved:

* `costRefines_mono`: a larger deadline is still a bound;
* `costRefines_of_latencyRefines`: the constant-shift form embeds at `D = l`.

The converse of the embedding fails on the AXI4-Lite write channel
(`SilicaMine.Spec.axi_write_no_const_latency`), so the deadline form is strictly
more expressive than the shift form on an RTL-corresponded transition system.
-/

namespace SilicaMine.Core

/-- **Deadline-indexed cost refinement.**  For every cycle `t` at which the
input stream issues a transaction (`evt`), the implementation's observation at
some cycle `t + k` with `k ≤ D` equals the abstract transaction's observation
`goal inp t`.  Unlike `LatencyRefines` there is no fixed shift and no
cycle-indexed specification: the deadline `D` bounds the cost, the witness `k`
may depend on the stream and the cycle. -/
def CostRefines {S I O : Type} (obs : O → ℝ) (D : Nat) (C : SeqCircuit S I O)
    (evt : (Nat → I) → Nat → Prop) (goal : (Nat → I) → Nat → ℝ) : Prop :=
  ∀ (inp : Nat → I) (t : Nat), evt inp t →
    ∃ k, k ≤ D ∧ obs (C.eval inp (t + k)) = goal inp t

/-- A larger deadline is still a valid bound. -/
theorem costRefines_mono {S I O : Type} (obs : O → ℝ) {D D' : Nat}
    {C : SeqCircuit S I O} {evt : (Nat → I) → Nat → Prop}
    {goal : (Nat → I) → Nat → ℝ} (h : CostRefines obs D C evt goal) (hD : D ≤ D') :
    CostRefines obs D' C evt goal :=
  fun inp t he => by
    obtain ⟨k, hk, hobs⟩ := h inp t he
    exact ⟨k, le_trans hk hD, hobs⟩

/-- **Embedding.**  A constant-shift refinement with zero error is a
deadline refinement with `D = l`.  The converse fails on the AXI4-Lite write
channel (`SilicaMine.Spec.axi_write_no_const_latency`), which is why the
deadline form is needed rather than merely convenient. -/
theorem costRefines_of_latencyRefines {S I O : Type} (obs : O → ℝ) {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs 0 l C F) :
    CostRefines obs l C (fun _ _ => True) (fun inp t => obs (F inp t)) :=
  fun inp t _ => ⟨l, le_rfl, by
    have h' : |obs (C.eval inp (t + l)) - obs (F inp t)| = 0 :=
      le_antisymm (h inp t) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp h')⟩

end SilicaMine.Core

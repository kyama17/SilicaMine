import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import SilicaMine.Core.ApproxRefinement

set_option autoImplicit false

/-!
# Latency-indexed approximate refinement

`ApproxRefines` compares two synchronous circuits at the *same* cycle.  A
registered implementation, however, observes its input only after a pipeline
delay, and a Moore machine cannot implement a cycle-`t` combinational
specification at cycle `t`.  This file adds the missing time index.

The relation `LatencyRefines obs ε l C F` says that the observation of the
circuit `C` at cycle `t + l` is within `ε` of the *stream specification* `F`
at cycle `t`, for every input stream and every cycle.

The main results are

* `latencyRefines_weaken`, which composes an error budget with a pointwise
  approximation of the specification;
* `latencyRefines_register`, which shows that inserting a register costs one
  cycle of latency and no error;
* `latencyRefines_seq`, the serial rule: errors add with the Lipschitz
  constant of the second stage, latencies add;
* `pipeApprox_latency`, a `k`-stage pipeline of 1-Lipschitz stages with
  per-stage error `e i` has latency `k + 1` and error `∑ i ≤ k, e i`.

Throughput is *not* an index here.  `SeqCircuit` accepts one input per cycle by
construction, so every circuit in this model is fully pipelined with initiation
interval one.  Stall- and backpressure-induced throughput loss is handled by
the valid/ready theory in `SilicaMine.Protocol`.
-/

namespace SilicaMine.Core

open scoped BigOperators

/-- A stream specification maps an input stream to the output stream it should
produce, cycle by cycle. -/
abbrev StreamSpec (I O : Type) := (Nat → I) → Nat → O

/-- `LatencyRefines obs ε l C F` says that the observation of `C` at cycle
`t + l` is within `ε` of the stream specification `F` at cycle `t`.

The shift by `l` is what makes the relation usable for registered designs: a
Moore machine observes its state at cycle `t`, so its output necessarily lags a
combinational specification by at least one cycle. -/
def LatencyRefines {S I O : Type} (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop :=
  ∀ (inp : Nat → I) (t : Nat),
    |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε

/-! ## Weakening and specification approximation -/

/-- A larger error budget is still a valid bound. -/
theorem latencyRefines_mono {S I O : Type} (obs : O → ℝ) {ε ε' : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs ε l C F) (hε : ε ≤ ε') :
    LatencyRefines obs ε' l C F := by
  intro inp t
  exact le_trans (h inp t) hε

/-- If the implementation meets `F` with budget `ε` and `F` is pointwise
within `δ` of `G`, then the implementation meets `G` with budget `ε + δ`.
This is the specification-side companion of the serial rule. -/
theorem latencyRefines_weaken {S I O : Type} (obs : O → ℝ)
    {ε δ : ℝ} {l : Nat} {C : SeqCircuit S I O} {F G : StreamSpec I O}
    (h : LatencyRefines obs ε l C F)
    (hFG : ∀ (inp : Nat → I) (t : Nat), |obs (F inp t) - obs (G inp t)| ≤ δ) :
    LatencyRefines obs (ε + δ) l C G := by
  intro inp t
  have h1 : |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε := h inp t
  have h2 : |obs (F inp t) - obs (G inp t)| ≤ δ := hFG inp t
  calc
    |obs (C.eval inp (t + l)) - obs (G inp t)|
        = |(obs (C.eval inp (t + l)) - obs (F inp t)) +
            (obs (F inp t) - obs (G inp t))| := by ring_nf
    _ ≤ |obs (C.eval inp (t + l)) - obs (F inp t)| +
          |obs (F inp t) - obs (G inp t)| := abs_add_le _ _
    _ ≤ ε + δ := add_le_add h1 h2

/-! ## Register insertion -/

/-- A one-cycle register: the value observed at cycle `t + 1` is the input at
cycle `t`.  The `init` field fixes the (unobserved) value at cycle `0`. -/
def register {α : Type} (init : α) : SeqCircuit α α α where
  init := init
  next _ i := i
  out s := s

@[simp]
theorem register_eval_zero {α : Type} (init : α) (inp : Nat → α) :
    (register init).eval inp 0 = init := rfl

@[simp]
theorem register_eval_succ {α : Type} (init : α) (inp : Nat → α) (t : Nat) :
    (register init).eval inp (t + 1) = inp t := rfl

/-- Inserting a register after a circuit costs one cycle of latency and leaves
the error budget unchanged. -/
theorem latencyRefines_register {S I O : Type} (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs ε l C F) (init : O) :
    LatencyRefines obs ε (l + 1) (C.seq (register init)) F := by
  intro inp t
  have harith : t + (l + 1) = (t + l) + 1 := by omega
  rw [harith, SeqCircuit.seq_eval, register_eval_succ]
  exact h inp t

/-! ## Serial composition -/

/-- Serial composition of latency-indexed refinements.

If `C₁` meets the mid-stream specification `F₁` with budget `ε₁` and latency
`l₁`, and `C₂` computes `f₂` up to `ε₂` with latency `l₂`, and `f₂` is
`L`-Lipschitz on the observations, then `C₁.seq C₂` meets `f₂ ∘ F₁` with
budget `L * ε₁ + ε₂` and latency `l₁ + l₂`. -/
theorem latencyRefines_seq {S₁ S₂ I M O : Type}
    (C₁ : SeqCircuit S₁ I M) (F₁ : StreamSpec I M)
    (C₂ : SeqCircuit S₂ M O) (f₂ : M → O)
    (obsM : M → ℝ) (obsO : O → ℝ) (ε₁ ε₂ L : ℝ) (l₁ l₂ : Nat)
    (h₁ : LatencyRefines obsM ε₁ l₁ C₁ F₁)
    (h₂ : LatencyRefines obsO ε₂ l₂ C₂ (fun u t => f₂ (u t)))
    (hL : 0 ≤ L)
    (hlip : ∀ a b, |obsO (f₂ a) - obsO (f₂ b)| ≤ L * |obsM a - obsM b|) :
    LatencyRefines obsO (L * ε₁ + ε₂) (l₁ + l₂) (C₁.seq C₂)
      (fun inp t => f₂ (F₁ inp t)) := by
  intro inp t
  rw [SeqCircuit.seq_eval]
  let u : Nat → M := fun j => C₁.eval inp j
  have h₂' : |obsO (C₂.eval u (t + l₁ + l₂)) - obsO (f₂ (u (t + l₁)))| ≤ ε₂ :=
    h₂ u (t + l₁)
  have h₁' : |obsM (u (t + l₁)) - obsM (F₁ inp t)| ≤ ε₁ := h₁ inp t
  have hlip' : |obsO (f₂ (u (t + l₁))) - obsO (f₂ (F₁ inp t))|
      ≤ L * |obsM (u (t + l₁)) - obsM (F₁ inp t)| := hlip _ _
  have hcross : |obsO (f₂ (u (t + l₁))) - obsO (f₂ (F₁ inp t))| ≤ L * ε₁ :=
    le_trans hlip' (mul_le_mul_of_nonneg_left h₁' hL)
  have htri : |obsO (C₂.eval u (t + l₁ + l₂)) - obsO (f₂ (F₁ inp t))|
      ≤ |obsO (C₂.eval u (t + l₁ + l₂)) - obsO (f₂ (u (t + l₁)))| +
        |obsO (f₂ (u (t + l₁))) - obsO (f₂ (F₁ inp t))| := by
    rw [show obsO (C₂.eval u (t + l₁ + l₂)) - obsO (f₂ (F₁ inp t)) =
      (obsO (C₂.eval u (t + l₁ + l₂)) - obsO (f₂ (u (t + l₁)))) +
        (obsO (f₂ (u (t + l₁))) - obsO (f₂ (F₁ inp t))) by ring]
    exact abs_add_le _ _
  have harith : t + (l₁ + l₂) = t + l₁ + l₂ := by omega
  rw [harith]
  linarith

/-! ## A one-stage approximation -/

/-- A stage that outputs `f` of the previous input, plus a bounded error `e`.
It has latency one. -/
def mapApprox (f : ℝ → ℝ) (e init : ℝ) : SeqCircuit ℝ ℝ ℝ where
  init := init
  next _ i := i
  out s := f s + e

/-- The one-stage approximation meets `f` with latency one and error `e`. -/
theorem mapApprox_latency (f : ℝ → ℝ) (e init : ℝ) (he : 0 ≤ e) :
    LatencyRefines id e 1 (mapApprox f e init) (fun inp t => f (inp t)) := by
  intro inp t
  have h : (mapApprox f e init).eval inp (t + 1) = f (inp t) + e := rfl
  rw [h]
  change |f (inp t) + e - f (inp t)| ≤ e
  rw [show f (inp t) + e - f (inp t) = e by ring, abs_of_nonneg he]

/-! ## Pipeline instance -/

/-- State of a `k`-stage pipeline: nested pairs of stage registers. -/
abbrev PipeState : Nat → Type
  | 0 => ℝ
  | k + 1 => PipeState k × ℝ

/-- A `k + 1`-stage pipeline of `mapApprox` stages with per-stage errors
`e 0, …, e k`.  Stage `i` stores the value produced by stage `i - 1`; the
head is fed by the input stream, and the output of stage `i` is read from its
register. -/
def pipeApprox : (k : Nat) → (ℝ → ℝ) → (Nat → ℝ) → ℝ →
    SeqCircuit (PipeState k) ℝ ℝ
  | 0, f, e, init => mapApprox f (e 0) init
  | k + 1, f, e, init =>
      (pipeApprox k f e init).seq (mapApprox f (e (k + 1)) init)

/-- A `k + 1`-stage pipeline of 1-Lipschitz stages with nonnegative per-stage
errors has latency `k + 1` and error at most the sum of the per-stage errors.

This is the latency-indexed analogue of the serial rule applied `k` times: the
`t`-th output is `f` iterated `k + 1` times over the input at cycle `t`, and
each stage contributes at most `e i`. -/
theorem pipeApprox_latency (k : Nat) (f : ℝ → ℝ) (e : Nat → ℝ) (init : ℝ)
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (he : ∀ i, 0 ≤ e i) :
    LatencyRefines id (∑ i ∈ Finset.range (k + 1), e i) (k + 1)
      (pipeApprox k f e init) (fun inp t => (f^[k + 1]) (inp t)) := by
  induction k with
  | zero =>
      rw [Finset.sum_range_one]
      exact mapApprox_latency f (e 0) init (he 0)
  | succ k ih =>
      have hstep := latencyRefines_seq
        (pipeApprox k f e init) (fun inp t => (f^[k + 1]) (inp t))
        (mapApprox f (e (k + 1)) init) f
        id id (∑ i ∈ Finset.range (k + 1), e i) (e (k + 1)) 1 (k + 1) 1
        ih (mapApprox_latency f (e (k + 1)) init (he (k + 1)))
        (by norm_num)
        (by intro a b; simpa using hf a b)
      have hiter : (fun (inp : Nat → ℝ) (t : Nat) => f ((f^[k + 1]) (inp t))) =
          (fun (inp : Nat → ℝ) (t : Nat) => (f^[k + 2]) (inp t)) := by
        funext inp t
        exact (Function.iterate_succ_apply' f (k + 1) (inp t)).symm
      rw [hiter] at hstep
      have hsum : (1 * (∑ i ∈ Finset.range (k + 1), e i) + e (k + 1)) =
          (∑ i ∈ Finset.range (k + 2), e i) := by
        conv_rhs => rw [Finset.sum_range_succ]
        ring
      rw [hsum] at hstep
      simpa only [pipeApprox] using hstep

end SilicaMine.Core

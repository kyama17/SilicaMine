import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SilicaMine.Core.Circuit
import SilicaMine.Protocol.ValidReady
import SilicaMine.Approx.UniformQuant

/-!
# Approximate weight-stationary systolic arrays

This file develops a cycle-accurate model of a weight-stationary systolic
processing element (PE) and of an `N`-PE chain, together with exact and
approximate datapath semantics.

The approximate datapath differs from the exact one in three places:

* input activations are uniformly quantized with step `sx`;
* the stationary weights are uniformly quantized with step `sw`;
* every multiply-accumulate (MAC) carries a local arithmetic error bounded by
  `ε`.

We prove that stalls (`valid && ready = false`) leave both datapaths
unchanged, and that after an arbitrary number of active beats the end-to-end
error splits into an input-quantization contribution, a weight-quantization
contribution, and a PE-arithmetic contribution.  A concrete witness shows that
the resulting worst-case bound is tight.
-/

namespace SilicaMine.Approx

open scoped BigOperators
open SilicaMine.Core SilicaMine.Protocol

noncomputable section

/-! ### Beats, states, and PE transitions -/

/-- One systolic beat: handshake signals plus an activation value. -/
structure Beat where
  valid : Bool
  ready : Bool
  x : ℝ

/-- The handshake fires when both `valid` and `ready` are high. -/
def beatFire (b : Beat) : Bool := SilicaMine.Protocol.fire b.valid b.ready

@[simp]
theorem beatFire_mk (v r : Bool) (a : ℝ) :
    beatFire ⟨v, r, a⟩ = SilicaMine.Protocol.fire v r := rfl

/-- Replace the activation of a beat by its uniform quantization.  The
handshake lines are left untouched. -/
def quantizeBeat (s : ℝ) (b : Beat) : Beat :=
  ⟨b.valid, b.ready, quantize s b.x⟩

@[simp]
theorem quantizeBeat_valid (s : ℝ) (b : Beat) :
    (quantizeBeat s b).valid = b.valid := rfl

@[simp]
theorem quantizeBeat_ready (s : ℝ) (b : Beat) :
    (quantizeBeat s b).ready = b.ready := rfl

@[simp]
theorem quantizeBeat_x (s : ℝ) (b : Beat) :
    (quantizeBeat s b).x = quantize s b.x := rfl

@[simp]
theorem quantizeBeat_fire (s : ℝ) (b : Beat) :
    beatFire (quantizeBeat s b) = beatFire b := rfl

/-- State of a single weight-stationary PE. -/
structure PEState where
  acc : ℝ

/-- Exact MAC accumulator update. -/
def exactPEStep (w : ℝ) (s : PEState) (b : Beat) : PEState :=
  if beatFire b then ⟨s.acc + b.x * w⟩ else s

/-- Approximate MAC accumulator update, parameterized by a local MAC
operator `mac acc x w`. -/
def approxPEStep (mac : ℝ → ℝ → ℝ → ℝ) (w : ℝ) (s : PEState) (b : Beat) :
    PEState :=
  if beatFire b then ⟨mac s.acc b.x w⟩ else s

/-- Local arithmetic error of an approximate MAC relative to the exact MAC. -/
def peLocalError (mac : ℝ → ℝ → ℝ → ℝ) (acc x w : ℝ) : ℝ :=
  mac acc x w - (acc + x * w)

/-- Exact reference PE. -/
def exactPE (w : ℝ) : SeqCircuit PEState Beat ℝ where
  init := ⟨0⟩
  next := exactPEStep w
  out := fun s => s.acc

/-- Approximate PE. -/
def approxPE (mac : ℝ → ℝ → ℝ → ℝ) (w : ℝ) : SeqCircuit PEState Beat ℝ where
  init := ⟨0⟩
  next := approxPEStep mac w
  out := fun s => s.acc

/-! ### Single-PE error and stall behaviour -/

/-- A single approximate MAC has the advertised local error bound. -/
theorem pe_approx_step_error
    (mac : ℝ → ℝ → ℝ → ℝ) (ε : ℝ)
    (hmac : ∀ acc x w, |peLocalError mac acc x w| ≤ ε)
    (w : ℝ) (s : PEState) (b : Beat) (hfire : beatFire b = true) :
    |(approxPEStep mac w s b).acc - (exactPEStep w s b).acc| ≤ ε := by
  simp [approxPEStep, exactPEStep, hfire, peLocalError] at hmac ⊢
  exact hmac s.acc b.x w

/-- A single approximate MAC adds no error when the handshake does not fire. -/
theorem pe_approx_step_zero_error
    (mac : ℝ → ℝ → ℝ → ℝ) (w : ℝ) (s : PEState) (b : Beat)
    (hstall : beatFire b = false) :
    (approxPEStep mac w s b).acc - (exactPEStep w s b).acc = 0 := by
  simp [approxPEStep, exactPEStep, hstall]

/-- Stall cycles preserve the PE state exactly, for both the exact and the
approximate datapath. -/
theorem pe_stall_invariance
    (mac : ℝ → ℝ → ℝ → ℝ) (w : ℝ) (s : PEState) (b : Beat)
    (hstall : beatFire b = false) :
    exactPEStep w s b = s ∧ approxPEStep mac w s b = s := by
  constructor <;> simp [exactPEStep, approxPEStep, hstall]

/-! ### Trajectories of a single PE -/

/-- After `t` cycles, the exact PE state is the sum of the products on the
firing beats. -/
theorem exact_pe_run_state (w : ℝ) (inp : Nat → Beat) (t : Nat) :
    (exactPE w).run inp t =
      ⟨∑ k ∈ Finset.range t,
        (if beatFire (inp k) then (inp k).x * w else 0)⟩ := by
  induction t with
  | zero => simp [exactPE]
  | succ t ih =>
      rw [SeqCircuit.run_succ, ih]
      by_cases h : beatFire (inp t)
      · simp [exactPE, exactPEStep, h, Finset.sum_range_succ]
      · simp [exactPE, exactPEStep, h, Finset.sum_range_succ]

/-- After `t` cycles, the exact PE accumulator is the sum of the products on
the firing beats. -/
theorem exact_pe_run_acc (w : ℝ) (inp : Nat → Beat) (t : Nat) :
    ((exactPE w).run inp t).acc =
      ∑ k ∈ Finset.range t,
        (if beatFire (inp k) then (inp k).x * w else 0) := by
  simpa using congrArg PEState.acc (exact_pe_run_state w inp t)

/-- After `t` cycles, the approximate PE state is the sum of the exact
products on firing beats plus the local MAC errors accumulated there. -/
theorem approx_pe_run_state
    (mac : ℝ → ℝ → ℝ → ℝ) (w : ℝ) (inp : Nat → Beat) (t : Nat) :
    (approxPE mac w).run inp t =
      ⟨∑ k ∈ Finset.range t,
        (if beatFire (inp k) then
          ((inp k).x * w +
            peLocalError mac (((approxPE mac w).run inp k).acc) (inp k).x w)
        else 0)⟩ := by
  induction t with
  | zero => simp [approxPE]
  | succ t ih =>
      rw [SeqCircuit.run_succ]
      change approxPEStep mac w ((approxPE mac w).run inp t) (inp t) = _
      rw [ih]
      by_cases h : beatFire (inp t)
      · simp only [approxPEStep, h, ite_true, Finset.sum_range_succ, peLocalError]
        rw [ih]
        simp only [peLocalError]
        ring_nf
      · simp [approxPEStep, h, Finset.sum_range_succ]

/-- After `t` cycles, the approximate PE accumulator is the sum of the exact
products on firing beats plus the local MAC errors accumulated there. -/
theorem approx_pe_run_acc
    (mac : ℝ → ℝ → ℝ → ℝ) (w : ℝ) (inp : Nat → Beat) (t : Nat) :
    ((approxPE mac w).run inp t).acc =
      ∑ k ∈ Finset.range t,
        (if beatFire (inp k) then
          ((inp k).x * w +
            peLocalError mac (((approxPE mac w).run inp k).acc) (inp k).x w)
        else 0) := by
  simpa using congrArg PEState.acc (approx_pe_run_state mac w inp t)

/-- The per-step local errors of an approximate PE accumulate into an overall
error of at most `t * ε` after `t` cycles. -/
theorem approx_pe_run_error_bound
    (mac : ℝ → ℝ → ℝ → ℝ) (ε : ℝ)
    (hmac : ∀ acc x w, |peLocalError mac acc x w| ≤ ε)
    (w : ℝ) (inp : Nat → Beat) (t : Nat) :
    |((approxPE mac w).run inp t).acc - ((exactPE w).run inp t).acc| ≤
      (t : ℝ) * ε := by
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hmac 0 0 0)
  rw [approx_pe_run_acc, exact_pe_run_acc]
  have hdecomp :
      (∑ k ∈ Finset.range t,
          (if beatFire (inp k) then
            ((inp k).x * w +
              peLocalError mac (((approxPE mac w).run inp k).acc) (inp k).x w)
          else 0)) -
        (∑ k ∈ Finset.range t,
          (if beatFire (inp k) then (inp k).x * w else 0)) =
      ∑ k ∈ Finset.range t,
        (if beatFire (inp k) then
          peLocalError mac (((approxPE mac w).run inp k).acc) (inp k).x w
        else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : beatFire (inp k) <;> simp [h]
  rw [hdecomp]
  calc
    |∑ k ∈ Finset.range t,
        (if beatFire (inp k) then
          peLocalError mac (((approxPE mac w).run inp k).acc) (inp k).x w
        else 0)|
        ≤ ∑ k ∈ Finset.range t,
            |if beatFire (inp k) then
              peLocalError mac (((approxPE mac w).run inp k).acc) (inp k).x w
            else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range t, ε := by
      apply Finset.sum_le_sum
      intro k _
      by_cases h : beatFire (inp k)
      · simp [h]
        exact hmac _ _ _
      · simp [h]
        exact hε0
    _ = (t : ℝ) * ε := by
      simp

/-! ### `N`-PE weight-stationary chains -/

/-- Chain state: one accumulator per PE. -/
abbrev ChainState (N : Nat) := Fin N → PEState

/-- Sum of all PE accumulators, i.e. the chain output. -/
def chainOutput {N : Nat} (s : ChainState N) : ℝ :=
  ∑ j : Fin N, (s j).acc

/-- Exact reference chain: raw activations and raw stationary weights. -/
def exactChain (N : Nat) (w : Fin N → ℝ) : SeqCircuit (ChainState N) Beat ℝ where
  init := fun _ => ⟨0⟩
  next := fun s b j => exactPEStep (w j) (s j) b
  out := chainOutput

/-- Quantized reference chain: exact arithmetic, but quantized activations and
quantized stationary weights. -/
def quantizedChain (N : Nat) (sx sw : ℝ) (w : Fin N → ℝ) :
    SeqCircuit (ChainState N) Beat ℝ where
  init := fun _ => ⟨0⟩
  next := fun s b j => exactPEStep (quantize sw (w j)) (s j) (quantizeBeat sx b)
  out := chainOutput

/-- Approximate chain: quantized activations and weights, with a bounded local
MAC error at every PE. -/
def approxChain (N : Nat) (mac : ℝ → ℝ → ℝ → ℝ) (sx sw : ℝ)
    (w : Fin N → ℝ) : SeqCircuit (ChainState N) Beat ℝ where
  init := fun _ => ⟨0⟩
  next := fun s b j =>
    approxPEStep mac (quantize sw (w j)) (s j) (quantizeBeat sx b)
  out := chainOutput

/-- Number of firing (non-stalled) beats in the first `t` cycles. -/
def fireCount (inp : Nat → Beat) (t : Nat) : Nat :=
  ∑ k ∈ Finset.range t, if beatFire (inp k) then 1 else 0

/-- A sum over the first `t` cycles which only contributes on firing beats. -/
def activeSum {N : Nat} (inp : Nat → Beat) (t : Nat)
    (f : Nat → Fin N → ℝ) : ℝ :=
  ∑ k ∈ Finset.range t,
    (if beatFire (inp k) then ∑ j : Fin N, f k j else 0)

/-! ### Relating chain trajectories to single-PE trajectories -/

theorem exact_chain_run_component (N : Nat) (w : Fin N → ℝ)
    (inp : Nat → Beat) (t : Nat) (j : Fin N) :
    (exactChain N w).run inp t j = (exactPE (w j)).run inp t := by
  induction t with
  | zero => simp [exactChain, exactPE]
  | succ t ih =>
      rw [SeqCircuit.run_succ]
      change exactPEStep (w j) ((exactChain N w).run inp t j) (inp t) =
        (exactPE (w j)).next ((exactPE (w j)).run inp t) (inp t)
      rw [ih]
      rfl

theorem quantized_chain_run_component (N : Nat) (sx sw : ℝ)
    (w : Fin N → ℝ) (inp : Nat → Beat) (t : Nat) (j : Fin N) :
    (quantizedChain N sx sw w).run inp t j =
      (exactPE (quantize sw (w j))).run
        (fun k => quantizeBeat sx (inp k)) t := by
  induction t with
  | zero => simp [quantizedChain, exactPE]
  | succ t ih =>
      rw [SeqCircuit.run_succ]
      change exactPEStep (quantize sw (w j))
          ((quantizedChain N sx sw w).run inp t j) (quantizeBeat sx (inp t)) =
        (exactPE (quantize sw (w j))).next
          ((exactPE (quantize sw (w j))).run
            (fun k => quantizeBeat sx (inp k)) t)
          (quantizeBeat sx (inp t))
      rw [ih]
      rfl

theorem approx_chain_run_component (N : Nat) (mac : ℝ → ℝ → ℝ → ℝ)
    (sx sw : ℝ) (w : Fin N → ℝ) (inp : Nat → Beat) (t : Nat) (j : Fin N) :
    (approxChain N mac sx sw w).run inp t j =
      (approxPE mac (quantize sw (w j))).run
        (fun k => quantizeBeat sx (inp k)) t := by
  induction t with
  | zero => simp [approxChain, approxPE]
  | succ t ih =>
      rw [SeqCircuit.run_succ]
      change approxPEStep mac (quantize sw (w j))
          ((approxChain N mac sx sw w).run inp t j) (quantizeBeat sx (inp t)) =
        (approxPE mac (quantize sw (w j))).next
          ((approxPE mac (quantize sw (w j))).run
            (fun k => quantizeBeat sx (inp k)) t)
          (quantizeBeat sx (inp t))
      rw [ih]
      rfl

/-- Componentwise exact-chain accumulator trajectory. -/
theorem exact_chain_run_acc (N : Nat) (w : Fin N → ℝ)
    (inp : Nat → Beat) (t : Nat) (j : Fin N) :
    ((exactChain N w).run inp t j).acc =
      ∑ k ∈ Finset.range t,
        (if beatFire (inp k) then (inp k).x * w j else 0) := by
  rw [exact_chain_run_component]
  exact exact_pe_run_acc (w j) inp t

/-- Componentwise quantized-chain accumulator trajectory. -/
theorem quantized_chain_run_acc (N : Nat) (sx sw : ℝ)
    (w : Fin N → ℝ) (inp : Nat → Beat) (t : Nat) (j : Fin N) :
    ((quantizedChain N sx sw w).run inp t j).acc =
      ∑ k ∈ Finset.range t,
        (if beatFire (inp k) then
          quantize sx (inp k).x * quantize sw (w j)
        else 0) := by
  rw [quantized_chain_run_component]
  rw [exact_pe_run_acc]
  apply Finset.sum_congr rfl
  intro k _
  rfl

/-- Componentwise approximate-chain accumulator trajectory. -/
theorem approx_chain_run_acc (N : Nat) (mac : ℝ → ℝ → ℝ → ℝ)
    (sx sw : ℝ) (w : Fin N → ℝ) (inp : Nat → Beat) (t : Nat) (j : Fin N) :
    ((approxChain N mac sx sw w).run inp t j).acc =
      ∑ k ∈ Finset.range t,
        (if beatFire (inp k) then
          (quantize sx (inp k).x * quantize sw (w j) +
            peLocalError mac
              (((approxChain N mac sx sw w).run inp k) j).acc
              (quantize sx (inp k).x) (quantize sw (w j)))
        else 0) := by
  rw [approx_chain_run_component]
  rw [approx_pe_run_acc]
  apply Finset.sum_congr rfl
  intro k _
  rw [approx_chain_run_component]
  rfl

/-! ### Stall invariance for the whole chain -/

/-- A stalled beat leaves the exact, quantized, and approximate chain states
unchanged, hence adds no numerical error whatsoever. -/
theorem systolic_stall_invariance
    (N : Nat) (mac : ℝ → ℝ → ℝ → ℝ) (sx sw : ℝ) (w : Fin N → ℝ)
    (s : ChainState N) (b : Beat) (hstall : beatFire b = false) :
    (exactChain N w).next s b = s ∧
      (quantizedChain N sx sw w).next s b = s ∧
      (approxChain N mac sx sw w).next s b = s := by
  constructor
  · funext j
    exact (pe_stall_invariance mac (w j) (s j) b hstall).1
  constructor
  · funext j
    exact (pe_stall_invariance mac (quantize sw (w j)) (s j)
      (quantizeBeat sx b) (by simpa using hstall)).1
  · funext j
    exact (pe_stall_invariance mac (quantize sw (w j)) (s j)
      (quantizeBeat sx b) (by simpa using hstall)).2

/-! ### Bounding an active sum -/

/-- A sum which only contributes on firing beats is bounded by the number of
firing beats times the number of PEs times the per-(beat, PE) bound. -/
theorem abs_activeSum_le {N : Nat} (inp : Nat → Beat) (t : Nat)
    (f : Nat → Fin N → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (hf : ∀ k j, |f k j| ≤ C) :
    |activeSum inp t f| ≤ (fireCount inp t : ℝ) * (N : ℝ) * C := by
  unfold activeSum
  have h1 :
      |∑ k ∈ Finset.range t,
          (if beatFire (inp k) then ∑ j : Fin N, f k j else 0)|
        ≤ ∑ k ∈ Finset.range t,
            |if beatFire (inp k) then ∑ j : Fin N, f k j else 0| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 :
      ∑ k ∈ Finset.range t,
          |if beatFire (inp k) then ∑ j : Fin N, f k j else 0|
        ≤ ∑ k ∈ Finset.range t,
            (if beatFire (inp k) then (N : ℝ) * C else 0) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases h : beatFire (inp k)
    · simp only [h, ite_true]
      calc
        |∑ j : Fin N, f k j| ≤ ∑ j : Fin N, |f k j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, C := Finset.sum_le_sum (fun j _ => hf k j)
        _ = (N : ℝ) * C := by simp
    · simp [h]
  have hfc :
      ((fireCount inp t : Nat) : ℝ) =
        ∑ k ∈ Finset.range t,
          (if beatFire (inp k) then (1 : ℝ) else 0) := by
    unfold fireCount
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : beatFire (inp k) <;> simp [h]
  have h3 :
      ∑ k ∈ Finset.range t,
          (if beatFire (inp k) then (N : ℝ) * C else 0) =
        (fireCount inp t : ℝ) * ((N : ℝ) * C) := by
    rw [hfc]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : beatFire (inp k) <;> simp [h]
  calc
    |∑ k ∈ Finset.range t,
        (if beatFire (inp k) then ∑ j : Fin N, f k j else 0)|
        ≤ ∑ k ∈ Finset.range t,
            |if beatFire (inp k) then ∑ j : Fin N, f k j else 0| := h1
    _ ≤ ∑ k ∈ Finset.range t,
          (if beatFire (inp k) then (N : ℝ) * C else 0) := h2
    _ = (fireCount inp t : ℝ) * ((N : ℝ) * C) := h3
    _ = (fireCount inp t : ℝ) * (N : ℝ) * C := by ring

/-! ### Error decomposition -/

/-- Componentwise error decomposition: the difference between the approximate
and exact accumulators of one PE is the sum, over firing beats, of an input
quantization term, a weight quantization term, and the local MAC error. -/
theorem chain_component_error_decomposition
    (N : Nat) (mac : ℝ → ℝ → ℝ → ℝ) (sx sw : ℝ) (w : Fin N → ℝ)
    (inp : Nat → Beat) (t : Nat) (j : Fin N) :
    ((approxChain N mac sx sw w).run inp t j).acc -
        ((exactChain N w).run inp t j).acc =
      ∑ k ∈ Finset.range t,
        (if beatFire (inp k) then
          ((quantize sx (inp k).x - (inp k).x) * quantize sw (w j) +
            (inp k).x * (quantize sw (w j) - w j) +
            peLocalError mac
              (((approxChain N mac sx sw w).run inp k) j).acc
              (quantize sx (inp k).x) (quantize sw (w j)))
        else 0) := by
  rw [approx_chain_run_acc, exact_chain_run_acc]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : beatFire (inp k)
  · simp only [h, ite_true]
    ring
  · simp [h]

/-- End-to-end error decomposition for an `N`-PE chain.  The total output
error is exactly the sum of the input-quantization, weight-quantization, and
PE-arithmetic contributions. -/
theorem systolic_chain_error_decomposition
    (N : Nat) (mac : ℝ → ℝ → ℝ → ℝ) (sx sw : ℝ) (w : Fin N → ℝ)
    (inp : Nat → Beat) (t : Nat) :
    (approxChain N mac sx sw w).eval inp t - (exactChain N w).eval inp t =
      activeSum inp t
          (fun k j =>
            (quantize sx (inp k).x - (inp k).x) * quantize sw (w j)) +
        activeSum inp t
          (fun k j => (inp k).x * (quantize sw (w j) - w j)) +
        activeSum inp t
          (fun k j =>
            peLocalError mac
              (((approxChain N mac sx sw w).run inp k) j).acc
              (quantize sx (inp k).x) (quantize sw (w j))) := by
  unfold SeqCircuit.eval
  change (∑ j : Fin N, ((approxChain N mac sx sw w).run inp t j).acc) -
      (∑ j : Fin N, ((exactChain N w).run inp t j).acc) = _
  rw [← Finset.sum_sub_distrib]
  have hcomp : ∀ j : Fin N,
      ((approxChain N mac sx sw w).run inp t j).acc -
          ((exactChain N w).run inp t j).acc =
        ∑ k ∈ Finset.range t,
          (if beatFire (inp k) then
            ((quantize sx (inp k).x - (inp k).x) * quantize sw (w j) +
              (inp k).x * (quantize sw (w j) - w j) +
              peLocalError mac
                (((approxChain N mac sx sw w).run inp k) j).acc
                (quantize sx (inp k).x) (quantize sw (w j)))
          else 0) := by
    intro j
    exact chain_component_error_decomposition N mac sx sw w inp t j
  simp_rw [hcomp]
  rw [Finset.sum_comm]
  have hif : ∀ k : Nat,
      (∑ j : Fin N,
          (if beatFire (inp k) then
            ((quantize sx (inp k).x - (inp k).x) * quantize sw (w j) +
              (inp k).x * (quantize sw (w j) - w j) +
              peLocalError mac
                (((approxChain N mac sx sw w).run inp k) j).acc
                (quantize sx (inp k).x) (quantize sw (w j)))
          else 0)) =
        if beatFire (inp k) then
          ∑ j : Fin N,
            ((quantize sx (inp k).x - (inp k).x) * quantize sw (w j) +
              (inp k).x * (quantize sw (w j) - w j) +
              peLocalError mac
                (((approxChain N mac sx sw w).run inp k) j).acc
                (quantize sx (inp k).x) (quantize sw (w j)))
        else 0 := by
    intro k
    by_cases h : beatFire (inp k) <;> simp [h]
  simp_rw [hif]
  have hsplit : ∀ k : Nat,
      (∑ j : Fin N,
          ((quantize sx (inp k).x - (inp k).x) * quantize sw (w j) +
            (inp k).x * (quantize sw (w j) - w j) +
            peLocalError mac
              (((approxChain N mac sx sw w).run inp k) j).acc
              (quantize sx (inp k).x) (quantize sw (w j)))) =
        (∑ j : Fin N,
          (quantize sx (inp k).x - (inp k).x) * quantize sw (w j)) +
        (∑ j : Fin N, (inp k).x * (quantize sw (w j) - w j)) +
        (∑ j : Fin N,
          peLocalError mac
            (((approxChain N mac sx sw w).run inp k) j).acc
            (quantize sx (inp k).x) (quantize sw (w j))) := by
    intro k
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp_rw [hsplit]
  have htriple : ∀ k : Nat,
      (if beatFire (inp k) then
        ((∑ j : Fin N,
          (quantize sx (inp k).x - (inp k).x) * quantize sw (w j)) +
        (∑ j : Fin N, (inp k).x * (quantize sw (w j) - w j)) +
        (∑ j : Fin N,
          peLocalError mac
            (((approxChain N mac sx sw w).run inp k) j).acc
            (quantize sx (inp k).x) (quantize sw (w j))))
      else 0) =
        (if beatFire (inp k) then
          ∑ j : Fin N,
            (quantize sx (inp k).x - (inp k).x) * quantize sw (w j)
        else 0) +
        (if beatFire (inp k) then
          ∑ j : Fin N, (inp k).x * (quantize sw (w j) - w j)
        else 0) +
        (if beatFire (inp k) then
          ∑ j : Fin N,
            peLocalError mac
              (((approxChain N mac sx sw w).run inp k) j).acc
              (quantize sx (inp k).x) (quantize sw (w j))
        else 0) := by
    intro k
    by_cases h : beatFire (inp k) <;> simp [h]
  simp_rw [htriple]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rfl

/-- End-to-end error bound for an `N`-PE systolic chain after an arbitrary
number of cycles.

The bound is the sum of three clearly separated contributions:

* input quantization: `(sx / 2) * Mw` per active beat and PE;
* weight quantization: `Mx * (sw / 2)` per active beat and PE;
* PE arithmetic: `ε` per active beat and PE.

Stalls do not contribute because `fireCount` counts only firing beats. -/
theorem systolic_chain_error_bound
    (N : Nat) (mac : ℝ → ℝ → ℝ → ℝ) (sx sw ε Mx Mw : ℝ)
    (hsx : 0 < sx) (hsw : 0 < sw) (hε : 0 ≤ ε)
    (hMx : 0 ≤ Mx) (hMw : 0 ≤ Mw)
    (hmac : ∀ acc x w, |peLocalError mac acc x w| ≤ ε)
    (w : Fin N → ℝ) (inp : Nat → Beat) (t : Nat)
    (hx : ∀ k, |(inp k).x| ≤ Mx)
    (hwq : ∀ j, |quantize sw (w j)| ≤ Mw) :
    |(approxChain N mac sx sw w).eval inp t - (exactChain N w).eval inp t|
      ≤ (fireCount inp t : ℝ) * (N : ℝ) *
          ((sx / 2) * Mw + Mx * (sw / 2) + ε) := by
  rw [systolic_chain_error_decomposition]
  have hA :
      |activeSum inp t
          (fun k j =>
            (quantize sx (inp k).x - (inp k).x) * quantize sw (w j))|
        ≤ (fireCount inp t : ℝ) * (N : ℝ) * ((sx / 2) * Mw) := by
    apply abs_activeSum_le
    · exact mul_nonneg (by positivity) hMw
    · intro k j
      rw [abs_mul]
      exact mul_le_mul (uniform_quant_error_bound sx (inp k).x hsx) (hwq j)
        (abs_nonneg _) (by positivity)
  have hB :
      |activeSum inp t
          (fun k j => (inp k).x * (quantize sw (w j) - w j))|
        ≤ (fireCount inp t : ℝ) * (N : ℝ) * (Mx * (sw / 2)) := by
    apply abs_activeSum_le
    · exact mul_nonneg hMx (by positivity)
    · intro k j
      rw [abs_mul]
      exact mul_le_mul (hx k) (uniform_quant_error_bound sw (w j) hsw)
        (abs_nonneg _) hMx
  have hC :
      |activeSum inp t
          (fun k j =>
            peLocalError mac
              (((approxChain N mac sx sw w).run inp k) j).acc
              (quantize sx (inp k).x) (quantize sw (w j)))|
        ≤ (fireCount inp t : ℝ) * (N : ℝ) * ε := by
    apply abs_activeSum_le
    · exact hε
    · intro k j
      exact hmac _ _ _
  set A := activeSum inp t
      (fun k j => (quantize sx (inp k).x - (inp k).x) * quantize sw (w j))
  set B := activeSum inp t
      (fun k j => (inp k).x * (quantize sw (w j) - w j))
  set C := activeSum inp t
      (fun k j => peLocalError mac
        (((approxChain N mac sx sw w).run inp k) j).acc
        (quantize sx (inp k).x) (quantize sw (w j)))
  calc
    |A + B + C| ≤ |A| + |B| + |C| := by
      calc
        |A + B + C| ≤ |A + B| + |C| := abs_add_le _ _
        _ ≤ (|A| + |B|) + |C| := by
          linarith [abs_add_le A B]
    _ ≤ (fireCount inp t : ℝ) * (N : ℝ) * ((sx / 2) * Mw) +
          (fireCount inp t : ℝ) * (N : ℝ) * (Mx * (sw / 2)) +
          (fireCount inp t : ℝ) * (N : ℝ) * ε := by
      linarith
    _ = (fireCount inp t : ℝ) * (N : ℝ) *
          ((sx / 2) * Mw + Mx * (sw / 2) + ε) := by
      ring

/-! ### Tightness witness -/

/-- Stationary weight used by the tightness witness. -/
def tightW : Fin 1 → ℝ := fun _ => 1 / 2

/-- One firing beat with activation `1 / 2`, followed by silent beats. -/
def tightInp : Nat → Beat := fun k =>
  if k = 0 then ⟨true, true, 1 / 2⟩ else ⟨false, false, 0⟩

/-- MAC operator whose local error is exactly `1`. -/
def tightMac : ℝ → ℝ → ℝ → ℝ := fun acc x w => acc + x * w + 1

/-- The worst-case bound is achievable.  With one PE, one active beat, unit
quantization steps, and a MAC error of `1`, the input and weight quantization
errors and the arithmetic error all align, so the total error equals the
bound. -/
theorem systolic_array_error_tight :
    ∃ (N : Nat) (mac : ℝ → ℝ → ℝ → ℝ) (sx sw ε Mx Mw : ℝ)
        (w : Fin N → ℝ) (inp : Nat → Beat) (t : Nat),
      0 < N ∧ 0 < sx ∧ 0 < sw ∧ 0 ≤ ε ∧ 0 ≤ Mx ∧ 0 ≤ Mw ∧
        (∀ acc x w, |peLocalError mac acc x w| ≤ ε) ∧
        (∀ k, |(inp k).x| ≤ Mx) ∧
        (∀ j, |quantize sw (w j)| ≤ Mw) ∧
        |(approxChain N mac sx sw w).eval inp t - (exactChain N w).eval inp t|
          = (fireCount inp t : ℝ) * (N : ℝ) *
              ((sx / 2) * Mw + Mx * (sw / 2) + ε) := by
  refine ⟨1, tightMac, 1, 1, 1, 1 / 2, 1, tightW, tightInp, 1, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_⟩
  · intro acc x w
    simp [tightMac, peLocalError]
  · intro k
    by_cases hk : k = 0 <;> simp [tightInp, hk]
  · intro j
    fin_cases j
    norm_num [tightW, quantize, roundToInt]
  · have hfc : ((fireCount tightInp 1 : Nat) : ℝ) = 1 := by
      have h : fireCount tightInp 1 = 1 := by decide
      rw [h]
      norm_num
    rw [hfc]
    norm_num [approxChain, exactChain, chainOutput, SeqCircuit.eval, SeqCircuit.run,
      approxPE, exactPE, approxPEStep, exactPEStep, quantizeBeat, tightMac, tightW,
      tightInp, beatFire, SilicaMine.Protocol.fire, quantize, roundToInt]

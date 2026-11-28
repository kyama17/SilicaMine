import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import SilicaMine.Core.Circuit
import SilicaMine.Approx.ApproxMul

/-!
# Compositional approximate refinement for `SeqCircuit`

This file sets up a small theory of approximate refinement between synchronous
sequential circuits.  Two circuits are `ε`-close when their real-valued output
observations differ by at most `ε` at every cycle and for every input stream.

The main results are compositional rules for parallel and serial composition,
an accumulator rule with a bound that grows linearly in the cycle count, and a
uniform bound for a contractive leaky-feedback loop.  Finally, the bit-level
truncated multiplier from `SilicaMine.Approx.ApproxMul` is packaged as a
`SeqCircuit` and shown to approximate exact multiplication.
-/

namespace SilicaMine.Core

open scoped BigOperators

/-- `ApproxRefines obsImpl obsSpec ε impl spec` says that the implementation
circuit `impl` and the specification circuit `spec` produce observations that
are pointwise `ε`-close on every input stream and at every cycle. -/
def ApproxRefines {S₁ O₁ S₂ O₂ I : Type}
    (obsImpl : O₁ → ℝ) (obsSpec : O₂ → ℝ) (ε : ℝ)
    (impl : SeqCircuit S₁ I O₁) (spec : SeqCircuit S₂ I O₂) : Prop :=
  ∀ (inp : Nat → I) (t : Nat),
    |obsImpl (impl.eval inp t) - obsSpec (spec.eval inp t)| ≤ ε

namespace SeqCircuit

/-! ## Structural combinators -/

/-- Parallel composition: both component circuits receive the same input and
their outputs are paired. -/
def par {S₁ S₂ I O₁ O₂ : Type}
    (c₁ : SeqCircuit S₁ I O₁) (c₂ : SeqCircuit S₂ I O₂) :
    SeqCircuit (S₁ × S₂) I (O₁ × O₂) where
  init := (c₁.init, c₂.init)
  next s i := (c₁.next s.1 i, c₂.next s.2 i)
  out s := (c₁.out s.1, c₂.out s.2)

/-- Serial composition: the output stream of the first circuit drives the
second circuit.  The second circuit is a Moore machine, so its output at cycle
`t` is read after consuming the first circuit's output at the same cycle. -/
def seq {S₁ S₂ I M O : Type}
    (c₁ : SeqCircuit S₁ I M) (c₂ : SeqCircuit S₂ M O) : SeqCircuit (S₁ × S₂) I O where
  init := (c₁.init, c₂.init)
  next s i := (c₁.next s.1 i, c₂.next s.2 (c₁.out s.1))
  out s := c₂.out s.2

/-- Post-compose the output of a circuit with a function. -/
def mapOut {S I O P : Type} (c : SeqCircuit S I O) (f : O → P) :
    SeqCircuit S I P where
  init := c.init
  next := c.next
  out s := f (c.out s)

@[simp]
theorem par_run {S₁ S₂ I O₁ O₂ : Type}
    (c₁ : SeqCircuit S₁ I O₁) (c₂ : SeqCircuit S₂ I O₂)
    (inp : Nat → I) (t : Nat) :
    (c₁.par c₂).run inp t = (c₁.run inp t, c₂.run inp t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [SeqCircuit.run_succ, ih]
      rfl

@[simp]
theorem par_eval {S₁ S₂ I O₁ O₂ : Type}
    (c₁ : SeqCircuit S₁ I O₁) (c₂ : SeqCircuit S₂ I O₂)
    (inp : Nat → I) (t : Nat) :
    (c₁.par c₂).eval inp t = (c₁.eval inp t, c₂.eval inp t) := by
  rw [SeqCircuit.eval, par_run]
  rfl

@[simp]
theorem seq_run {S₁ S₂ I M O : Type}
    (c₁ : SeqCircuit S₁ I M) (c₂ : SeqCircuit S₂ M O)
    (inp : Nat → I) (t : Nat) :
    (c₁.seq c₂).run inp t =
      (c₁.run inp t, c₂.run (fun k => c₁.eval inp k) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [SeqCircuit.run_succ, ih]
      simp only [seq, SeqCircuit.run_succ, SeqCircuit.eval]

@[simp]
theorem seq_eval {S₁ S₂ I M O : Type}
    (c₁ : SeqCircuit S₁ I M) (c₂ : SeqCircuit S₂ M O)
    (inp : Nat → I) (t : Nat) :
    (c₁.seq c₂).eval inp t = c₂.eval (fun k => c₁.eval inp k) t := by
  rw [SeqCircuit.eval, seq_run]
  rfl

@[simp]
theorem mapOut_run {S I O P : Type}
    (c : SeqCircuit S I O) (f : O → P) (inp : Nat → I) (t : Nat) :
    (c.mapOut f).run inp t = c.run inp t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [SeqCircuit.run_succ, ih]
      rfl

@[simp]
theorem mapOut_eval {S I O P : Type}
    (c : SeqCircuit S I O) (f : O → P) (inp : Nat → I) (t : Nat) :
    (c.mapOut f).eval inp t = f (c.eval inp t) := by
  rw [SeqCircuit.eval, mapOut_run]
  rfl

end SeqCircuit

/-- A circuit-level Lipschitz bound for a downstream stage.

`LipschitzMap c obsIn obsOut L` means that the observed output of `c` changes
by at most `L` times the observed change of the current input.  This is the
gain used when an upstream approximation error is propagated through `c`. -/
def LipschitzMap {S M O : Type} (c : SeqCircuit S M O)
    (obsIn : M → ℝ) (obsOut : O → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧
    ∀ (u v : Nat → M) (t : Nat),
      |obsOut (c.eval u t) - obsOut (c.eval v t)|
        ≤ L * |obsIn (u t) - obsIn (v t)|

/-! ## Basic laws -/

theorem approxRefines_refl {S O I : Type}
    (obs : O → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (c : SeqCircuit S I O) :
    ApproxRefines obs obs ε c c := by
  intro inp t
  simpa using hε

theorem approxRefines_symm {S₁ O₁ S₂ O₂ I : Type}
    (obsImpl : O₁ → ℝ) (obsSpec : O₂ → ℝ) (ε : ℝ)
    (impl : SeqCircuit S₁ I O₁) (spec : SeqCircuit S₂ I O₂)
    (h : ApproxRefines obsImpl obsSpec ε impl spec) :
    ApproxRefines obsSpec obsImpl ε spec impl := by
  intro inp t
  rw [abs_sub_comm]
  exact h inp t

theorem approxRefines_trans {S₁ O₁ S₂ O₂ S₃ O₃ I : Type}
    (obsImpl : O₁ → ℝ) (obsMid : O₂ → ℝ) (obsSpec : O₃ → ℝ)
    (ε₁ ε₂ : ℝ)
    (impl : SeqCircuit S₁ I O₁) (mid : SeqCircuit S₂ I O₂)
    (spec : SeqCircuit S₃ I O₃)
    (h₁ : ApproxRefines obsImpl obsMid ε₁ impl mid)
    (h₂ : ApproxRefines obsMid obsSpec ε₂ mid spec) :
    ApproxRefines obsImpl obsSpec (ε₁ + ε₂) impl spec := by
  intro inp t
  have h₁' := h₁ inp t
  have h₂' := h₂ inp t
  calc
    |obsImpl (impl.eval inp t) - obsSpec (spec.eval inp t)|
        = |(obsImpl (impl.eval inp t) - obsMid (mid.eval inp t)) +
            (obsMid (mid.eval inp t) - obsSpec (spec.eval inp t))| := by
          ring_nf
    _ ≤ |obsImpl (impl.eval inp t) - obsMid (mid.eval inp t)| +
          |obsMid (mid.eval inp t) - obsSpec (spec.eval inp t)| := abs_add_le _ _
    _ ≤ ε₁ + ε₂ := add_le_add h₁' h₂'

theorem approxRefines_mono {S₁ O₁ S₂ O₂ I : Type}
    (obsImpl : O₁ → ℝ) (obsSpec : O₂ → ℝ) (ε₁ ε₂ : ℝ)
    (impl : SeqCircuit S₁ I O₁) (spec : SeqCircuit S₂ I O₂)
    (hε : ε₁ ≤ ε₂) (h : ApproxRefines obsImpl obsSpec ε₁ impl spec) :
    ApproxRefines obsImpl obsSpec ε₂ impl spec := by
  intro inp t
  exact le_trans (h inp t) hε

/-! ## Parallel composition -/

theorem approxRefines_par_max {S₁ S₂ S₃ S₄ I O₁ O₂ : Type}
    (impl₁ : SeqCircuit S₁ I O₁) (spec₁ : SeqCircuit S₂ I O₁)
    (impl₂ : SeqCircuit S₃ I O₂) (spec₂ : SeqCircuit S₄ I O₂)
    (obsImpl₁ obsSpec₁ : O₁ → ℝ) (obsImpl₂ obsSpec₂ : O₂ → ℝ)
    (ε₁ ε₂ : ℝ)
    (h₁ : ApproxRefines obsImpl₁ obsSpec₁ ε₁ impl₁ spec₁)
    (h₂ : ApproxRefines obsImpl₂ obsSpec₂ ε₂ impl₂ spec₂) :
    ApproxRefines
      (fun p : O₁ × O₂ => max (obsImpl₁ p.1) (obsImpl₂ p.2))
      (fun p : O₁ × O₂ => max (obsSpec₁ p.1) (obsSpec₂ p.2))
      (max ε₁ ε₂)
      (impl₁.par impl₂) (spec₁.par spec₂) := by
  intro inp t
  rw [SeqCircuit.par_eval, SeqCircuit.par_eval]
  have hmax := abs_max_sub_max_le_max
    (obsImpl₁ (impl₁.eval inp t)) (obsImpl₂ (impl₂.eval inp t))
    (obsSpec₁ (spec₁.eval inp t)) (obsSpec₂ (spec₂.eval inp t))
  exact le_trans hmax
    (max_le
      (le_trans (h₁ inp t) (le_max_left _ _))
      (le_trans (h₂ inp t) (le_max_right _ _)))

theorem approxRefines_par_add {S₁ S₂ S₃ S₄ I O₁ O₂ : Type}
    (impl₁ : SeqCircuit S₁ I O₁) (spec₁ : SeqCircuit S₂ I O₁)
    (impl₂ : SeqCircuit S₃ I O₂) (spec₂ : SeqCircuit S₄ I O₂)
    (obsImpl₁ obsSpec₁ : O₁ → ℝ) (obsImpl₂ obsSpec₂ : O₂ → ℝ)
    (ε₁ ε₂ : ℝ)
    (h₁ : ApproxRefines obsImpl₁ obsSpec₁ ε₁ impl₁ spec₁)
    (h₂ : ApproxRefines obsImpl₂ obsSpec₂ ε₂ impl₂ spec₂) :
    ApproxRefines
      (fun p : O₁ × O₂ => obsImpl₁ p.1 + obsImpl₂ p.2)
      (fun p : O₁ × O₂ => obsSpec₁ p.1 + obsSpec₂ p.2)
      (ε₁ + ε₂)
      (impl₁.par impl₂) (spec₁.par spec₂) := by
  intro inp t
  rw [SeqCircuit.par_eval, SeqCircuit.par_eval]
  have htri :
      |(obsImpl₁ (impl₁.eval inp t) + obsImpl₂ (impl₂.eval inp t)) -
        (obsSpec₁ (spec₁.eval inp t) + obsSpec₂ (spec₂.eval inp t))|
        ≤ |obsImpl₁ (impl₁.eval inp t) - obsSpec₁ (spec₁.eval inp t)| +
          |obsImpl₂ (impl₂.eval inp t) - obsSpec₂ (spec₂.eval inp t)| := by
    calc
      |(obsImpl₁ (impl₁.eval inp t) + obsImpl₂ (impl₂.eval inp t)) -
        (obsSpec₁ (spec₁.eval inp t) + obsSpec₂ (spec₂.eval inp t))|
          = |(obsImpl₁ (impl₁.eval inp t) - obsSpec₁ (spec₁.eval inp t)) +
              (obsImpl₂ (impl₂.eval inp t) - obsSpec₂ (spec₂.eval inp t))| := by
            ring_nf
      _ ≤ _ := abs_add_le _ _
  exact le_trans htri (add_le_add (h₁ inp t) (h₂ inp t))

/-! ## Serial composition -/

theorem approxRefines_seq_lipschitz {S₁ S₂ S₃ S₄ I M O₁ O₂ : Type}
    (impl₁ : SeqCircuit S₁ I M) (spec₁ : SeqCircuit S₂ I M)
    (impl₂ : SeqCircuit S₃ M O₁) (spec₂ : SeqCircuit S₄ M O₂)
    (obsMid : M → ℝ) (obsImpl : O₁ → ℝ) (obsSpec : O₂ → ℝ)
    (ε₁ ε₂ L : ℝ)
    (h₁ : ApproxRefines obsMid obsMid ε₁ impl₁ spec₁)
    (h₂ : ApproxRefines obsImpl obsSpec ε₂ impl₂ spec₂)
    (hL : LipschitzMap spec₂ obsMid obsSpec L) :
    ApproxRefines obsImpl obsSpec (L * ε₁ + ε₂)
      (impl₁.seq impl₂) (spec₁.seq spec₂) := by
  intro inp t
  rw [SeqCircuit.seq_eval, SeqCircuit.seq_eval]
  let u : Nat → M := fun k => impl₁.eval inp k
  let v : Nat → M := fun k => spec₁.eval inp k
  have hmid : |obsMid (u t) - obsMid (v t)| ≤ ε₁ := h₁ inp t
  have hsame : |obsImpl (impl₂.eval u t) - obsSpec (spec₂.eval u t)| ≤ ε₂ :=
    h₂ u t
  have hlip : |obsSpec (spec₂.eval u t) - obsSpec (spec₂.eval v t)|
      ≤ L * |obsMid (u t) - obsMid (v t)| := hL.2 u v t
  have hcross : |obsImpl (impl₂.eval u t) - obsSpec (spec₂.eval v t)|
      ≤ ε₂ + L * ε₁ := by
    calc
      |obsImpl (impl₂.eval u t) - obsSpec (spec₂.eval v t)|
          = |(obsImpl (impl₂.eval u t) - obsSpec (spec₂.eval u t)) +
              (obsSpec (spec₂.eval u t) - obsSpec (spec₂.eval v t))| := by
            ring_nf
      _ ≤ |obsImpl (impl₂.eval u t) - obsSpec (spec₂.eval u t)| +
            |obsSpec (spec₂.eval u t) - obsSpec (spec₂.eval v t)| := abs_add_le _ _
      _ ≤ ε₂ + L * |obsMid (u t) - obsMid (v t)| := add_le_add hsame hlip
      _ ≤ ε₂ + L * ε₁ := by
          have hmul := mul_le_mul_of_nonneg_left hmid hL.1
          linarith
  simpa [u, v, add_comm, add_left_comm, add_assoc] using hcross

/-! ## An accumulator with linearly growing error -/

/-- Real-valued accumulator: adds the current input to the state each cycle. -/
def accumCircuit (init : ℝ) : SeqCircuit ℝ ℝ ℝ where
  init := init
  next s x := s + x
  out s := s

theorem accumCircuit_run (init : ℝ) (inp : Nat → ℝ) (t : Nat) :
    (accumCircuit init).run inp t = init + ∑ k ∈ Finset.range t, inp k := by
  induction t with
  | zero => simp [SeqCircuit.run, accumCircuit]
  | succ t ih =>
      rw [SeqCircuit.run_succ, ih]
      simp [accumCircuit, Finset.sum_range_succ]
      ring

theorem accumCircuit_eval_eq (init : ℝ) (inp : Nat → ℝ) (t : Nat) :
    (accumCircuit init).eval inp t = init + ∑ k ∈ Finset.range t, inp k := by
  rw [SeqCircuit.eval, accumCircuit_run]
  rfl

theorem accumCircuit_error (init ε : ℝ) (a b : Nat → ℝ)
    (h : ∀ k, |a k - b k| ≤ ε) (t : Nat) :
    |(accumCircuit init).eval a t - (accumCircuit init).eval b t|
      ≤ (t : ℝ) * ε := by
  rw [accumCircuit_eval_eq, accumCircuit_eval_eq]
  have hsub :
      (init + ∑ k ∈ Finset.range t, a k) -
        (init + ∑ k ∈ Finset.range t, b k)
        = ∑ k ∈ Finset.range t, (a k - b k) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  calc
    |∑ k ∈ Finset.range t, (a k - b k)|
        ≤ ∑ k ∈ Finset.range t, |a k - b k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range t, ε := Finset.sum_le_sum (fun k _ => h k)
    _ = (t : ℝ) * ε := by simp

theorem approxRefines_accum_linear {S₁ S₂ I : Type}
    (impl₁ : SeqCircuit S₁ I ℝ) (spec₁ : SeqCircuit S₂ I ℝ)
    (ε : ℝ)
    (h : ApproxRefines (fun x : ℝ => x) (fun x : ℝ => x) ε impl₁ spec₁) :
    ∀ (inp : Nat → I) (t : Nat),
      |(impl₁.seq (accumCircuit 0)).eval inp t -
        (spec₁.seq (accumCircuit 0)).eval inp t| ≤ (t : ℝ) * ε := by
  intro inp t
  rw [SeqCircuit.seq_eval, SeqCircuit.seq_eval]
  exact accumCircuit_error 0 ε
    (fun k => impl₁.eval inp k) (fun k => spec₁.eval inp k)
    (fun k => by simpa using h inp k) t

/-! ## Contractive leaky feedback -/

/-- Leaky feedback (first-order IIR) circuit: `s_{t+1} = α s_t + x_t`. -/
def leakyFeedbackCircuit (α init : ℝ) : SeqCircuit ℝ ℝ ℝ where
  init := init
  next s x := α * s + x
  out s := s

theorem leakyFeedback_run_geometric (α ε init : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (_hε : 0 ≤ ε)
    (a b : Nat → ℝ) (h : ∀ k, |a k - b k| ≤ ε) (t : Nat) :
    |(leakyFeedbackCircuit α init).run a t -
      (leakyFeedbackCircuit α init).run b t|
      ≤ ε * (1 - α ^ t) / (1 - α) := by
  induction t with
  | zero => simp [SeqCircuit.run, leakyFeedbackCircuit]
  | succ t ih =>
      rw [SeqCircuit.run_succ, SeqCircuit.run_succ]
      change
        |(α * (leakyFeedbackCircuit α init).run a t + a t) -
          (α * (leakyFeedbackCircuit α init).run b t + b t)|
          ≤ ε * (1 - α ^ (t + 1)) / (1 - α)
      have htri :
          |(α * (leakyFeedbackCircuit α init).run a t + a t) -
            (α * (leakyFeedbackCircuit α init).run b t + b t)|
            ≤ α * |(leakyFeedbackCircuit α init).run a t -
                (leakyFeedbackCircuit α init).run b t| + ε := by
        calc
          |(α * (leakyFeedbackCircuit α init).run a t + a t) -
            (α * (leakyFeedbackCircuit α init).run b t + b t)|
              = |α * ((leakyFeedbackCircuit α init).run a t -
                    (leakyFeedbackCircuit α init).run b t) + (a t - b t)| := by
                ring_nf
          _ ≤ |α * ((leakyFeedbackCircuit α init).run a t -
                    (leakyFeedbackCircuit α init).run b t)| + |a t - b t| :=
                abs_add_le _ _
          _ = α * |(leakyFeedbackCircuit α init).run a t -
                    (leakyFeedbackCircuit α init).run b t| + |a t - b t| := by
                rw [abs_mul, abs_of_nonneg hα0]
          _ ≤ α * |(leakyFeedbackCircuit α init).run a t -
                    (leakyFeedbackCircuit α init).run b t| + ε := by
                linarith [h t]
      calc
        |(α * (leakyFeedbackCircuit α init).run a t + a t) -
          (α * (leakyFeedbackCircuit α init).run b t + b t)|
            ≤ α * |(leakyFeedbackCircuit α init).run a t -
                (leakyFeedbackCircuit α init).run b t| + ε := htri
        _ ≤ α * (ε * (1 - α ^ t) / (1 - α)) + ε := by
            have hmul := mul_le_mul_of_nonneg_left ih hα0
            linarith
        _ = ε * (1 - α ^ (t + 1)) / (1 - α) := by
            have hden : (1 - α) ≠ 0 := by linarith
            rw [pow_succ]
            field_simp [hden]
            ring

theorem leakyFeedback_run_uniform (α ε init : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 ≤ ε)
    (a b : Nat → ℝ) (h : ∀ k, |a k - b k| ≤ ε) (t : Nat) :
    |(leakyFeedbackCircuit α init).run a t -
      (leakyFeedbackCircuit α init).run b t| ≤ ε / (1 - α) := by
  have hgeom := leakyFeedback_run_geometric α ε init hα0 hα1 hε a b h t
  have h1m : 0 < 1 - α := by linarith
  have hpow : 0 ≤ α ^ t := pow_nonneg hα0 t
  have hnum : ε * (1 - α ^ t) ≤ ε * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) hε
  calc
    |(leakyFeedbackCircuit α init).run a t -
      (leakyFeedbackCircuit α init).run b t|
        ≤ ε * (1 - α ^ t) / (1 - α) := hgeom
    _ ≤ ε * 1 / (1 - α) :=
        div_le_div_of_nonneg_right hnum (le_of_lt h1m)
    _ = ε / (1 - α) := by ring

theorem approxRefines_feedback_contraction {S₁ S₂ I : Type}
    (impl₁ : SeqCircuit S₁ I ℝ) (spec₁ : SeqCircuit S₂ I ℝ)
    (α ε : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 ≤ ε)
    (h : ApproxRefines (fun x : ℝ => x) (fun x : ℝ => x) ε impl₁ spec₁) :
    ∀ (inp : Nat → I) (t : Nat),
      |(impl₁.seq (leakyFeedbackCircuit α 0)).eval inp t -
        (spec₁.seq (leakyFeedbackCircuit α 0)).eval inp t|
        ≤ ε / (1 - α) := by
  intro inp t
  rw [SeqCircuit.seq_eval, SeqCircuit.seq_eval]
  have hrun := leakyFeedback_run_uniform α ε 0 hα0 hα1 hε
    (fun k => impl₁.eval inp k) (fun k => spec₁.eval inp k)
    (fun k => by simpa using h inp k) t
  simpa [SeqCircuit.eval, leakyFeedbackCircuit] using hrun

/-! ## Concrete instantiation: truncated multiplier -/

open SilicaMine.Approx

/-- Registered truncated multiplier circuit.  At cycle `t+1` its output is the
truncated product of the operands presented at cycle `t`. -/
def truncMulCircuit (W K : Nat) :
    SeqCircuit (BitVec W × BitVec W) (BitVec W × BitVec W) (BitVec (2 * W)) where
  init := (0, 0)
  next _ i := i
  out s := approxMul W K s.1 s.2

/-- Registered exact multiplier circuit with the same interface. -/
def exactMulCircuit (W : Nat) :
    SeqCircuit (BitVec W × BitVec W) (BitVec W × BitVec W) (BitVec (2 * W)) where
  init := (0, 0)
  next _ i := i
  out s := exactMul W s.1 s.2

/-- Uniform real-valued error bound for a `W`-bit truncated multiplier. -/
def truncMulErrorBound (W K : Nat) : ℝ :=
  (((2 ^ W + 2 ^ W) * 2 ^ K + 2 ^ (2 * K) : ℕ) : ℝ)

theorem truncMul_pointwise_error (W K : Nat) (a b : BitVec W) :
    |((approxMul W K a b).toNat : ℝ) - ((exactMul W a b).toNat : ℝ)|
      ≤ truncMulErrorBound W K := by
  have hz := approxMul_error_bound W K a b
  have hreal :
      |((approxMul W K a b).toNat : ℝ) - ((exactMul W a b).toNat : ℝ)|
        ≤ (((a.toNat + b.toNat) * 2 ^ K + 2 ^ (2 * K) : ℕ) : ℝ) := by
    exact_mod_cast hz
  have hsum :
      (((a.toNat + b.toNat) * 2 ^ K + 2 ^ (2 * K) : ℕ) : ℝ)
        ≤ truncMulErrorBound W K := by
    have ha : a.toNat < 2 ^ W := a.isLt
    have hb : b.toNat < 2 ^ W := b.isLt
    have hsum' : a.toNat + b.toNat ≤ 2 ^ W + 2 ^ W := by omega
    have hmul : (a.toNat + b.toNat) * 2 ^ K ≤ (2 ^ W + 2 ^ W) * 2 ^ K :=
      Nat.mul_le_mul_right _ hsum'
    have hle :
        (a.toNat + b.toNat) * 2 ^ K + 2 ^ (2 * K)
          ≤ (2 ^ W + 2 ^ W) * 2 ^ K + 2 ^ (2 * K) :=
      Nat.add_le_add_right hmul _
    dsimp [truncMulErrorBound]
    exact_mod_cast hle
  exact le_trans hreal hsum

@[simp]
theorem truncMulCircuit_eval_zero (W K : Nat)
    (inp : Nat → BitVec W × BitVec W) :
    (truncMulCircuit W K).eval inp 0 = approxMul W K (0 : BitVec W) (0 : BitVec W) :=
  rfl

@[simp]
theorem truncMulCircuit_eval_succ (W K : Nat)
    (inp : Nat → BitVec W × BitVec W) (t : Nat) :
    (truncMulCircuit W K).eval inp (t + 1) =
      approxMul W K (inp t).1 (inp t).2 := by
  rw [SeqCircuit.eval, SeqCircuit.run_succ]
  rfl

@[simp]
theorem exactMulCircuit_eval_zero (W : Nat)
    (inp : Nat → BitVec W × BitVec W) :
    (exactMulCircuit W).eval inp 0 = exactMul W (0 : BitVec W) (0 : BitVec W) :=
  rfl

@[simp]
theorem exactMulCircuit_eval_succ (W : Nat)
    (inp : Nat → BitVec W × BitVec W) (t : Nat) :
    (exactMulCircuit W).eval inp (t + 1) =
      exactMul W (inp t).1 (inp t).2 := by
  rw [SeqCircuit.eval, SeqCircuit.run_succ]
  rfl

/-- The registered truncated multiplier refines exact multiplication with the
uniform error bound `truncMulErrorBound W K`. -/
theorem truncMul_approxRefines (W K : Nat) :
    ApproxRefines
      (fun x : BitVec (2 * W) => (x.toNat : ℝ))
      (fun x : BitVec (2 * W) => (x.toNat : ℝ))
      (truncMulErrorBound W K)
      (truncMulCircuit W K) (exactMulCircuit W) := by
  intro inp t
  cases t with
  | zero =>
      simpa using truncMul_pointwise_error W K (0 : BitVec W) (0 : BitVec W)
  | succ t =>
      simpa using truncMul_pointwise_error W K (inp t).1 (inp t).2

end SilicaMine.Core

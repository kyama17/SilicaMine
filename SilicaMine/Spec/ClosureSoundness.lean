import SilicaMine.Core.CostRefinement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kernel-checked closure soundness (issue #74)

An **additive** extension of the frozen deadline-indexed cost-refinement API
(`SilicaMine.Core.CostRefines`).  Nothing in `SilicaMine/Core/` or the detector
library is edited, weakened or replaced; all declarations below live in this
module only.

The soundness content is two theorems:

* `costRefines_reveals_mutant` (F1): a mutant circuit `C` that meets its mutated
  goal `goal'` under `CostRefines`, is deadline-window-unique, and has a
  reachable gap witness exceeding `δ ≥ 0` **cannot** also meet the golden goal.
* `survivor_iff_no_witness` (F2): under the same hypotheses the mutant still
  meeting the golden contract is equivalent to the absence of a reachable
  zero-tolerance gap witness.

`closureClass` (F3) is a `Prop`-valued, witness-indexed classifier using
classical excluded middle on a Prop — **not** a `decide` over a frozen mutant
list.  `latencyRefines_reveals_mutant` (F4) is only a boundary witness: the
triangle-inequality contrapositive of the frozen `latencyRefines_weaken`, and
**not** the novelty core.  F5/F6 are concrete non-vacuity / necessity witnesses.

Classification: **REFORMALIZATION / kernel-checked artifact extension**.  No
mathematical novelty is claimed; the value is the *certainty* that the
classification is tied to refinement and gap witnesses.  No 2QBF, SMT,
`bv_decide`, `native_decide` or MetaM trusted tactic is in the TCB, and no
external faithfulness claim is made (issue #72 owns that).
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Core

/-! ## L1 — new definitions (frozen at G1) -/

/-- **Deadline-window witness uniqueness.**  At a reached event `evt inp t`,
    the observable of `C` inside the certified window `[t, t+D]` does not
    depend on which admissible witness `k ≤ D` is chosen.

    This is the missing checked primitive: `CostRefines` only asserts
    `∃ k ≤ D`, so two refinements of one circuit to two different goals may use
    different witnesses.  `closureSound_window_ambiguous_counterexample` (F6)
    shows the hypothesis is genuinely necessary. -/
def DeadlineWitnessUnique {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop) : Prop :=
  ∀ (inp : Nat → I) (t : Nat), evt inp t →
    ∀ k k' : Nat, k ≤ D → k' ≤ D →
      obs (C.eval inp (t + k)) = obs (C.eval inp (t + k'))

/-- **Reachable gap witness** at tolerance `δ`: a cycle `t` where `evt` holds
    and the mutated goal differs from the golden goal by more than `δ`. -/
def HasGapWitness {I : Type} (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ) (δ : ℝ) : Prop :=
  ∃ inp t, evt inp t ∧ |goal' inp t - goal inp t| > δ

/-- **Prop-valued, witness-indexed classification** of the mutant's relation
    to the golden specification.  `revealed` carries a gap witness; `tolerated`
    carries the absence of a gap plus a reachable difference; `equivalent`
    carries pointwise equality at every reached event.  This is NOT a
    computable classifier over a frozen mutant list (kill K3). -/
inductive BugClass {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ) (δ : ℝ) : Prop
  | revealed : HasGapWitness evt goal goal' δ → BugClass obs D C evt goal goal' δ
  | tolerated : ¬ HasGapWitness evt goal goal' δ →
      (∃ inp t, evt inp t ∧ goal inp t ≠ goal' inp t) →
      BugClass obs D C evt goal goal' δ
  | equivalent : (∀ inp t, evt inp t → goal inp t = goal' inp t) →
      BugClass obs D C evt goal goal' δ

/-! ## L2 — soundness theorems -/

/-- **F1 (novelty core).**  A deadline-window-unique mutant that refines its
    mutated goal and has a reachable gap exceeding `δ ≥ 0` cannot also refine
    the golden goal.  The two `CostRefines` witnesses are compared through
    `huniq`, forcing the goals to coincide at the reached event and
    contradicting the gap. -/
theorem costRefines_reveals_mutant {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (huniq : DeadlineWitnessUnique obs D C evt)
    (hgoalMut : CostRefines obs D C evt goal')
    (hgap : HasGapWitness evt goal goal' δ) :
    ¬ CostRefines obs D C evt goal := by
  intro hgoalGolden
  rcases hgap with ⟨inp, t, hevt, hgap⟩
  obtain ⟨k, hk, hkobs⟩ := hgoalGolden inp t hevt
  obtain ⟨k', hk', hk'obs⟩ := hgoalMut inp t hevt
  have heqobs : obs (C.eval inp (t + k)) = obs (C.eval inp (t + k')) :=
    huniq inp t hevt k k' hk hk'
  have heqgoal : goal inp t = goal' inp t := by linarith
  have hzero : |goal' inp t - goal inp t| = 0 := by
    rw [heqgoal, sub_self, abs_zero]
  linarith

/-- Supporting lemma: a `revealed` class is a refutation of the golden
    contract.  Additive glue used by the audit's kill chain. -/
theorem bugClass_revealed_not_refines {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (huniq : DeadlineWitnessUnique obs D C evt)
    (hgoalMut : CostRefines obs D C evt goal')
    (hg : HasGapWitness evt goal goal' δ) :
    ¬ CostRefines obs D C evt goal := by
  exact costRefines_reveals_mutant obs D C evt goal goal' δ hδ huniq hgoalMut hg

/-- **F2 (novelty core).**  The mutant still meeting the golden contract is
    equivalent to the absence of a reachable zero-tolerance gap witness.  The
    forward direction uses window uniqueness; the reverse direction reuses the
    mutant's own `CostRefines` witness and the absence of a gap. -/
theorem survivor_iff_no_witness {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ)
    (huniq : DeadlineWitnessUnique obs D C evt)
    (hgoalMut : CostRefines obs D C evt goal') :
    CostRefines obs D C evt goal ↔ ¬ HasGapWitness evt goal goal' 0 := by
  constructor
  · intro hgoal hgap
    rcases hgap with ⟨inp, t, hevt, hgap⟩
    obtain ⟨k, hk, hkobs⟩ := hgoal inp t hevt
    obtain ⟨k', hk', hk'obs⟩ := hgoalMut inp t hevt
    have heqobs := huniq inp t hevt k k' hk hk'
    have heqgoal : goal inp t = goal' inp t := by linarith
    have hzero : |goal' inp t - goal inp t| = 0 := by
      rw [heqgoal, sub_self, abs_zero]
    linarith
  · intro hno inp t hevt
    obtain ⟨k, hk, hkobs⟩ := hgoalMut inp t hevt
    have hle : |goal' inp t - goal inp t| ≤ 0 := by
      by_contra hpos
      exact hno ⟨inp, t, hevt, lt_of_not_ge hpos⟩
    have heq : goal' inp t = goal inp t := by
      have hzero : |goal' inp t - goal inp t| = 0 :=
        le_antisymm hle (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
    exact ⟨k, hk, by simpa [heq] using hkobs⟩

/-- **F3.**  Classify by witness existence using classical excluded middle
    (not a decision over an enumerated mutant list).  Weak by itself; its
    content is only in combination with F1/F2. -/
theorem closureClass {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ) (δ : ℝ) :
    BugClass obs D C evt goal goal' δ := by
  classical
  by_cases hg : HasGapWitness evt goal goal' δ
  · exact BugClass.revealed hg
  by_cases heq : ∀ inp t, evt inp t → goal inp t = goal' inp t
  · exact BugClass.equivalent heq
  · exact BugClass.tolerated hg (by
      push Not at heq
      exact heq)

/-- **F4 (BOUNDARY ONLY, NOT novelty).**  The triangle-inequality
    contrapositive of the frozen `latencyRefines_weaken`; recorded only to make
    kill criterion K4 observable. -/
theorem latencyRefines_reveals_mutant {S I O : Type} (obs : O → ℝ)
    (ε δ : ℝ) (l : Nat) (C : SeqCircuit S I O) (F G : StreamSpec I O)
    (h : LatencyRefines obs ε l C F)
    (hgap : ∃ inp t, |obs (F inp t) - obs (G inp t)| > ε + δ) :
    ¬ LatencyRefines obs δ l C G := by
  intro h'
  rcases hgap with ⟨inp, t, hgap⟩
  have h1 := h inp t
  have h2 := h' inp t
  have htri : |obs (F inp t) - obs (G inp t)|
      ≤ |obs (C.eval inp (t + l)) - obs (F inp t)| +
        |obs (C.eval inp (t + l)) - obs (G inp t)| := by
    calc
      |obs (F inp t) - obs (G inp t)|
          = |(obs (F inp t) - obs (C.eval inp (t + l))) +
              (obs (C.eval inp (t + l)) - obs (G inp t))| := by ring_nf
      _ ≤ |obs (F inp t) - obs (C.eval inp (t + l))| +
            |obs (C.eval inp (t + l)) - obs (G inp t)| := abs_add_le _ _
      _ = |obs (C.eval inp (t + l)) - obs (F inp t)| +
            |obs (C.eval inp (t + l)) - obs (G inp t)| := by
          rw [abs_sub_comm (obs (F inp t)) (obs (C.eval inp (t + l)))]
  linarith

/-! ## L3 — concrete non-vacuity / necessity witnesses -/

/-- Constant observation `1` at every cycle: the D = 3 window-unique witness. -/
def constOneCircuit : SeqCircuit ℝ Bool ℝ where
  init := 0
  next s _ := s
  out s := s + 1

@[simp] theorem constOneCircuit_run (inp : Nat → Bool) (t : Nat) :
    constOneCircuit.run inp t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [SeqCircuit.run_succ]
      change constOneCircuit.run inp t = 0
      exact ih

@[simp] theorem constOneCircuit_eval (inp : Nat → Bool) (t : Nat) :
    constOneCircuit.eval inp t = 1 := by
  rw [SeqCircuit.eval, constOneCircuit_run]
  simp [constOneCircuit]

/-- Observation `0` at cycle `0`, then `1` forever: window-ambiguous at D = 1. -/
def stepToOneCircuit : SeqCircuit ℝ Bool ℝ where
  init := 0
  next _ _ := 1
  out s := s

@[simp] theorem stepToOneCircuit_eval (inp : Nat → Bool) (t : Nat) :
    stepToOneCircuit.eval inp t = if t = 0 then 0 else 1 := by
  rw [SeqCircuit.eval]
  induction t with
  | zero => rfl
  | succ t ih =>
      cases t with
      | zero => rfl
      | succ t =>
          rw [SeqCircuit.run_succ]
          rfl

abbrev EvtB : (Nat → Bool) → Nat → Prop := fun _ _ => True
abbrev Evt0 : (Nat → Bool) → Nat → Prop := fun _ t => t = 0
abbrev Goal0 : (Nat → Bool) → Nat → ℝ := fun _ _ => 0
abbrev Goal1 : (Nat → Bool) → Nat → ℝ := fun _ _ => 1

/-- **F5 (non-vacuity, D = 3).**  A constant observation 1 is window-unique,
    meets the mutated goal 1, has gap `|1 - 0| = 1 > 1/2` at `t = 7`, and
    provably fails the golden goal 0. -/
theorem closureSound_revealed_nonvacuous :
    DeadlineWitnessUnique id 3 constOneCircuit EvtB ∧
    CostRefines id 3 constOneCircuit EvtB Goal1 ∧
    HasGapWitness EvtB Goal0 Goal1 (1 / 2 : ℝ) ∧
    ¬ CostRefines id 3 constOneCircuit EvtB Goal0 := by
  constructor
  · intro inp t _ k k' hk hk'
    simp
  constructor
  · intro inp t _
    refine ⟨0, by omega, ?_⟩
    simp
  constructor
  · refine ⟨fun _ => false, 7, trivial, ?_⟩
    norm_num
  · intro h
    obtain ⟨k, hk, hobs⟩ := h (fun _ => false) 7 trivial
    norm_num at hobs

/-- **F6 (necessity, D = 1).**  At the single event `t = 0` the circuit
    observes `0` at cycle `0` and `1` at cycle `1`, so it refines both goals
    with witnesses `k = 0` and `k = 1` despite a zero-tolerance gap witness.
    This refutes any mutant that drops `DeadlineWitnessUnique`. -/
theorem closureSound_window_ambiguous_counterexample :
    CostRefines id 1 stepToOneCircuit Evt0 Goal0 ∧
    CostRefines id 1 stepToOneCircuit Evt0 Goal1 ∧
    HasGapWitness Evt0 Goal0 Goal1 0 := by
  constructor
  · intro inp t ht
    subst t
    refine ⟨0, by omega, ?_⟩
    simp [stepToOneCircuit_eval]
  constructor
  · intro inp t ht
    subst t
    refine ⟨1, by omega, ?_⟩
    simp [stepToOneCircuit_eval]
  · refine ⟨fun _ => false, 0, rfl, ?_⟩
    norm_num

end SilicaMine.Spec

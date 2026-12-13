import SilicaMine.Spec.ClosureSoundness

/-!
# Vacuity witnesses for `kernel-closure-soundness` (issue #74)

Every hypothesis of F1/F2/F3 is instantiated at a concrete circuit.  Three
distinct circuits are used:

* `constOneCircuit` (D = 3, `EvtB`): constant observation 1, window-unique,
  meets mutated goal 1, gap `1 > 1/2`, fails golden goal 0 (F5).
* `stepToOneCircuit` (D = 1, `Evt0`): observes 0 at cycle 0 and 1 at cycle 1,
  so it refines *both* goals despite a zero-tolerance gap witness (F6).  Its
  window is therefore NOT unique — `DeadlineWitnessUnique` is non-vacuous and
  genuinely necessary.
* `pulseCircuit` (D = 3, `Evt0`): a NEW non-constant observation that is still
  window-unique at a sparse event — it observes 1 on cycles 0..3 and 0 from
  cycle 4 on.  This defuses K1 ("every window-unique witness is globally
  constant") with an explicit non-constant instance.

The reveal is derived through `costRefines_reveals_mutant` (window uniqueness
+ two existential witnesses + gap), not by a `norm_num` on the gap alone.
-/

set_option autoImplicit false

open SilicaMine.Core
namespace SilicaMine.Spec

/-! ## A non-constant, still window-unique reveal witness (K1) -/

/-- State `0,1,2,3,4,…` saturating at 4; output 1 while state < 4, else 0.
    The observation is non-constant globally (1 for t ≤ 3, 0 for t ≥ 4), but
    at the sparse event `Evt0` the D = 3 window `[0,3]` is constant. -/
def pulseCircuit : SeqCircuit Nat Bool ℝ where
  init := 0
  next s _ := if s < 3 then s + 1 else 4
  out s := if s < 4 then 1 else 0

theorem pulseCircuit_run (inp : Nat → Bool) (t : Nat) : pulseCircuit.run inp t = min t 4 := by
  induction t with
  | zero => simp [pulseCircuit]
  | succ t ih =>
      rw [SeqCircuit.run_succ, ih]
      by_cases ht : t < 3
      · have hmin : min t 4 = t := by omega
        simp [pulseCircuit, ht, hmin]
        omega
      · have ht' : 3 ≤ t := by omega
        have hmin : ¬ min t 4 < 3 := by omega
        simp [pulseCircuit, hmin]
        omega

@[simp] theorem pulseCircuit_eval (inp : Nat → Bool) (t : Nat) :
    pulseCircuit.eval inp t = if t < 4 then 1 else 0 := by
  rw [SeqCircuit.eval, pulseCircuit_run]
  by_cases ht : t < 4
  · have hmin : min t 4 = t := by omega
    simp [pulseCircuit, ht, hmin]
  · have ht' : 4 ≤ t := by omega
    have hmin : min t 4 = 4 := by omega
    simp [pulseCircuit, ht, hmin]

/-- The observation really is non-constant. -/
example : pulseCircuit.eval (fun _ => false) 0 ≠ pulseCircuit.eval (fun _ => false) 4 := by
  simp

/-- Yet the D = 3 window at the single event `t = 0` is unique. -/
theorem pulseUniq : DeadlineWitnessUnique id 3 pulseCircuit Evt0 := by
  intro inp t ht k k' hk hk'
  subst t
  have hk4 : k < 4 := by omega
  have hk'4 : k' < 4 := by omega
  simp [pulseCircuit_eval, hk4, hk'4]

theorem pulseMutRef : CostRefines id 3 pulseCircuit Evt0 Goal1 := by
  intro inp t ht
  subst t
  refine ⟨0, by omega, ?_⟩
  simp [pulseCircuit_eval]

theorem pulseGap : HasGapWitness Evt0 Goal0 Goal1 (1 / 2 : ℝ) := by
  refine ⟨fun _ => false, 0, rfl, ?_⟩
  norm_num

/-- F1 applied through the full kill chain at the non-constant witness. -/
example : ¬ CostRefines id 3 pulseCircuit Evt0 Goal0 :=
  costRefines_reveals_mutant id 3 pulseCircuit Evt0 Goal0 Goal1 (1 / 2 : ℝ)
    (by norm_num) pulseUniq pulseMutRef pulseGap

/-- The same refutation is also obtained through `bugClass_revealed_not_refines`. -/
example : ¬ CostRefines id 3 pulseCircuit Evt0 Goal0 :=
  bugClass_revealed_not_refines id 3 pulseCircuit Evt0 Goal0 Goal1 (1 / 2 : ℝ)
    (by norm_num) pulseUniq pulseMutRef pulseGap

/-- F2 at the non-constant witness: golden refinement fails iff a zero-tolerance
    gap exists; both sides are false here. -/
example : (CostRefines id 3 pulseCircuit Evt0 Goal0 ↔
    ¬ HasGapWitness Evt0 Goal0 Goal1 0) :=
  survivor_iff_no_witness id 3 pulseCircuit Evt0 Goal0 Goal1 pulseUniq pulseMutRef

example : HasGapWitness Evt0 Goal0 Goal1 0 := by
  rcases pulseGap with ⟨inp, t, he, hg⟩
  refine ⟨inp, t, he, ?_⟩
  norm_num [Goal0, Goal1] at hg ⊢

/-! ## F5 — constant observation, D = 3 window-unique reveal -/

/-- Window uniqueness is satisfiable (observation 1 at all four witness points). -/
theorem constUniq : DeadlineWitnessUnique id 3 constOneCircuit EvtB := by
  intro inp t _ k k' hk hk'
  simp

/-- The mutant meets its mutated goal `Goal1`. -/
theorem constMutRef : CostRefines id 3 constOneCircuit EvtB Goal1 :=
  closureSound_revealed_nonvacuous.2.1

/-- Gap `|1 - 0| = 1 > 1/2` at `t = 7`. -/
theorem constGap : HasGapWitness EvtB Goal0 Goal1 (1 / 2 : ℝ) :=
  closureSound_revealed_nonvacuous.2.2.1

/-- The reveal is obtained through F1 (huniq + both witnesses + gap), NOT by
    a `norm_num` on the gap alone. -/
example : ¬ CostRefines id 3 constOneCircuit EvtB Goal0 :=
  costRefines_reveals_mutant id 3 constOneCircuit EvtB Goal0 Goal1 (1 / 2 : ℝ)
    (by norm_num) constUniq constMutRef constGap

/-- F2 at F5: both sides false, so the iff holds non-vacuously. -/
example : (CostRefines id 3 constOneCircuit EvtB Goal0 ↔
    ¬ HasGapWitness EvtB Goal0 Goal1 0) :=
  survivor_iff_no_witness id 3 constOneCircuit EvtB Goal0 Goal1 constUniq constMutRef

example : HasGapWitness EvtB Goal0 Goal1 0 := by
  rcases constGap with ⟨inp, t, he, hg⟩
  refine ⟨inp, t, he, ?_⟩
  norm_num [Goal0, Goal1] at hg ⊢

/-- F3 is genuinely `revealed` at this witness (refutes the `decide`-frozen
    mutant): the `tolerated` and `equivalent` branches are impossible. -/
example : BugClass id 3 constOneCircuit EvtB Goal0 Goal1 (1 / 2 : ℝ) := by
  have hcls := closureClass id 3 constOneCircuit EvtB Goal0 Goal1 (1 / 2 : ℝ)
  cases hcls with
  | revealed hg => exact BugClass.revealed hg
  | tolerated hno hdiff => exact False.elim (hno constGap)
  | equivalent heq =>
      have h01 : (0 : ℝ) = 1 := heq (fun _ => false) 7 trivial
      norm_num at h01

/-! ## F6 — D = 1 window ambiguity forces the uniqueness hypothesis -/

example : stepToOneCircuit.eval (fun _ => false) 0 = 0 := by simp
example : stepToOneCircuit.eval (fun _ => false) 1 = 1 := by simp

/-- Both refinements hold at the single event despite the zero-tolerance gap. -/
theorem stepGoldenRef : CostRefines id 1 stepToOneCircuit Evt0 Goal0 :=
  closureSound_window_ambiguous_counterexample.1
theorem stepMutRef : CostRefines id 1 stepToOneCircuit Evt0 Goal1 :=
  closureSound_window_ambiguous_counterexample.2.1
theorem stepGap0 : HasGapWitness Evt0 Goal0 Goal1 0 :=
  closureSound_window_ambiguous_counterexample.2.2

/-- Window uniqueness FAILS at D = 1: witnesses k = 0 and k = 1 observe 0 and 1. -/
example : ¬ DeadlineWitnessUnique id 1 stepToOneCircuit Evt0 := by
  intro h
  have heq := h (fun _ => false) 0 rfl 0 1 (by omega) (by omega)
  norm_num [stepToOneCircuit_eval] at heq

/-- A reveal lemma that drops `huniq` would be false here: the golden
    refinement provably holds.  This is the concrete kill for mutant 1. -/
example : CostRefines id 1 stepToOneCircuit Evt0 Goal0 := stepGoldenRef

end SilicaMine.Spec

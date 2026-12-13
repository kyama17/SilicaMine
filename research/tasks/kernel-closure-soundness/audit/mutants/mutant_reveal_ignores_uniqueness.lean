/-
MUTANT (must be rejected): `costRefines_reveals_mutant` with the
`DeadlineWitnessUnique` hypothesis deleted.  The mutant assumes the golden and
mutated `CostRefines` witnesses pick the same cycle, i.e. their observations
coincide without justification.

KILL: `closureSound_window_ambiguous_counterexample` (F6, D = 1) exhibits a
circuit that refines both goals with witnesses k = 0 and k = 1 observing 0 and
1 respectively, so the assumed observation equality is false.  The kernel
rejects the `rfl` step that substitutes for the missing hypothesis (kill
criteria K1 and K4).
-/
import SilicaMine.Spec.ClosureSoundness

set_option autoImplicit false

open SilicaMine.Core
namespace SilicaMine.Spec.Mutants

theorem mutant_reveal_ignores_uniqueness {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hgoalMut : CostRefines obs D C evt goal')
    (hgap : HasGapWitness evt goal goal' δ) :
    ¬ CostRefines obs D C evt goal := by
  intro hgoalGolden
  rcases hgap with ⟨inp, t, hevt, hgap⟩
  obtain ⟨k, hk, hkobs⟩ := hgoalGolden inp t hevt
  obtain ⟨k', hk', hk'obs⟩ := hgoalMut inp t hevt
  -- MUTATION: no window uniqueness; assert the two witness observations
  -- coincide by reflexivity.  At the F6 witness they are 0 and 1.
  have heqobs : obs (C.eval inp (t + k)) = obs (C.eval inp (t + k')) := by
    exact rfl
  have heqgoal : goal inp t = goal' inp t := by linarith
  have hzero : |goal' inp t - goal inp t| = 0 := by
    rw [heqgoal, sub_self, abs_zero]
  linarith

end SilicaMine.Spec.Mutants

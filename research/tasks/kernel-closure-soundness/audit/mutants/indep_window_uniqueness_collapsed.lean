/-
INDEPENDENT MUTANT (contract-derived, must be rejected): replace
`DeadlineWitnessUnique` by a collapsed window predicate that only relates the
k = 0 witness to itself.  This is the "collapse the deadline window to a single
cycle" sabotage also exercised by the Python cross-check.

KILL: F6's D = 1 circuit observes 0 at k = 0 and 1 at k = 1, so the collapsed
predicate holds trivially while the real window uniqueness fails.  Restating
F1 for the collapsed hypothesis fails because it cannot compare the two
existential witnesses at k and k'.
-/
import SilicaMine.Spec.ClosureSoundness

set_option autoImplicit false

open SilicaMine.Core
namespace SilicaMine.Spec.Mutants

def DeadlineWitnessUniqueMut {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop) : Prop :=
  ∀ inp t, evt inp t → obs (C.eval inp (t + 0)) = obs (C.eval inp (t + 0))

theorem indep_window_uniqueness_collapsed {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (huniq : DeadlineWitnessUniqueMut obs D C evt)
    (hgoalMut : CostRefines obs D C evt goal')
    (hgap : HasGapWitness evt goal goal' δ) :
    ¬ CostRefines obs D C evt goal := by
  intro hgoalGolden
  rcases hgap with ⟨inp, t, hevt, hgap⟩
  obtain ⟨k, hk, hkobs⟩ := hgoalGolden inp t hevt
  obtain ⟨k', hk', hk'obs⟩ := hgoalMut inp t hevt
  -- The collapsed hypothesis only knows k = 0 = k'.
  have heqobs : obs (C.eval inp (t + k)) = obs (C.eval inp (t + k')) := by
    exact huniq inp t hevt
  have heqgoal : goal inp t = goal' inp t := by linarith
  have hzero : |goal' inp t - goal inp t| = 0 := by
    rw [heqgoal, sub_self, abs_zero]
  linarith

end SilicaMine.Spec.Mutants

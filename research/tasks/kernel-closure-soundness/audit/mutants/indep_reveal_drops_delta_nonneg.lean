-- Stage 4 independent reviewer mutant (authored from contract.json only).
-- Buggy reading: the nonnegativity hypothesis hδ : 0 ≤ δ is dropped from
-- costRefines_reveals_mutant.  The contract's statement_note records that hδ
-- is precisely what makes |goal' - goal| > δ contradictory once window
-- uniqueness forces the two goals equal at the reached event.  Without hδ a
-- negative tolerance makes the "gap" trivial, so the reveal conclusion is
-- false and this file MUST fail to typecheck.
import SilicaMine.Spec.ClosureSoundness

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Core

theorem indep_reveal_drops_delta_nonneg
    {S I O : Type} (obs : O → ℝ) (D : Nat) (C : SeqCircuit S I O)
    (evt : (Nat → I) → Nat → Prop) (goal goal' : (Nat → I) → Nat → ℝ)
    (δ : ℝ)
    (huniq : DeadlineWitnessUnique obs D C evt)
    (hgoalMut : CostRefines obs D C evt goal')
    (hgap : HasGapWitness evt goal goal' δ) :
    ¬ CostRefines obs D C evt goal := by
  intro hgoal
  rcases hgap with ⟨inp, t, hevt, hgapval⟩
  rcases hgoalMut inp t hevt with ⟨k', hk', hobs'⟩
  rcases hgoal inp t hevt with ⟨k, hk, hobs⟩
  have hwin := huniq inp t hevt k k' hk hk'
  have hgeq : goal inp t = goal' inp t := by
    rw [← hobs, hwin, hobs']
  have hzero : |goal' inp t - goal inp t| = 0 := by
    rw [hgeq, sub_self, abs_zero]
  rw [hzero] at hgapval
  -- hgapval : 0 > δ; with no hδ : 0 ≤ δ this is not contradictory.
  linarith

end SilicaMine.Spec

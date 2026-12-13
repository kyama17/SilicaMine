/-
MUTANT (must be rejected): `survivor_iff_no_witness` with the `hgoalMut`
hypothesis deleted, claiming the iff for an arbitrary circuit C.

KILL: at `constOneCircuit` with `goal = Goal1`, `goal' = Goal0` (D = 3), the
golden refinement holds while a zero-tolerance gap witness exists, so the iff
is false; F1's kill chain needs the mutant-refinement witness to compare.  The
kernel rejects the fabricated `CostRefines` witness in the reverse direction.
-/
import SilicaMine.Spec.ClosureSoundness

set_option autoImplicit false

open SilicaMine.Core
namespace SilicaMine.Spec.Mutants

theorem mutant_survivor_drops_mutant_refinement {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ)
    (huniq : DeadlineWitnessUnique obs D C evt) :
    CostRefines obs D C evt goal ↔ ¬ HasGapWitness evt goal goal' 0 := by
  constructor
  · intro hgoal hgap
    rcases hgap with ⟨inp, t, hevt, hgap⟩
    obtain ⟨k, hk, hkobs⟩ := hgoal inp t hevt
    -- No hgoalMut: fabricate the mutant's observation equality.
    have hk'obs : obs (C.eval inp (t + 0)) = goal' inp t := by
      rfl
    have heqobs : obs (C.eval inp (t + k)) = obs (C.eval inp (t + 0)) :=
      huniq inp t hevt k 0 hk (by omega)
    have heqgoal : goal inp t = goal' inp t := by linarith
    have hzero : |goal' inp t - goal inp t| = 0 := by
      rw [heqgoal, sub_self, abs_zero]
    linarith
  · intro hno inp t hevt
    -- No mutant refinement witness to reuse: invent one at k = 0.
    exact ⟨0, by omega, by rfl⟩

end SilicaMine.Spec.Mutants

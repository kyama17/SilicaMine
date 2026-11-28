import SilicaMine.Approx.MXFP8

open SilicaMine.Approx

-- Mutant: corrupt the factored dot product by dropping one of the shared E8M0 scales.
-- The specification `mxBlockDot = buggyFactoredDot` MUST FAIL to prove (mutant killed).
noncomputable def buggyFactoredDot {k : Nat} (a b : MXBlock k) : ℝ :=
  e8m0ToReal a.scale * fp8Dot a.elems b.elems

theorem mutant_should_fail {k : Nat} (a b : MXBlock k) :
    mxBlockDot a b = buggyFactoredDot a b := by
  rw [mxBlockDot_eq_factored]
  unfold mxFactoredDot buggyFactoredDot
  ring

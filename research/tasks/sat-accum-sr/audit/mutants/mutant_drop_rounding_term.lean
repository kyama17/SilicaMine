import SilicaMine.Approx.SaturatingAccum

/-!
# Mutant 4 (MUST FAIL): an error bound without the rounding term

A plausible accounting bug: attributing the whole accumulator error to
saturation only, and forgetting the per-cycle rounding contribution
`activeFires * ε_r`.

The mutant asserts the stronger bound with the rounding term removed.  The
tightness witness of the specification refutes it (two firing beats with
rounding perturbation `1 / 2` give error `1` while no saturation penalty is
paid), so this file must be rejected by the type checker.
-/

namespace SilicaMine.Approx

/-- Mutant claim: the error needs no rounding term at all.  (FALSE) -/
theorem satAcc_error_bound_no_rounding (M ε_r : ℝ) (hM : 0 ≤ M)
    (inp : Nat → SatBeat) (hr : ∀ k, |(inp k).r| ≤ ε_r) (t : Nat) :
    |satAccRun M inp t - exactAccRun inp t| ≤ overflowPenalty M inp t := by
  have h := satAcc_error_bound M ε_r hM inp hr t
  -- Dropping `activeFires * ε_r` requires it to be nonpositive, which the
  -- hypotheses do not provide.
  linarith

end SilicaMine.Approx

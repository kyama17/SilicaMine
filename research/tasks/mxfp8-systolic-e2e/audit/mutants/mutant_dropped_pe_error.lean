import SilicaMine.Approx.MXFP8Systolic

/-!
# Mutant: PE arithmetic error dropped from the bound

This mutant keeps the MXFP8 block-scale term but tightens the right-hand side
below the true single-beat error by omitting the local PE arithmetic error
`εpe` (with `0 < εpe`).  The proof tries to derive the stronger bound from the
correct `mxfp8_pe_beat_error_uniform`, which necessarily retains the `+ εpe`
term, so this file MUST FAIL `lake env lean`.
-/

open SilicaMine.Approx

namespace MutantDroppedPeError

theorem bound_without_pe_error {k : Nat} (mac : ℝ → ℝ → ℝ → ℝ)
    (a b : MXBlock k) (u v : Fin k → ℝ) (acc : ℝ)
    (Ma Mb εa εb εpe Sa Sb : ℝ)
    (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) (hεa : 0 ≤ εa) (hεb : 0 ≤ εb)
    (hεpe : 0 < εpe)
    (hSa : e8m0ToReal a.scale ≤ Sa) (hSb : e8m0ToReal b.scale ≤ Sb)
    (hmac : ∀ acc x w : ℝ, |peLocalError mac acc x w| ≤ εpe)
    (hu : ∀ i : Fin k, |u i| ≤ e8m0ToReal a.scale * Ma)
    (hv : ∀ i : Fin k, |v i| ≤ e8m0ToReal b.scale * Mb)
    (ha : ∀ i : Fin k, |mxElemToReal a i - u i| ≤ e8m0ToReal a.scale * εa)
    (hb : ∀ i : Fin k, |mxElemToReal b i - v i| ≤ e8m0ToReal b.scale * εb) :
    |mac acc (mxBlockDot a b) 1 - (acc + ∑ i : Fin k, u i * v i)| ≤
      (k : ℝ) * (e8m0ToReal a.scale * e8m0ToReal b.scale) *
        (εa * Mb + Ma * εb + εa * εb) := by
  have h := mxfp8_pe_beat_error_uniform mac a b u v acc Ma Mb εa εb εpe Sa Sb
    hMa hMb hεa hεb (le_of_lt hεpe) hSa hSb hmac hu hv ha hb
  have hle :
      (k : ℝ) * (e8m0ToReal a.scale * e8m0ToReal b.scale) *
          (εa * Mb + Ma * εb + εa * εb) ≤
        (k : ℝ) * (Sa * Sb) * (εa * Mb + Ma * εb + εa * εb) := by
    have hbr : 0 ≤ εa * Mb + Ma * εb + εa * εb := by
      have h1 : 0 ≤ εa * Mb := mul_nonneg hεa hMb
      have h2 : 0 ≤ Ma * εb := mul_nonneg hMa hεb
      have h3 : 0 ≤ εa * εb := mul_nonneg hεa hεb
      linarith
    have hscale : e8m0ToReal a.scale * e8m0ToReal b.scale ≤ Sa * Sb := by
      have ha0 : 0 ≤ e8m0ToReal a.scale := le_of_lt (e8m0ToReal_pos a.scale)
      have hb0 : 0 ≤ e8m0ToReal b.scale := le_of_lt (e8m0ToReal_pos b.scale)
      exact mul_le_mul hSa hSb hb0 (le_trans ha0 hSa)
    have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hk) hbr
  unfold peStepErr at h
  linarith

end MutantDroppedPeError

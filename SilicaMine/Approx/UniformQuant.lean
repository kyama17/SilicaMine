import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SilicaMine.Core.BitVecExt

/-!
# Uniform quantization and its error bounds

This file connects the bit-level `BitVec B` representation used by hardware
to the signed integer / real-valued semantics used by numerical analysis.

A uniform quantizer with (positive) step size `s` maps a real number `x` to
`round(x / s) * s`, where `round` is round-to-nearest with ties resolved
upwards.  The resulting error is at most half a step.  The resulting integer
code is then saturated to the signed `B`-bit range and encoded with
`BitVec.ofInt`, which gives the actual hardware representation.
-/

namespace SilicaMine.Approx

noncomputable section

/-- Round a real number to the nearest integer (ties go towards `+∞`). -/
def roundToInt (x : ℝ) : ℤ := Int.floor (x + 1 / 2)

/-- Round-to-nearest has error at most `1 / 2`. -/
theorem roundToInt_error (x : ℝ) :
    |(roundToInt x : ℝ) - x| ≤ 1 / 2 := by
  unfold roundToInt
  have hlow : ((Int.floor (x + 1 / 2) : ℤ) : ℝ) ≤ x + 1 / 2 :=
    Int.floor_le (x + 1 / 2)
  have hhigh : x + 1 / 2 < ((Int.floor (x + 1 / 2) : ℤ) : ℝ) + 1 :=
    Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

/-- If `r` lies in `[lo, hi]` then its round-to-nearest integer does too. -/
theorem roundToInt_mem {lo hi : ℤ} {r : ℝ} (hlo : (lo : ℝ) ≤ r) (hhi : r ≤ hi) :
    lo ≤ roundToInt r ∧ roundToInt r ≤ hi := by
  constructor
  · by_contra hlt
    have hlt' : roundToInt r < lo := by omega
    unfold roundToInt at hlt'
    rw [Int.floor_lt] at hlt'
    linarith
  · unfold roundToInt
    have hlt : r + 1 / 2 < ((hi + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hfloor : Int.floor (r + 1 / 2) < hi + 1 := Int.floor_lt.mpr hlt
    omega

/-- Uniform quantization of a real value with step `s`. -/
def quantize (s x : ℝ) : ℝ := s * (roundToInt (x / s) : ℝ)

/-- The fundamental uniform-quantization error bound: rounding to a grid of
spacing `s` changes the value by at most `s / 2`. -/
theorem uniform_quant_error_bound (s x : ℝ) (hs : 0 < s) :
    |quantize s x - x| ≤ s / 2 := by
  unfold quantize
  set r : ℝ := x / s
  have hx : x = s * r := by
    rw [show r = x / s from rfl]
    field_simp
  have herr := roundToInt_error r
  have hrewrite :
      s * (roundToInt r : ℝ) - x =
        s * ((roundToInt r : ℝ) - r) := by
    rw [hx]
    ring
  rw [hrewrite, abs_mul, abs_of_pos hs]
  nlinarith [herr]

/-! ### Signed bit-vector codes -/

/-- Signed value of a `B`-bit two's-complement code. -/
def signedCode {B : Nat} (c : BitVec B) : ℤ := c.toInt

/-- Real-valued dequantization of a signed `B`-bit code. -/
def dequantize {B : Nat} (s : ℝ) (c : BitVec B) : ℝ := s * (c.toInt : ℝ)

/-- Smallest signed `B`-bit code. -/
def loCode (B : Nat) : ℤ := -(2 : ℤ) ^ (B - 1)

/-- Largest signed `B`-bit code. -/
def hiCode (B : Nat) : ℤ := (2 : ℤ) ^ (B - 1) - 1

/-- Saturate an integer to the signed `B`-bit range. -/
def clampCode (B : Nat) (z : ℤ) : ℤ := max (loCode B) (min (hiCode B) z)

/-- Quantize a real value and encode it as a signed `B`-bit two's-complement
word, saturating values outside the representable range. -/
def quantizeCode (B : Nat) (s x : ℝ) : BitVec B :=
  BitVec.ofInt B (clampCode B (roundToInt (x / s)))

/-- Real value of the saturated `B`-bit quantization of `x`. -/
def quantizeSigned (B : Nat) (s x : ℝ) : ℝ := dequantize s (quantizeCode B s x)

theorem clampCode_eq_self (B : Nat) {z : ℤ} (hlo : loCode B ≤ z) (hhi : z ≤ hiCode B) :
    clampCode B z = z := by
  unfold clampCode
  rw [min_eq_right hhi, max_eq_right hlo]

/-- When `x / s` lies inside the signed `B`-bit range, saturation is inactive. -/
theorem clampCode_roundToInt_eq_self (B : Nat) (s x : ℝ) (_hB : 0 < B) (hs : 0 < s)
    (hlo : ((loCode B : ℤ) : ℝ) * s ≤ x)
    (hhi : x ≤ ((hiCode B : ℤ) : ℝ) * s) :
    clampCode B (roundToInt (x / s)) = roundToInt (x / s) := by
  apply clampCode_eq_self
  · have hrlo : ((loCode B : ℤ) : ℝ) ≤ x / s := by
      rw [le_div_iff₀ hs]
      simpa [mul_comm] using hlo
    have hrhi : x / s ≤ ((hiCode B : ℤ) : ℝ) := by
      rw [div_le_iff₀ hs]
      simpa [mul_comm] using hhi
    exact (roundToInt_mem hrlo hrhi).1
  · have hrlo : ((loCode B : ℤ) : ℝ) ≤ x / s := by
      rw [le_div_iff₀ hs]
      simpa [mul_comm] using hlo
    have hrhi : x / s ≤ ((hiCode B : ℤ) : ℝ) := by
      rw [div_le_iff₀ hs]
      simpa [mul_comm] using hhi
    exact (roundToInt_mem hrlo hrhi).2

/-- Dequantizing the saturated bit-vector code recovers uniform quantization. -/
theorem dequantize_quantizeCode (B : Nat) (s x : ℝ) (hB : 0 < B) (hs : 0 < s)
    (hlo : ((loCode B : ℤ) : ℝ) * s ≤ x)
    (hhi : x ≤ ((hiCode B : ℤ) : ℝ) * s) :
    dequantize s (quantizeCode B s x) = quantize s x := by
  have hclamp := clampCode_roundToInt_eq_self B s x hB hs hlo hhi
  have hround := roundToInt_mem
    (show ((loCode B : ℤ) : ℝ) ≤ x / s by
      rw [le_div_iff₀ hs]
      simpa [mul_comm] using hlo)
    (show x / s ≤ ((hiCode B : ℤ) : ℝ) by
      rw [div_le_iff₀ hs]
      simpa [mul_comm] using hhi)
  have hbelow : roundToInt (x / s) < (2 : ℤ) ^ (B - 1) := by
    have hhi' : roundToInt (x / s) ≤ (2 : ℤ) ^ (B - 1) - 1 := by
      simpa [hiCode] using hround.2
    linarith
  unfold dequantize quantizeCode quantize
  rw [hclamp]
  rw [BitVec.toInt_ofInt_eq_self hB (by simpa [loCode] using hround.1) hbelow]

/-- `B`-bit saturated round-to-nearest quantization obeys the same half-step
error bound as the ideal real quantizer, provided the input is inside the
representable signed range. -/
theorem quantizeSigned_error_bound (B : Nat) (s x : ℝ) (hB : 0 < B) (hs : 0 < s)
    (hlo : ((loCode B : ℤ) : ℝ) * s ≤ x)
    (hhi : x ≤ ((hiCode B : ℤ) : ℝ) * s) :
    |quantizeSigned B s x - x| ≤ s / 2 := by
  rw [quantizeSigned, dequantize_quantizeCode B s x hB hs hlo hhi]
  exact uniform_quant_error_bound s x hs

/-- Error bound for 4-bit signed (INT4) quantization. -/
theorem int4_quant_error_bound (s x : ℝ) (hs : 0 < s)
    (hlo : -(8 : ℝ) * s ≤ x) (hhi : x ≤ 7 * s) :
    |quantizeSigned 4 s x - x| ≤ s / 2 := by
  apply quantizeSigned_error_bound 4 s x (by norm_num) hs
  · norm_num [loCode]
    linarith
  · norm_num [hiCode]
    linarith

/-- Error bound for 8-bit signed (INT8) quantization. -/
theorem int8_quant_error_bound (s x : ℝ) (hs : 0 < s)
    (hlo : -(128 : ℝ) * s ≤ x) (hhi : x ≤ 127 * s) :
    |quantizeSigned 8 s x - x| ≤ s / 2 := by
  apply quantizeSigned_error_bound 8 s x (by norm_num) hs
  · norm_num [loCode]
    linarith
  · norm_num [hiCode]
    linarith

/-! ### Dot products -/

/-- Quantized dot product error for arbitrary vector length `N`.

If every entry of `x` is bounded by `Mx` and every entry of `y` by `My`,
then rounding the entries to grids of spacing `s` and `t` respectively
changes the dot product by at most

`N * ((s / 2) * My + Mx * (t / 2) + (s / 2) * (t / 2))`.
-/
theorem quant_dot_product_error_bound (N : Nat) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (x y : Fin N → ℝ) (Mx My : ℝ)
    (hx : ∀ i, |x i| ≤ Mx) (hy : ∀ i, |y i| ≤ My) :
    |(∑ i : Fin N, quantize s (x i) * quantize t (y i)) -
        (∑ i : Fin N, x i * y i)|
      ≤ (N : ℝ) * ((s / 2) * My + Mx * (t / 2) + (s / 2) * (t / 2)) := by
  set E : ℝ := (s / 2) * My + Mx * (t / 2) + (s / 2) * (t / 2)
  have hterm : ∀ i : Fin N,
      |quantize s (x i) * quantize t (y i) - x i * y i| ≤ E := by
    intro i
    set qx := quantize s (x i)
    set qy := quantize t (y i)
    set dx := qx - x i
    set dy := qy - y i
    have hdx : |dx| ≤ s / 2 := uniform_quant_error_bound s (x i) hs
    have hdy : |dy| ≤ t / 2 := uniform_quant_error_bound t (y i) ht
    have hdxnonneg : 0 ≤ |dx| := abs_nonneg _
    have hdynonneg : 0 ≤ |dy| := abs_nonneg _
    have hsnonneg : 0 ≤ s / 2 := by positivity
    have htnonneg : 0 ≤ t / 2 := by positivity
    have hMx : 0 ≤ Mx := le_trans (abs_nonneg (x i)) (hx i)
    have h1 : |dx| * |y i| ≤ (s / 2) * My :=
      mul_le_mul hdx (hy i) (abs_nonneg _) hsnonneg
    have h2 : |x i| * |dy| ≤ Mx * (t / 2) :=
      mul_le_mul (hx i) hdy (abs_nonneg _) hMx
    have h3 : |dx| * |dy| ≤ (s / 2) * (t / 2) :=
      mul_le_mul hdx hdy hdynonneg hsnonneg
    have hdecomp :
        qx * qy - x i * y i = dx * y i + x i * dy + dx * dy := by
      unfold dx dy
      ring
    have htri : |dx * y i + x i * dy + dx * dy| ≤
        |dx| * |y i| + |x i| * |dy| + |dx| * |dy| := by
      calc
        |dx * y i + x i * dy + dx * dy|
            ≤ |dx * y i + x i * dy| + |dx * dy| :=
          abs_add_le (dx * y i + x i * dy) (dx * dy)
        _ ≤ (|dx * y i| + |x i * dy|) + |dx * dy| := by
          have hsplit : |dx * y i + x i * dy| ≤ |dx * y i| + |x i * dy| :=
            abs_add_le (dx * y i) (x i * dy)
          linarith
        _ = |dx| * |y i| + |x i| * |dy| + |dx| * |dy| := by
          rw [abs_mul, abs_mul, abs_mul]
    rw [hdecomp]
    calc
      |dx * y i + x i * dy + dx * dy|
          ≤ |dx| * |y i| + |x i| * |dy| + |dx| * |dy| := htri
      _ ≤ (s / 2) * My + Mx * (t / 2) + (s / 2) * (t / 2) := by
        linarith
      _ = E := rfl
  calc
    |(∑ i : Fin N, quantize s (x i) * quantize t (y i)) -
        (∑ i : Fin N, x i * y i)|
        = |∑ i : Fin N,
            (quantize s (x i) * quantize t (y i) - x i * y i)| := by
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin N,
          |quantize s (x i) * quantize t (y i) - x i * y i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, E := Finset.sum_le_sum (fun i _ => hterm i)
    _ = (N : ℝ) * E := by
      simp
    _ = (N : ℝ) * ((s / 2) * My + Mx * (t / 2) + (s / 2) * (t / 2)) := rfl

end

end SilicaMine.Approx

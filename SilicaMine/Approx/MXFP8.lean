import SilicaMine.Approx.FP8
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MXFP8: block-scaled FP8 arithmetic and its error analysis

Microscaling (MX) formats attach one shared power-of-two scale to a block of
low-precision elements.  In MXFP8 the scale is an unsigned 8-bit E8M0 exponent
field and every element is an FP8 E4M3 word.  This file gives the real-valued
semantics of such blocks, shows that the shared scale factors out of the inner
dot product, and derives the corresponding rounding-error bounds.

The E8M0 field `s` is interpreted as `2^(s - 127)`.  Consequently multiplying
two scales adds their (unbiased) exponents; the bit-vector addition `s + t`
would wrap modulo `256` and is therefore not used for the law.

For a block of size `k` we write the quantized block-scaled entries as
`e8m0ToReal s * fp8ToReal q_i`.  Factoring the common scale out of the
`k`-term inner FP8 dot product is exact; the interesting error is the FP8
rounding of the mantissas, which is analysed both per element and for whole
(possibly tiled) dot products.

The final theorem, `mx_outlier_scale_coupling`, records the key drawback of a
single shared exponent: if one outlier forces a larger E8M0 exponent, then the
quantization step of *every* other element in the block is multiplied by the
same factor `e8m0ToReal s_new / e8m0ToReal s_old`.
-/

namespace SilicaMine.Approx

noncomputable section

/-! ### E8M0 scales -/

/-- Real value of an E8M0 scale word: `2^(exponent - 127)`. -/
def e8m0ToReal (s : BitVec 8) : ℝ := (2 : ℝ) ^ ((s.toNat : ℤ) - 127)

/-- Every E8M0 scale denotes a strictly positive real number. -/
theorem e8m0ToReal_pos (s : BitVec 8) : 0 < e8m0ToReal s := by
  unfold e8m0ToReal
  exact zpow_pos (by norm_num) _

/-- Exponent addition law for E8M0 scales: multiplying two scales adds their
unbiased exponents. -/
theorem e8m0ToReal_mul (s t : BitVec 8) :
    e8m0ToReal s * e8m0ToReal t =
      (2 : ℝ) ^ (((s.toNat : ℤ) - 127) + ((t.toNat : ℤ) - 127)) := by
  unfold e8m0ToReal
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Exponent subtraction law for E8M0 scales: a scale ratio is the power of
two of the unbiased-exponent difference. -/
theorem e8m0ToReal_div (s t : BitVec 8) :
    e8m0ToReal s / e8m0ToReal t =
      (2 : ℝ) ^ ((s.toNat : ℤ) - (t.toNat : ℤ)) := by
  unfold e8m0ToReal
  rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  ring

/-! ### Blocks, elements and dot products -/

/-- An MXFP8 block of `k` elements: one shared E8M0 scale and `k` FP8 E4M3
payload words. -/
structure MXBlock (k : Nat) where
  /-- The shared E8M0 block scale. -/
  scale : BitVec 8
  /-- The `k` FP8 E4M3 element payloads. -/
  elems : Fin k → BitVec 8

/-- Real value of element `i` of a block-scaled `k`-vector. -/
def mxElemToReal {k : Nat} (b : MXBlock k) (i : Fin k) : ℝ :=
  e8m0ToReal b.scale * fp8ToReal (b.elems i)

/-- Inner FP8 dot product of two payload vectors. -/
def fp8Dot {k : Nat} (x y : Fin k → BitVec 8) : ℝ :=
  ∑ i : Fin k, fp8ToReal (x i) * fp8ToReal (y i)

/-- Block-scaled MXFP8 dot product of two blocks. -/
def mxBlockDot {k : Nat} (a b : MXBlock k) : ℝ :=
  ∑ i : Fin k, mxElemToReal a i * mxElemToReal b i

/-- The same dot product with the two shared scales factored out of the
sum. -/
def mxFactoredDot {k : Nat} (a b : MXBlock k) : ℝ :=
  e8m0ToReal a.scale * e8m0ToReal b.scale * fp8Dot a.elems b.elems

/-- Tiled multi-block dot product: `B` independent blocks of size `k`. -/
def mxMultiBlockDot {B k : Nat} (a b : Fin B → MXBlock k) : ℝ :=
  ∑ j : Fin B, mxBlockDot (a j) (b j)

/-- Shared-exponent factoring is exact: the block dot product equals the
factored form with the two E8M0 scales outside the inner FP8 sum. -/
theorem mxBlockDot_eq_factored {k : Nat} (a b : MXBlock k) :
    mxBlockDot a b = mxFactoredDot a b := by
  unfold mxBlockDot mxFactoredDot mxElemToReal fp8Dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-! ### Per-element quantization error under a shared scale -/

/-- Quantization step at FP8 exponent field `e` under the shared E8M0 scale
`s`.  This is the spacing of adjacent E4M3 values after the block scale is
applied, and is proportional to `e8m0ToReal s`. -/
def mxStep (s : BitVec 8) (e : Nat) : ℝ := e8m0ToReal s * fp8ULP e

/-- Per-element MXFP8 rounding error under a shared block scale.

The real input `x` is first divided by the shared scale `e8m0ToReal s`, then
rounded to the E4M3 binade with exponent field `e`.  The hypotheses say that
the scaled value lies in that binade.  Rounding the mantissa perturbs the
original value by at most `x / 16`, exactly as in the un-scaled FP8 case: the
shared scale cancels because it is a common positive factor. -/
theorem mx_block_quant_error_bound (s : BitVec 8) (e : Nat)
    (he1 : 1 ≤ e) (he2 : e ≤ 14) (x : ℝ)
    (hlo : e8m0ToReal s * fp8Scale e ≤ x)
    (hhi : x ≤ e8m0ToReal s * (2 * fp8Scale e - fp8ULP e)) :
    let m : ℤ := roundToInt ((x / e8m0ToReal s - fp8Scale e) / fp8ULP e)
    |e8m0ToReal s * fp8ToReal (fp8OfExpMant e m.toNat) - x| ≤ x / 16 := by
  dsimp only
  set S : ℝ := e8m0ToReal s with hSdef
  have hS : 0 < S := by
    rw [hSdef]
    exact e8m0ToReal_pos s
  have hlo' : fp8Scale e ≤ x / S := by
    rw [le_div_iff₀ hS]
    simpa [hSdef, mul_comm] using hlo
  have hhi' : x / S ≤ 2 * fp8Scale e - fp8ULP e := by
    rw [div_le_iff₀ hS]
    simpa [hSdef, mul_comm] using hhi
  have hbound := fp8_e4m3_round_error_bound e he1 he2 (x / S) hlo' hhi'
  set m : ℤ := roundToInt ((x / S - fp8Scale e) / fp8ULP e) with hm
  have hbound' : |fp8ToReal (fp8OfExpMant e m.toNat) - x / S| ≤ (x / S) / 16 := by
    simpa [hm] using hbound
  have hdecomp : S * fp8ToReal (fp8OfExpMant e m.toNat) - x =
      S * (fp8ToReal (fp8OfExpMant e m.toNat) - x / S) := by
    rw [mul_sub, mul_div_cancel₀ x (ne_of_gt hS)]
  rw [hdecomp, abs_mul, abs_of_pos hS]
  have hstep :
      S * |fp8ToReal (fp8OfExpMant e m.toNat) - x / S| ≤
        S * ((x / S) / 16) :=
    mul_le_mul_of_nonneg_left hbound' (le_of_lt hS)
  have hfinal : S * ((x / S) / 16) = x / 16 := by
    field_simp
  linarith

/-! ### Block-coupled dot-product error -/

/-- Block-coupled error bound for a `k`-element MXFP8 dot product.

The true vectors are `u` and `v`.  The quantized block entries differ from
them by at most `e8m0ToReal a.scale * εa` and `e8m0ToReal b.scale * εb`
respectively, and the true entries are bounded by
`e8m0ToReal a.scale * Ma` and `e8m0ToReal b.scale * Mb`.  Since all `k`
elements share one scale per block, the total dot-product error is at most
`k * (e8m0ToReal a.scale * e8m0ToReal b.scale) * (εa*Mb + Ma*εb + εa*εb)`. -/
theorem mx_block_dot_error_bound {k : Nat} (a b : MXBlock k)
    (u v : Fin k → ℝ) (Ma Mb εa εb : ℝ)
    (hMa : 0 ≤ e8m0ToReal a.scale * Ma)
    (hMb : 0 ≤ e8m0ToReal b.scale * Mb)
    (hεa : 0 ≤ e8m0ToReal a.scale * εa)
    (hεb : 0 ≤ e8m0ToReal b.scale * εb)
    (hu : ∀ i, |u i| ≤ e8m0ToReal a.scale * Ma)
    (hv : ∀ i, |v i| ≤ e8m0ToReal b.scale * Mb)
    (ha : ∀ i, |mxElemToReal a i - u i| ≤ e8m0ToReal a.scale * εa)
    (hb : ∀ i, |mxElemToReal b i - v i| ≤ e8m0ToReal b.scale * εb) :
    |mxBlockDot a b - ∑ i : Fin k, u i * v i| ≤
      (k : ℝ) * (e8m0ToReal a.scale * e8m0ToReal b.scale) *
        (εa * Mb + Ma * εb + εa * εb) := by
  set Sa : ℝ := e8m0ToReal a.scale with hSa
  set Sb : ℝ := e8m0ToReal b.scale with hSb
  have hSan : 0 ≤ Sa := by
    rw [hSa]
    exact le_of_lt (e8m0ToReal_pos a.scale)
  have hSbn : 0 ≤ Sb := by
    rw [hSb]
    exact le_of_lt (e8m0ToReal_pos b.scale)
  have hMan : 0 ≤ Sa * Ma := by simpa [hSa] using hMa
  have hMbn : 0 ≤ Sb * Mb := by simpa [hSb] using hMb
  have hεan : 0 ≤ Sa * εa := by simpa [hSa] using hεa
  have hεbn : 0 ≤ Sb * εb := by simpa [hSb] using hεb
  have hE : ∀ i : Fin k,
      |mxElemToReal a i * mxElemToReal b i - u i * v i| ≤
        Sa * Sb * (εa * Mb + Ma * εb + εa * εb) := by
    intro i
    set da : ℝ := mxElemToReal a i - u i with hda
    set db : ℝ := mxElemToReal b i - v i with hdb
    have hda' : |da| ≤ Sa * εa := by
      rw [hda]
      simpa [hSa] using ha i
    have hdb' : |db| ≤ Sb * εb := by
      rw [hdb]
      simpa [hSb] using hb i
    have hu' : |u i| ≤ Sa * Ma := by simpa [hSa] using hu i
    have hv' : |v i| ≤ Sb * Mb := by simpa [hSb] using hv i
    have h1 : |da| * |v i| ≤ (Sa * εa) * (Sb * Mb) :=
      mul_le_mul hda' hv' (abs_nonneg _) hεan
    have h2 : |u i| * |db| ≤ (Sa * Ma) * (Sb * εb) :=
      mul_le_mul hu' hdb' (abs_nonneg _) hMan
    have h3 : |da| * |db| ≤ (Sa * εa) * (Sb * εb) :=
      mul_le_mul hda' hdb' (abs_nonneg _) hεan
    have htri : |da * v i + u i * db + da * db| ≤
        |da| * |v i| + |u i| * |db| + |da| * |db| := by
      calc
        |da * v i + u i * db + da * db|
            ≤ |da * v i + u i * db| + |da * db| :=
          abs_add_le (da * v i + u i * db) (da * db)
        _ ≤ (|da * v i| + |u i * db|) + |da * db| := by
          have hsplit : |da * v i + u i * db| ≤ |da * v i| + |u i * db| :=
            abs_add_le (da * v i) (u i * db)
          linarith
        _ = |da| * |v i| + |u i| * |db| + |da| * |db| := by
          rw [abs_mul, abs_mul, abs_mul]
    have hdecomp : mxElemToReal a i * mxElemToReal b i - u i * v i =
        da * v i + u i * db + da * db := by
      rw [hda, hdb]
      ring
    rw [hdecomp]
    calc
      |da * v i + u i * db + da * db|
          ≤ |da| * |v i| + |u i| * |db| + |da| * |db| := htri
      _ ≤ (Sa * εa) * (Sb * Mb) + (Sa * Ma) * (Sb * εb) +
            (Sa * εa) * (Sb * εb) := by linarith
      _ = Sa * Sb * (εa * Mb + Ma * εb + εa * εb) := by ring
  calc
    |mxBlockDot a b - ∑ i : Fin k, u i * v i|
        = |∑ i : Fin k,
            (mxElemToReal a i * mxElemToReal b i - u i * v i)| := by
          unfold mxBlockDot
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin k,
          |mxElemToReal a i * mxElemToReal b i - u i * v i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, Sa * Sb * (εa * Mb + Ma * εb + εa * εb) :=
        Finset.sum_le_sum (fun i _ => hE i)
    _ = (k : ℝ) * (Sa * Sb * (εa * Mb + Ma * εb + εa * εb)) := by simp
    _ = (k : ℝ) * (e8m0ToReal a.scale * e8m0ToReal b.scale) *
          (εa * Mb + Ma * εb + εa * εb) := by
        rw [hSa, hSb]
        ring

/-- Multi-block (tiled) MXFP8 dot-product error bound.

For `B` blocks of size `k`, the errors of the individual factored block dot
products add up.  Every block contributes
`k * (e8m0ToReal (a j).scale * e8m0ToReal (b j).scale) *
(εa*Mb + Ma*εb + εa*εb)`. -/
theorem mx_multi_block_dot_error_bound {B k : Nat}
    (a b : Fin B → MXBlock k) (u v : Fin B → Fin k → ℝ)
    (Ma Mb εa εb : ℝ)
    (hMa : ∀ j, 0 ≤ e8m0ToReal (a j).scale * Ma)
    (hMb : ∀ j, 0 ≤ e8m0ToReal (b j).scale * Mb)
    (hεa : ∀ j, 0 ≤ e8m0ToReal (a j).scale * εa)
    (hεb : ∀ j, 0 ≤ e8m0ToReal (b j).scale * εb)
    (hu : ∀ j i, |u j i| ≤ e8m0ToReal (a j).scale * Ma)
    (hv : ∀ j i, |v j i| ≤ e8m0ToReal (b j).scale * Mb)
    (ha : ∀ j i,
      |mxElemToReal (a j) i - u j i| ≤ e8m0ToReal (a j).scale * εa)
    (hb : ∀ j i,
      |mxElemToReal (b j) i - v j i| ≤ e8m0ToReal (b j).scale * εb) :
    |mxMultiBlockDot a b - ∑ j : Fin B, ∑ i : Fin k, u j i * v j i| ≤
      ∑ j : Fin B, (k : ℝ) *
        (e8m0ToReal (a j).scale * e8m0ToReal (b j).scale) *
        (εa * Mb + Ma * εb + εa * εb) := by
  unfold mxMultiBlockDot
  calc
    |(∑ j : Fin B, mxBlockDot (a j) (b j)) -
        ∑ j : Fin B, ∑ i : Fin k, u j i * v j i|
        = |∑ j : Fin B,
            (mxBlockDot (a j) (b j) - ∑ i : Fin k, u j i * v j i)| := by
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ j : Fin B,
          |mxBlockDot (a j) (b j) - ∑ i : Fin k, u j i * v j i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin B, (k : ℝ) *
          (e8m0ToReal (a j).scale * e8m0ToReal (b j).scale) *
          (εa * Mb + Ma * εb + εa * εb) := by
        apply Finset.sum_le_sum
        intro j _
        exact mx_block_dot_error_bound (a j) (b j) (u j) (v j) Ma Mb εa εb
          (hMa j) (hMb j) (hεa j) (hεb j)
          (fun i => hu j i) (fun i => hv j i)
          (fun i => ha j i) (fun i => hb j i)

/-! ### Outlier coupling through the shared exponent -/

/-- A larger worst-case quantization step when the shared exponent grows:
if `s` numerically precedes `t` then every element's step under `t` is at
least its step under `s`. -/
theorem mxStep_mono (s t : BitVec 8) (e : Nat) (hst : s.toNat ≤ t.toNat) :
    mxStep s e ≤ mxStep t e := by
  unfold mxStep e8m0ToReal
  have hle :
      (2 : ℝ) ^ ((s.toNat : ℤ) - 127) ≤
        (2 : ℝ) ^ ((t.toNat : ℤ) - 127) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hulp : 0 < fp8ULP e := by
    unfold fp8ULP
    exact div_pos (by unfold fp8Scale; exact zpow_pos (by norm_num) _) (by norm_num)
  exact mul_le_mul_of_nonneg_right hle (le_of_lt hulp)

/-- Outlier scale coupling.

If an outlier forces the shared block exponent from `s_before` to `s_after`,
then for *every* other element exponent `e` the worst-case quantization step
is multiplied by the same factor `e8m0ToReal s_after / e8m0ToReal s_before`.
Thus one outlier degrades all elements of the block, not just itself. -/
theorem mx_outlier_scale_coupling (s_before s_after : BitVec 8) (e : Nat) :
    mxStep s_after e =
      (e8m0ToReal s_after / e8m0ToReal s_before) * mxStep s_before e := by
  have hS : e8m0ToReal s_before ≠ 0 := ne_of_gt (e8m0ToReal_pos s_before)
  unfold mxStep
  rw [← mul_assoc, div_mul_cancel₀ _ hS]

/-- Exponent-difference form of the outlier coupling: a shift of the shared
exponent by `d` multiplies every element's step by `2^d`. -/
theorem mx_outlier_scale_coupling_exp (s_before s_after : BitVec 8) (e : Nat) :
    mxStep s_after e =
      (2 : ℝ) ^ ((s_after.toNat : ℤ) - (s_before.toNat : ℤ)) *
        mxStep s_before e := by
  rw [mx_outlier_scale_coupling, e8m0ToReal_div]

end

end SilicaMine.Approx

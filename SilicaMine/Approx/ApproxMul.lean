import Mathlib.Tactic.Ring
import SilicaMine.Core.BitVecExt

/-!
# A bit-level truncated multiplier

The approximate multiplier discards the `K` least significant bits of both
operands, multiplies the retained high parts, and shifts the result back.  If
`a = ah * 2^K + al` and `b = bh * 2^K + bl`, the neglected contribution is

`ah * bl * 2^K + bh * al * 2^K + al * bl`,

which is bounded by `(a + b) * 2^K + 2^(2*K)`.  This file proves that bound
for arbitrary operand width `W`, arbitrary truncation amount `K`, and then
transports it to the `2*W`-bit product word.
-/

namespace SilicaMine.Approx

/-- Truncate the `K` least significant bits of a natural number. -/
def truncLow (K n : Nat) : Nat := n / 2 ^ K

/-- Natural-number value produced by the truncated multiplier. -/
def approxMulNat (K a b : Nat) : Nat :=
  (a / 2 ^ K) * (b / 2 ^ K) * 2 ^ (2 * K)

/-- Exact product widened to `2*W` bits. -/
def exactMul (W : Nat) (a b : BitVec W) : BitVec (2 * W) :=
  BitVec.ofNat (2 * W) (a.toNat * b.toNat)

/-- `2*W`-bit truncated multiplier. -/
def approxMul (W K : Nat) (a b : BitVec W) : BitVec (2 * W) :=
  BitVec.ofNat (2 * W) (approxMulNat K a.toNat b.toNat)

/-- Core natural-number error bound for operand truncation.

Writing `q = 2^K`, the discarded part is at most
`(a + b) * q + q^2`. -/
theorem approxMulNat_error (K a b : Nat) :
    a * b - approxMulNat K a b ≤ (a + b) * 2 ^ K + 2 ^ (2 * K) := by
  let q := 2 ^ K
  let ah := a / q
  let al := a % q
  let bh := b / q
  let bl := b % q
  have hqpos : 0 < q := by
    dsimp [q]
    exact Nat.two_pow_pos K
  have hq2 : q * q = 2 ^ (2 * K) := by
    dsimp [q]
    rw [show 2 * K = K + K by omega, pow_add]
  have ha : a = ah * q + al := by
    dsimp [ah, al]
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod a q).symm
  have hb : b = bh * q + bl := by
    dsimp [bh, bl]
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod b q).symm
  have hal : al < q := by
    dsimp [al]
    exact Nat.mod_lt _ hqpos
  have hbl : bl < q := by
    dsimp [bl]
    exact Nat.mod_lt _ hqpos
  have hahq : ah * q ≤ a := by
    rw [ha]
    exact Nat.le_add_right _ _
  have hbhq : bh * q ≤ b := by
    rw [hb]
    exact Nat.le_add_right _ _
  have h1 : ah * bl * q ≤ a * q := by
    calc
      ah * bl * q = (ah * q) * bl := by ring
      _ ≤ a * bl := Nat.mul_le_mul_right bl hahq
      _ ≤ a * q := Nat.mul_le_mul_left a (Nat.le_of_lt hbl)
  have h2 : bh * al * q ≤ b * q := by
    calc
      bh * al * q = (bh * q) * al := by ring
      _ ≤ b * al := Nat.mul_le_mul_right al hbhq
      _ ≤ b * q := Nat.mul_le_mul_left b (Nat.le_of_lt hal)
  have h3 : al * bl ≤ q * q :=
    Nat.mul_le_mul (Nat.le_of_lt hal) (Nat.le_of_lt hbl)
  have hextra : ah * bl * q + bh * al * q + al * bl ≤
      (a + b) * q + q * q := by
    have h12 : ah * bl * q + bh * al * q ≤ a * q + b * q :=
      Nat.add_le_add h1 h2
    have hsum : ah * bl * q + bh * al * q + al * bl ≤
        (a * q + b * q) + q * q := Nat.add_le_add h12 h3
    calc
      ah * bl * q + bh * al * q + al * bl
          ≤ (a * q + b * q) + q * q := hsum
      _ = (a + b) * q + q * q := by ring
  have hapx : approxMulNat K a b = ah * bh * (q * q) := by
    unfold approxMulNat
    rw [show 2 * K = K + K by omega, pow_add]
  have hprod : a * b = approxMulNat K a b +
      (ah * bl * q + bh * al * q + al * bl) := by
    rw [hapx]
    calc
      a * b = (ah * q + al) * (bh * q + bl) := by rw [ha, hb]
      _ = ah * bh * (q * q) + (ah * bl * q + bh * al * q + al * bl) := by
        ring
  rw [hprod, Nat.add_sub_cancel_left]
  calc
    ah * bl * q + bh * al * q + al * bl
        ≤ (a + b) * q + q * q := hextra
    _ = (a + b) * 2 ^ K + 2 ^ (2 * K) := by
      dsimp [q]
      rw [hq2]

/-- Truncating both operands can only decrease the product. -/
theorem approxMulNat_le (K a b : Nat) : approxMulNat K a b ≤ a * b := by
  dsimp [approxMulNat]
  calc
    (a / 2 ^ K) * (b / 2 ^ K) * 2 ^ (2 * K)
        = (a / 2 ^ K) * (b / 2 ^ K) * (2 ^ K * 2 ^ K) := by
          rw [show 2 * K = K + K by omega, pow_add]
    _ = ((a / 2 ^ K) * 2 ^ K) * ((b / 2 ^ K) * 2 ^ K) := by ring
    _ ≤ a * b := by
      exact Nat.mul_le_mul
        (Nat.div_mul_le_self a (2 ^ K))
        (Nat.div_mul_le_self b (2 ^ K))

/-- Exact-product word really holds the full product. -/
theorem exactMul_toNat (W : Nat) (a b : BitVec W) :
    (exactMul W a b).toNat = a.toNat * b.toNat := by
  unfold exactMul
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have ha : a.toNat < 2 ^ W := a.isLt
  have hb : b.toNat < 2 ^ W := b.isLt
  calc
    a.toNat * b.toNat < 2 ^ W * 2 ^ W := Nat.mul_lt_mul'' ha hb
    _ = 2 ^ (2 * W) := by
      rw [show 2 * W = W + W by omega, pow_add]

/-- The truncated product fits in the `2*W`-bit word. -/
theorem approxMul_toNat (W K : Nat) (a b : BitVec W) :
    (approxMul W K a b).toNat = approxMulNat K a.toNat b.toNat := by
  have ha : a.toNat < 2 ^ W := a.isLt
  have hb : b.toNat < 2 ^ W := b.isLt
  have hle : approxMulNat K a.toNat b.toNat ≤ a.toNat * b.toNat :=
    approxMulNat_le K a.toNat b.toNat
  have hlt : approxMulNat K a.toNat b.toNat < 2 ^ (2 * W) := by
    have hprodlt : a.toNat * b.toNat < 2 ^ (2 * W) := by
      calc
        a.toNat * b.toNat < 2 ^ W * 2 ^ W := Nat.mul_lt_mul'' ha hb
        _ = 2 ^ (2 * W) := by
          rw [show 2 * W = W + W by omega, pow_add]
    omega
  unfold approxMul
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

/-- Error bound of the `2*W`-bit truncated multiplier.

The absolute difference between the exact and approximate product is at most
`(a + b) * 2^K + 2^(2*K)`. -/
theorem approxMul_error_bound (W K : Nat) (a b : BitVec W) :
    |((approxMul W K a b).toNat : ℤ) - ((exactMul W a b).toNat : ℤ)|
      ≤ ((a.toNat + b.toNat) * 2 ^ K + 2 ^ (2 * K) : Nat) := by
  rw [approxMul_toNat, exactMul_toNat]
  have hle : approxMulNat K a.toNat b.toNat ≤ a.toNat * b.toNat :=
    approxMulNat_le K a.toNat b.toNat
  have hnonpos :
      ((approxMulNat K a.toNat b.toNat : Nat) : ℤ) -
        ((a.toNat * b.toNat : Nat) : ℤ) ≤ 0 :=
    sub_nonpos.mpr (by exact_mod_cast hle)
  rw [abs_of_nonpos]
  · have hcast : -(((approxMulNat K a.toNat b.toNat : Nat) : ℤ) -
        ((a.toNat * b.toNat : Nat) : ℤ)) =
        (((a.toNat * b.toNat - approxMulNat K a.toNat b.toNat : Nat) : ℤ)) := by
      rw [Int.ofNat_sub hle]
      omega
    rw [hcast]
    exact_mod_cast approxMulNat_error K a.toNat b.toNat
  · exact hnonpos

end SilicaMine.Approx

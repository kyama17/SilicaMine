import SilicaMine.Core.BitVecExt

/-!
# Parameterized exact multiplier

A width-generic shift-add multiplier.  The datapath consumes the multiplier
bits from least significant upward: at each step it adds the current
(doubled) multiplicand when the bit is set, then doubles the multiplicand.
The public word keeps the low `2W` bits of the exact natural-number product;
the theorems below show that no truncation occurs.
-/

namespace SilicaMine.Arithmetic

open SilicaMine.Core

set_option autoImplicit false

/-- Serial shift-add accumulator.  `b` is the current (doubled) multiplicand
and `acc` the partial sum. -/
def mulAcc : (W : Nat) → BitVec W → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | W + 1, a, b, acc =>
      mulAcc W (tail a) (2 * b) (acc + (lsb a).toNat * b)

/-- Exact product as a natural number. -/
def mulNat (W : Nat) (a : BitVec W) (b : Nat) : Nat :=
  mulAcc W a b 0

/-- Arbitrary-width exact multiplier producing a `2W`-bit product word. -/
def mul (W : Nat) (a b : BitVec W) : BitVec (2 * W) :=
  BitVec.ofNat (2 * W) (mulNat W a b.toNat)

theorem mulAcc_eq (W : Nat) (a : BitVec W) (b acc : Nat) :
    mulAcc W a b acc = acc + a.toNat * b := by
  induction W generalizing b acc with
  | zero =>
    have ha : a.toNat = 0 := by
      have := a.isLt
      omega
    simp [mulAcc, ha]
  | succ W ih =>
    simp only [mulAcc]
    rw [ih (tail a) (2 * b) (acc + (lsb a).toNat * b)]
    have hstep : (lsb a).toNat * b + (tail a).toNat * (2 * b) = a.toNat * b := by
      rw [← lsb_add_two_tail a, Nat.add_mul]
      congr 1
      rw [Nat.mul_left_comm (tail a).toNat 2 b, Nat.mul_assoc]
    rw [← hstep, Nat.add_assoc]

theorem mulAcc_lt (W : Nat) (a : BitVec W) (b : Nat) (hb : b < 2 ^ W) :
    mulAcc W a b 0 < 2 ^ (2 * W) := by
  rw [mulAcc_eq, Nat.zero_add]
  have h : a.toNat * b < 2 ^ W * 2 ^ W := Nat.mul_lt_mul'' a.isLt hb
  have hpow : 2 ^ W * 2 ^ W = 2 ^ (2 * W) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  simpa [hpow] using h

theorem mulNat_eq (W : Nat) (a : BitVec W) (b : Nat) :
    mulNat W a b = a.toNat * b := by
  unfold mulNat
  rw [mulAcc_eq, Nat.zero_add]

/-- The multiplier's `2W`-bit word holds the exact unsigned product. -/
theorem mul_toNat (W : Nat) (a b : BitVec W) :
    (mul W a b).toNat = a.toNat * b.toNat := by
  unfold mul mulNat
  rw [BitVec.toNat_ofNat]
  have hlt : mulAcc W a b.toNat 0 < 2 ^ (2 * W) := mulAcc_lt W a b.toNat b.isLt
  rw [Nat.mod_eq_of_lt hlt, mulAcc_eq, Nat.zero_add]

theorem mul_eq_mul (W : Nat) (a b : BitVec W) :
    mul W a b = a.setWidth (2 * W) * b.setWidth (2 * W) := by
  apply BitVec.eq_of_toNat_eq
  rw [mul_toNat, BitVec.toNat_mul]
  rw [BitVec.toNat_setWidth_of_le (by omega : W ≤ 2 * W),
    BitVec.toNat_setWidth_of_le (by omega : W ≤ 2 * W)]
  have hprod : a.toNat * b.toNat < 2 ^ (2 * W) := by
    have h := Nat.mul_lt_mul'' a.isLt b.isLt
    rw [← Nat.pow_add, show W + W = 2 * W by omega] at h
    exact h
  rw [Nat.mod_eq_of_lt hprod]

theorem mul_comm (W : Nat) (a b : BitVec W) :
    mul W a b = mul W b a := by
  apply BitVec.eq_of_toNat_eq
  rw [mul_toNat, mul_toNat, Nat.mul_comm]

theorem mul_zero (W : Nat) (b : BitVec W) :
    mul W (0#W) b = 0#(2 * W) := by
  apply BitVec.eq_of_toNat_eq
  rw [mul_toNat, BitVec.toNat_zero, Nat.zero_mul, BitVec.toNat_zero]

theorem mul_one (W : Nat) (a : BitVec W) :
    mul W a (1#W) = a.setWidth (2 * W) := by
  cases W with
  | zero =>
    apply BitVec.eq_of_toNat_eq
    have ha : a.toNat = 0 := by
      have := a.isLt
      omega
    rw [mul_toNat, BitVec.toNat_setWidth, ha]
    simp
  | succ W =>
    apply BitVec.eq_of_toNat_eq
    rw [mul_toNat, BitVec.toNat_setWidth]
    have h1 : (1#(W + 1)).toNat = 1 := BitVec.toNat_one (by omega)
    rw [h1, Nat.mul_one]
    symm
    apply Nat.mod_eq_of_lt
    exact Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) (by omega))

end SilicaMine.Arithmetic

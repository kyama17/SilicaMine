import SilicaMine.Core.BitVecExt

/-!
# G2 skeleton: `arith-multiplier`

Frozen signatures for the parameterized exact multiplier.  Bodies are left
open; this file lives outside `SilicaMine/` so the production build never sees
a placeholder.  Typecheck with:

    lake env lean research/tasks/arith-multiplier/sketches/Skeleton.lean
-/

namespace SilicaMine.Arithmetic

open SilicaMine.Core

set_option autoImplicit false

/-- Serial shift-add accumulator. -/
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
  sorry

theorem mulAcc_lt (W : Nat) (a : BitVec W) (b : Nat) (hb : b < 2 ^ W) :
    mulAcc W a b 0 < 2 ^ (2 * W) := by
  sorry

theorem mulNat_eq (W : Nat) (a : BitVec W) (b : Nat) :
    mulNat W a b = a.toNat * b := by
  sorry

theorem mul_toNat (W : Nat) (a b : BitVec W) :
    (mul W a b).toNat = a.toNat * b.toNat := by
  sorry

theorem mul_eq_mul (W : Nat) (a b : BitVec W) :
    mul W a b = a.setWidth (2 * W) * b.setWidth (2 * W) := by
  sorry

theorem mul_comm (W : Nat) (a b : BitVec W) :
    mul W a b = mul W b a := by
  sorry

theorem mul_zero (W : Nat) (b : BitVec W) :
    mul W (0#W) b = 0#(2 * W) := by
  sorry

theorem mul_one (W : Nat) (a : BitVec W) :
    mul W a (1#W) = a.setWidth (2 * W) := by
  sorry

end SilicaMine.Arithmetic

import SilicaMine.Arithmetic.Multiplier

/-!
# Vacuity witnesses for `arith-multiplier`

The audit must show that the exact-product specification is not vacuous: the
definitions compute real values, the `2W`-bit word holds non-trivial products,
and the theorems instantiate at concrete widths.  Every proof here is a closed
computation (`decide`) or a direct instantiation of a theorem.
-/

namespace SilicaMine.Arithmetic

/-! ## The datapath computes: concrete products -/

/-- `3 * 5 = 15` at width 4, and the result is the 8-bit word 15. -/
example : mul 4 3#4 5#4 = 15#8 := by decide

/-- The unsigned reading of the same word is 15. -/
example : (mul 4 3#4 5#4).toNat = 15 := by decide

/-- `200 * 100 = 20000`, which needs all 16 bits: the product is not truncated. -/
example : (mul 8 200#8 100#8).toNat = 20000 := by decide

/-- The largest 4-bit operands: `15 * 15 = 225`. -/
example : (mul 4 15#4 15#4).toNat = 225 := by decide

/-- A mixed case with a zero high nibble: `5 * 9 = 45` at width 4. -/
example : (mul 4 5#4 9#4).toNat = 45 := by decide

/-! ## The ring instances are genuinely different -/

/-- Commutativity is not proved by reflexivity: `3 * 5` and `5 * 3` are
different operand orderings, and the theorem identifies them. -/
example : mul 8 200#8 100#8 = mul 8 100#8 200#8 := mul_comm 8 _ _

/-- The zero law is non-trivial at a positive width. -/
example : mul 8 200#8 0#8 = 0#16 := mul_zero 8 _

/-- Multiplying by one is zero-extension, not the identity on the width. -/
example : mul 8 200#8 1#8 = (200#8).setWidth 16 := mul_one 8 _

/-- The native-product agreement holds at a concrete width. -/
example : mul 4 3#4 5#4 = (3#4).setWidth 8 * (5#4).setWidth 8 :=
  mul_eq_mul 4 _ _

/-- The specification is satisfiable at width zero, where the only word is 0. -/
example : mul 0 0#0 0#0 = 0#0 := by decide

end SilicaMine.Arithmetic

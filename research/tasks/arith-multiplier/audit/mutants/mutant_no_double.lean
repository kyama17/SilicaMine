/-
MUTANT (must be rejected): the multiplicand is not doubled between multiplier
bit positions, so every set bit contributes the same `b` instead of `b * 2^i`.

Witness of the bug: at width 4, `3 * 5` is 15, but the unshifted datapath adds
`5` twice and returns 10.  `decide` must refute the equality.
-/
import SilicaMine.Arithmetic.Multiplier

namespace SilicaMine.Arithmetic

open SilicaMine.Core

def buggyAcc : (W : Nat) → BitVec W → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | W + 1, a, b, acc =>
      buggyAcc W (tail a) b (acc + (lsb a).toNat * b)

def buggyMul (W : Nat) (a b : BitVec W) : BitVec (2 * W) :=
  BitVec.ofNat (2 * W) (buggyAcc W a b.toNat 0)

/-- The claim that the unshifted datapath implements the specified product. -/
theorem mutant_no_double : mul 4 3#4 5#4 = buggyMul 4 3#4 5#4 := by
  decide

end SilicaMine.Arithmetic

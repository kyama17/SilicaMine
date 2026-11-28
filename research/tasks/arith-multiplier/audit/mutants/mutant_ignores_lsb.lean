/-
MUTANT (must be rejected): the shift-add accumulator adds the multiplicand on
every step, ignoring whether the current multiplier bit is set.

Witness of the bug: at width 4, `2 * 5` is 10, but the ungated datapath adds
`5` twice and returns 15.  `decide` must refute the equality.
-/
import SilicaMine.Arithmetic.Multiplier

namespace SilicaMine.Arithmetic

open SilicaMine.Core

def buggyAcc : (W : Nat) → BitVec W → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | W + 1, a, b, acc =>
      buggyAcc W (tail a) (2 * b) (acc + b)

def buggyMul (W : Nat) (a b : BitVec W) : BitVec (2 * W) :=
  BitVec.ofNat (2 * W) (buggyAcc W a b.toNat 0)

/-- The claim that the buggy datapath implements the specified product. -/
theorem mutant_ignores_lsb : mul 4 2#4 5#4 = buggyMul 4 2#4 5#4 := by
  decide

end SilicaMine.Arithmetic

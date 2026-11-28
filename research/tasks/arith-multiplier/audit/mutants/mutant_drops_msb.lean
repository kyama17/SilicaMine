/-
MUTANT (must be rejected): the multiplicand's most significant bit is dropped
by halving it before the product, i.e. the datapath computes `a * (b / 2)`.

Witness of the bug: at width 4, `3 * 5` is 15, but the halved datapath
computes `3 * 2 = 6`.  `decide` must refute the equality.
-/
import SilicaMine.Arithmetic.Multiplier

namespace SilicaMine.Arithmetic

def buggyMul (W : Nat) (a b : BitVec W) : BitVec (2 * W) :=
  BitVec.ofNat (2 * W) (a.toNat * (b.toNat / 2))

/-- The claim that the width-truncated datapath implements the specified
product. -/
theorem mutant_drops_msb : mul 4 3#4 5#4 = buggyMul 4 3#4 5#4 := by
  decide

end SilicaMine.Arithmetic

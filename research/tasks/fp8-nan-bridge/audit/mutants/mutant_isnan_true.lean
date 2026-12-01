/-
MUTANT (must be rejected): `fp8IsNaN` is the constant `true`.

Mutation: `fp8IsNaN x := true`.  This one is special: it does **not** make the
headline false, it makes it **vacuous** (the hypothesis is never satisfiable),
so the refutation comes from the vacuity witnesses, not from a value mismatch.

Refuting code: `0x38` --- exponent field `7`, mantissa field `0`, the normal
code for `1.0`.  It is not a NaN code, so the mutated predicate must return
`false` there; `decide` refutes `true = false`.  The companion subnormal
witness `0x01` (`1/512`) refutes the same mutation.  This file must fail.
-/
import SilicaMine.Approx.FP8Bridge

namespace SilicaMine.Approx

/-- Mutated NaN test: always NaN, which would make the bridge vacuous. -/
def fp8IsNaN_mutant (_x : BitVec 8) : Bool := true

/-- The vacuity witness `0x38` is not a NaN code. -/
example : fp8IsNaN_mutant (BitVec.ofNat 8 0x38) = false := by decide

end SilicaMine.Approx

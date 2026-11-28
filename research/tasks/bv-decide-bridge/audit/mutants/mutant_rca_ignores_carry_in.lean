/-
MUTANT (must be rejected): the ripple-carry sum is claimed to ignore `cin`.

This is exactly the kind of off-by-one carry-in bug the specification must
reject.  `bv_decide` has to find the counterexample and fail this file.
-/
import SilicaMine.Spec.BVDecideBridge

namespace SilicaMine.Spec

open SilicaMine.Arithmetic
open SilicaMine.Core

theorem mutant_rca_ignores_carry_in (a b : BitVec 4) :
    (rca 4 a b true).1 = a + b := by
  simp only [rca, fullAdder, lsb_eq_getLsbD, tail_eq_extractLsb', snocLsb_eq_append]
  bv_decide

end SilicaMine.Spec

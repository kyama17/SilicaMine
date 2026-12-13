/-
MUTANT (must be rejected): the repair is faked by pretending the X-default
premise `hdef` is unnecessary and by bumping the budget to ε = 0 at shift 0
without using `XDefaultAt`.  Killed by the contract's faithfulness check and
the independent verifier: the all-one stream satisfies `XDefaultAt` at
`l = 0, d = true`, yet the cycle-0 circuit observation is 0 while the X-free
ideal observes 1, so the claimed zero-error equality cannot elaborate.
-/
import SilicaMine.Spec.XStickyLatency

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- All-one stream: `XDefaultAt inp 0 (t + 0) true` holds at every cycle. -/
def w2AllOne : Nat → SkidInput4W 2 := fun _ _ =>
  { inValid := .one, inData := .one, outReady := .one }

/-- The mutant's zero-error repair assertion at `l = 0, d = true`, with no
use of the default premise.  Killed: `|0 - 1| ≤ 0` is false. -/
theorem mutant_xdefault_bumps_epsilon :
    |xDefObs (0 : Fin 2) true ((xShadowCircuit 2).eval w2AllOne 0) -
      xDefObs (0 : Fin 2) true (xFreeStreamSpec (0 : Fin 2) true w2AllOne 0)| ≤ (0 : ℝ) := by
  simp [SeqCircuit.eval, xShadowCircuit, xFreeStreamSpec, xDefObs, xDet, w2AllOne]

/-- Same kill as an equality assertion, at the same concrete witness. -/
example : xDefObs (0 : Fin 2) true ((xShadowCircuit 2).eval w2AllOne 0) =
    xDefObs (0 : Fin 2) true (xFreeStreamSpec (0 : Fin 2) true w2AllOne 0) := by
  simp [SeqCircuit.eval, xShadowCircuit, xFreeStreamSpec, xDefObs, xDet, w2AllOne]

end SilicaMine.Spec.Mutants

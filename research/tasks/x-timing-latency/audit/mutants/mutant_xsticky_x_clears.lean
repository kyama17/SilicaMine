/-
MUTANT (must be rejected): `xShadowCircuit.next` clears the X carrier to
`.zero` after one step instead of applying the frozen absorbing `xStepW`.
Killed by `xShadow_eval_eq_xRunW` and `xSticky_latency_nonvacuous`: at W = 2,
j = 0 the injected X must still be present at cycle 1 + 1, but the mutant's
cycle-2 register is `.zero`, so the assertion below cannot elaborate.
-/
import SilicaMine.Spec.XStickyLatency

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant circuit: a known input clears an X register. -/
def xShadowCircuitMut (W : Nat) : SeqCircuit (XStateW W) (SkidInput4W W) (XStateW W) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := fun j =>
    { reg := if (s j).reg = .x then .zero else (i j).inData
      underRst := false
      muxX := false }
  out s := s

/-- The kill: two cycles after the injection the frozen circuit still holds X. -/
theorem mutant_xsticky_x_clears :
    (((xShadowCircuitMut 2).eval (xInjectStream (0 : Fin 2)) (1 + 1)) 0).reg = .x := by
  simp [SeqCircuit.eval, xShadowCircuitMut, xInjectStream]

/-- The frozen circuit's bridge lemma restated for the mutant also fails. -/
example : ((xShadowCircuitMut 2).eval (xInjectStream (0 : Fin 2)) (1 + 1)) 0 =
    xRunW (xInjectStream (0 : Fin 2)) (1 + 1) 0 := by
  simp [SeqCircuit.eval, xShadowCircuitMut, xInjectStream, xRunW, xRun, xStep]

end SilicaMine.Spec.Mutants

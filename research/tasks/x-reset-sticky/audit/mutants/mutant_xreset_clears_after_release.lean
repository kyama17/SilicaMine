/-
MUTANT (must be rejected): `xResetInitCircuit.next` replaces the frozen
absorbing `xStepW` with a step that clears `.x` to the sampled known input
once `underRst` is false (a resolution-after-window mutant).  Killed by
`xResetInit_eval_reg_x_all` and `xResetRelease_unbounded_persistence`: at
W = 2, j = 0 under the all-known stream the mutant reads `.one` at cycle 2,
so the assertion below (register still `.x` at cycle `1 + 1`) cannot
elaborate.
-/
import SilicaMine.Spec.XResetSticky

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- All-known stream: every sample supplies the known bit `.one`. -/
def w2AllKnown : Nat → SkidInput4W 2 := fun _ _ =>
  { inValid := .one, inData := .one, outReady := .one }

/-- Mutant circuit: reset-seeded like the contract, but the step resolves
an X register to the sampled input once the reset flag has cleared. -/
def xResetInitCircuitMut (W : Nat) : SeqCircuit (XStateW W) (SkidInput4W W) (XStateW W) where
  init := fun _ => { reg := .x, underRst := true, muxX := false }
  next s i := fun j =>
    { reg := if (s j).underRst then .x else (i j).inData
      underRst := false
      muxX := false }
  out s := s

/-- The kill: forall-input persistence requires `.x` at cycle `1 + 1`. -/
theorem mutant_xreset_clears_after_release :
    (((xResetInitCircuitMut 2).eval w2AllKnown (1 + 1)) 0).reg = .x := by
  simp [SeqCircuit.eval, SeqCircuit.run, xResetInitCircuitMut, w2AllKnown]

/-- The unbounded-persistence form of the same kill, at cycle `1 + 2`. -/
example : (((xResetInitCircuitMut 2).eval w2AllKnown (1 + 2)) 0).reg = .x := by
  simp [SeqCircuit.eval, SeqCircuit.run, xResetInitCircuitMut, w2AllKnown]

end SilicaMine.Spec.Mutants

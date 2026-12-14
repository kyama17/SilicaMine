/-
MUTANT (must be rejected): `xResetInitCircuit.init` uses a known-zero
register (a copy of the known-initialised shadow circuit) instead of the
`xReset` image.  Killed by `xResetInit_eval_one` and
`xResetSticky_nonvacuous`: at W = 2, j = 0 under the all-known stream the
mutant's cycle-1 register is the sampled `.one`, not `.x`, so the assertion
below cannot elaborate.  With a known init there is no reset-origin X at
all, for any input stream.
-/
import SilicaMine.Spec.XResetSticky

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- All-known stream: every sample supplies the known bit `.one`. -/
def w2AllKnown : Nat → SkidInput4W 2 := fun _ _ =>
  { inValid := .one, inData := .one, outReady := .one }

/-- Mutant circuit: frozen `xStepW` transition, but known-zero init. -/
def xResetInitCircuitMut (W : Nat) : SeqCircuit (XStateW W) (SkidInput4W W) (XStateW W) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := fun j => xStepW s i j
  out s := s

/-- The kill: at cycle 1 the contract requires `.reg = .x`. -/
theorem mutant_xreset_init_known :
    (((xResetInitCircuitMut 2).eval w2AllKnown 1) 0).reg = .x := by
  simp [SeqCircuit.eval, SeqCircuit.run, xResetInitCircuitMut, xStepW, xStep, w2AllKnown]

/-- The non-vacuity form of the same kill: no `.x` at cycle `1 + 0`. -/
example : ∃ inp : Nat → SkidInput4W 2,
    (((xResetInitCircuitMut 2).eval inp (1 + 0)) 0).reg = .x ∧
      xTopObs (0 : Fin 2) (xFreeStreamSpec (0 : Fin 2) false inp 1) = 0 := by
  refine ⟨w2AllKnown, ?_, ?_⟩
  · simp [SeqCircuit.eval, SeqCircuit.run, xResetInitCircuitMut, xStepW, xStep, w2AllKnown]
  · simp [xFreeStreamSpec, xTopObs, xDet, w2AllKnown]

end SilicaMine.Spec.Mutants

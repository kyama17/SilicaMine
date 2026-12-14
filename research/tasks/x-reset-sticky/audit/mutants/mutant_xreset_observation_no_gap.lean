/-
MUTANT (must be rejected): a local observation maps a top/`.x` verdict to 0
instead of 1, so the reset-origin X produces no observation gap against the
X-free spec.  Killed by `xResetRelease_blocks_latencyRefines` via frozen
`xTopObs_reg_x_eq_one`: at W = 2, j = 0 the reset-seeded circuit at cycle
`1 + 1` holds `.x` and must be observed as 1, which the mutant observation
(it is identically 0) can never return.
-/
import SilicaMine.Spec.XResetSticky

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- All-known stream: every sample supplies the known bit `.one`. -/
def w2AllKnown : Nat → SkidInput4W 2 := fun _ _ =>
  { inValid := .one, inData := .one, outReady := .one }

/-- Mutant observation: a top verdict is silently treated as known zero. -/
def xTopObsMut {W : Nat} (j : Fin W) (s : XStateW W) : ℝ :=
  if xDet (s j) = .top then 0 else 0

/-- The kill: the reset-origin X at cycle `1 + 1` must observe as 1. -/
theorem mutant_xreset_observation_no_gap :
    xTopObsMut (0 : Fin 2) ((xResetInitCircuit 2).eval w2AllKnown (1 + 1)) = 1 := by
  have hreg : (((xResetInitCircuit 2).eval w2AllKnown (1 + 1)) 0).reg = .x :=
    xResetInit_eval_reg_x_all 2 w2AllKnown 1 0
  simp [xTopObsMut, xDet, hreg]

/-- The general kill: a component holding `.x` must be observed as 1. -/
example {W : Nat} (j : Fin W) (s : XStateW W) (h : (s j).reg = .x) :
    xTopObsMut j s = 1 := by
  simp [xTopObsMut, xDet, h]

end SilicaMine.Spec.Mutants

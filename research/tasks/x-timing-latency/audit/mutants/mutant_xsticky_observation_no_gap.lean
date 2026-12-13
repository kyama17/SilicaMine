/-
MUTANT (must be rejected): `xTopObs` maps a top detector verdict to 0 instead
of 1, so the injected X no longer produces an observation gap against the
X-free ideal spec.  Killed by `xTopObs_top_eq_one` /
`xSticky_blocks_latencyRefines`: the assertion below asks the mutant to return
1 on a component holding `.x`, which cannot elaborate.
-/
import SilicaMine.Spec.XStickyLatency

set_option autoImplicit false

namespace SilicaMine.Spec.Mutants

open SilicaMine.Protocol
open SilicaMine.Core

/-- Mutant observation: top is silently treated as a known zero. -/
def xTopObsMut {W : Nat} (j : Fin W) (s : XStateW W) : ℝ :=
  if xDet (s j) = .top then 0 else 0

def w2XState : XStateW 2 := fun k =>
  if k = 0 then { reg := .x, underRst := false, muxX := false }
  else { reg := .zero, underRst := false, muxX := false }

/-- The kill at the contract's W = 2, j = 0 X-injection witness. -/
theorem mutant_xsticky_observation_no_gap : xTopObsMut (0 : Fin 2) w2XState = 1 := by
  simp [xTopObsMut, w2XState, xDet]

/-- The general kill: a tainted verdict must be observed as 1. -/
example {W : Nat} (j : Fin W) (s : XStateW W) (h : xDet (s j) = .top) :
    xTopObsMut j s = 1 := by
  simp [xTopObsMut, h]

end SilicaMine.Spec.Mutants

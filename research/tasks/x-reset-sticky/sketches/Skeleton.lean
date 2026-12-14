import SilicaMine.Spec.StatefulXDetector
import SilicaMine.Spec.StatefulXDetectorWidth
import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Spec.XOptimismCheck
import SilicaMine.Core.Circuit
import SilicaMine.Core.LatencyRefinement
import SilicaMine.Core.CostRefinement
import SilicaMine.Spec.RtlCost
import SilicaMine.Spec.XStickyLatency

/-!
# G2 skeleton for `x-reset-sticky` (issue #85, candidate 1)

Status: **G2 typecheck sketch only — no G3 proof exists yet.** The frozen
signatures from `contract.json` are reproduced verbatim with intentionally
open `by sorry` bodies. This file lives outside `SilicaMine/` in
`research/tasks/x-reset-sticky/sketches/` so an open proof never pollutes
the production build; the closed module will be
`SilicaMine.Spec.XResetSticky` (Stage 3).

`xTopObs` and `xFreeStreamSpec` are NOT redefined here: they are the frozen
#73 declarations from `SilicaMine.Spec.XStickyLatency`, resolved through the
parent namespace `SilicaMine.Spec`. Only the new definition
`xResetInitCircuit` is introduced, exactly as frozen in the contract.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.Skeleton

open SilicaMine.Protocol
open SilicaMine.Core

/-- Frozen new definition: the reset-seeded sequential circuit. The initial
state is the width image of frozen `xReset` (register `.x`, reset flag
asserted); the transition is the frozen absorbing `xStepW`. -/
def xResetInitCircuit (W : Nat) : SeqCircuit (XStateW W) (SkidInput4W W) (XStateW W) where
  init := fun _ => { reg := .x, underRst := true, muxX := false }
  next s i := fun j => xStepW s i j
  out s := s

-- L1 leaf ---------------------------------------------------------------------

theorem xResetRelease_sticky_after_step (s : XState) (i : SkidInput4) :
    (xStep (xReset s) i).reg = .x := by
  sorry

-- L2 flag/reg separation (1-bit) ---------------------------------------------

theorem xResetRelease_flag_clears_reg_stays_x (s : XState) (i : SkidInput4) :
    (xStep (xReset s) i).underRst = false ∧ (xStep (xReset s) i).reg = .x := by
  sorry

-- L3 width one-step from the reset-seeded circuit ----------------------------

theorem xResetInit_eval_one (W : Nat) [NeZero W] (inp : Nat → SkidInput4W W) (j : Fin W) :
    (((xResetInitCircuit W).eval inp 1) j).reg = .x ∧
      (((xResetInitCircuit W).eval inp 1) j).underRst = false := by
  sorry

-- L4 forall-input persistence (independent F1 theorem) ------------------------

theorem xResetInit_eval_reg_x_all (W : Nat) [NeZero W] (inp : Nat → SkidInput4W W)
    (k : Nat) (j : Fin W) :
    (((xResetInitCircuit W).eval inp (1 + k)) j).reg = .x := by
  sorry

-- L5 unbounded persistence (CDCForge bounded-release contrast) ---------------

theorem xResetRelease_unbounded_persistence (W : Nat) [NeZero W] (j : Fin W) (B : Nat) :
    ∃ (inp : Nat → SkidInput4W W) (k : Nat), B < k ∧
      (((xResetInitCircuit W).eval inp (1 + k)) j).reg = .x := by
  sorry

-- L6 vacuity witness ----------------------------------------------------------

theorem xResetSticky_nonvacuous (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    ∃ inp : Nat → SkidInput4W W,
      (((xResetInitCircuit W).eval inp (1 + l)) j).reg = .x ∧
        xTopObs j (xFreeStreamSpec j false inp 1) = 0 := by
  sorry

-- L7 headline -----------------------------------------------------------------

theorem xResetRelease_blocks_latencyRefines (W : Nat) [NeZero W] (j : Fin W) (l : Nat)
    {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs j) ε l (xResetInitCircuit W) (xFreeStreamSpec j false) := by
  sorry

end SilicaMine.Spec.Skeleton

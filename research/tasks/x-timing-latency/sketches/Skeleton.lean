import SilicaMine.Spec.StatefulXDetector
import SilicaMine.Spec.StatefulXDetectorWidth
import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Spec.XOptimismCheck
import SilicaMine.Core.Circuit
import SilicaMine.Core.LatencyRefinement
import SilicaMine.Core.CostRefinement
import SilicaMine.Spec.RtlCost

/-!
# G2 skeleton for `x-timing-latency` (issue #73, candidate 4)

The frozen signatures from `contract.json` are reproduced verbatim, with an
intentionally open `by sorry` body.  This file lives outside `SilicaMine/` so
an open proof never pollutes the production build; the closed impossibility
prefix lives in `SilicaMine.Spec.XStickyLatency`.

The new definitions are frozen here exactly as in the blueprint.  The repair
signature `xDefault_recovers_latency` is reproduced verbatim and is *not*
weakened: its G3 status is reported separately (STUCK / false as stated).
-/

set_option autoImplicit false

namespace SilicaMine.Spec.Skeleton

open SilicaMine.Protocol
open SilicaMine.Core

/-- Frozen new definition: the X-shadow sequential circuit. -/
def xShadowCircuit (W : Nat) : SeqCircuit (XStateW W) (SkidInput4W W) (XStateW W) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := fun j => xStepW s i j
  out s := s

/-- Frozen new definition: a top verdict is observed as 1, a known bit as 0. -/
def xTopObs {W : Nat} (j : Fin W) (s : XStateW W) : ℝ :=
  if xDet (s j) = .top then 1 else 0

/-- Frozen new definition: the X-free ideal stream specification. -/
def xFreeStreamSpec {W : Nat} (j : Fin W) (d : Bool) :
    StreamSpec (SkidInput4W W) (XStateW W) :=
  fun inp t k =>
    let b : Bool := match (inp t j).inData with
      | .one => true | .zero => false | _ => d
    if k = j then { reg := if b then .one else .zero, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

/-- Frozen new definition: X-default interpretation of the observation. -/
def xDefObs {W : Nat} (j : Fin W) (d : Bool) (s : XStateW W) : ℝ :=
  match xDet (s j) with
  | .cst b => if b then 1 else 0
  | _ => if d then 1 else 0

/-- Frozen new definition: explicit X-default premise at cycle `τ`. -/
def XDefaultAt {W : Nat} (inp : Nat → SkidInput4W W) (j : Fin W) (τ : Nat) (d : Bool) : Prop :=
  (inp τ j).inData = if d then .one else .zero

-- L2 leaves ------------------------------------------------------------------

theorem xShadow_eval_eq_xRunW (W : Nat) [NeZero W] (inp : Nat → SkidInput4W W) (t : Nat) (j : Fin W) :
    (xShadowCircuit W).eval inp t j = xRunW inp t j := by
  sorry

theorem xTopObs_top_eq_one {W : Nat} (j : Fin W) (s : XStateW W) (h : xDet (s j) = .top) :
    xTopObs j s = 1 := by
  sorry

-- L3 vacuity witness ----------------------------------------------------------

theorem xSticky_latency_nonvacuous (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    ∃ inp : Nat → SkidInput4W W,
      (((xShadowCircuit W).eval inp (1 + l)) j).reg = .x ∧
      xTopObs j (xFreeStreamSpec j false inp 1) = 0 := by
  sorry

-- L4a novelty core (impossibility) --------------------------------------------

theorem xSticky_blocks_latencyRefines (W : Nat) [NeZero W] (j : Fin W) (l : Nat) {ε : ℝ}
    (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs j) ε l (xShadowCircuit W) (xFreeStreamSpec j false) := by
  sorry

-- L4b repair core (CONDITIONAL at G0; STUCK at G3, signature kept verbatim) ---

theorem xDefault_recovers_latency (W : Nat) [NeZero W] (j : Fin W) (l : Nat) (d : Bool)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hdef : ∀ (inp : Nat → SkidInput4W W) (t : Nat), XDefaultAt inp j (t + l) d) :
    LatencyRefines (xDefObs j d) ε l (xShadowCircuit W) (xFreeStreamSpec j d) := by
  sorry

end SilicaMine.Spec.Skeleton

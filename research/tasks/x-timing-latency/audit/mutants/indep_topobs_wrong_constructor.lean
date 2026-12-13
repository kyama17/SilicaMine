import SilicaMine.Spec.StatefulXDetector
import SilicaMine.Spec.StatefulXDetectorWidth
import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Spec.XOptimismCheck
import SilicaMine.Core.Circuit
import SilicaMine.Core.LatencyRefinement
import SilicaMine.Core.CostRefinement
import SilicaMine.Spec.RtlCost

/-
Independent Stage 4 reviewer mutant, authored from the CONTRACT ONLY
(no miner mutant file was consulted).

Plausible broken implementation: `xTopObs` observes 1 only for a `.taint`
verdict instead of the contract's `.top` verdict.  This is a natural
"off-by-one-constructor" mistake (Dom has both `taint` and `top`).
The frozen model maps a sticky `.x` register to `.top`, so with this bug the
circuit observes 0 at the evaluation cycle while the X-free ideal also
observes 0 at cycle 1: the gap-1 witness disappears and
`xSticky_blocks_latencyRefines` becomes unprovable.  Hence this mutant MUST be
killed by `lake env lean`.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.IndepReview

open SilicaMine.Protocol
open SilicaMine.Core

def xShadowCircuit (W : Nat) : SeqCircuit (XStateW W) (SkidInput4W W) (XStateW W) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := fun j => xStepW s i j
  out s := s

-- MUTATION: observes `.taint` rather than the contract's `.top`.
def xTopObs {W : Nat} (j : Fin W) (s : XStateW W) : ℝ :=
  if xDet (s j) = .taint then 1 else 0

def xFreeStreamSpec {W : Nat} (j : Fin W) (d : Bool) :
    StreamSpec (SkidInput4W W) (XStateW W) :=
  fun inp t k =>
    let b : Bool := match (inp t j).inData with
      | .one => true | .zero => false | _ => d
    if k = j then { reg := if b then .one else .zero, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

def XDefaultAt {W : Nat} (inp : Nat → SkidInput4W W) (j : Fin W) (τ : Nat) (d : Bool) : Prop :=
  (inp τ j).inData = if d then .one else .zero

theorem xShadow_eval_eq_xRunW (W : Nat) [NeZero W]
    (inp : Nat → SkidInput4W W) (t : Nat) (j : Fin W) :
    (xShadowCircuit W).eval inp t j = xRunW inp t j := by
  induction t with
  | zero =>
      simp [SeqCircuit.eval, xShadowCircuit, xRunW, xRun]
  | succ t ih =>
      simp [SeqCircuit.eval, xShadowCircuit, xRunW, xRun, xStepW] at ih
      simpa [SeqCircuit.eval, xShadowCircuit, xRunW, xRun, xStepW] using
        congrArg (fun s : XState => xStep s (inp t j)) ih

def xInjectStream {W : Nat} (j : Fin W) : Nat → SkidInput4W W := fun n k =>
  if k = j ∧ n = 0 then { inValid := .one, inData := .x, outReady := .one }
  else { inValid := .one, inData := .one, outReady := .one }

theorem xInjectStream_reg_x_at_eval (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    (((xShadowCircuit W).eval (xInjectStream j) (1 + l)) j).reg = .x := by
  have h1 : (xRunW (xInjectStream j) 1 j).reg = .x := by
    simp [xRunW, xRun, xStep, xInjectStream]
  have h2 : (xRunW (xInjectStream j) (1 + l) j).reg = .x :=
    xSticky_until_clear_width W (xInjectStream j) j 1 l h1
  rw [xShadow_eval_eq_xRunW]
  exact h2

-- Frozen impossibility theorem with the broken xTopObs: MUST fail to close.
theorem xSticky_blocks_latencyRefines (W : Nat) [NeZero W] (j : Fin W) (l : Nat)
    {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs j) ε l (xShadowCircuit W) (xFreeStreamSpec j false) := by
  intro h
  have hreg : (((xShadowCircuit W).eval (xInjectStream j) (1 + l)) j).reg = .x :=
    xInjectStream_reg_x_at_eval W j l
  -- With the bug the sticky X reads as 0 (top != taint).
  have hcirc : xTopObs j ((xShadowCircuit W).eval (xInjectStream j) (1 + l)) = 0 := by
    simp [xTopObs, xDet, hreg]
  have hspec : xTopObs j (xFreeStreamSpec j false (xInjectStream j) 1) = 0 := by
    simp [xFreeStreamSpec, xTopObs, xDet, xInjectStream]
  have hle := h (xInjectStream j) 1
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

end SilicaMine.Spec.IndepReview

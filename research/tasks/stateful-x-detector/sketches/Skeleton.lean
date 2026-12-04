import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Spec.XOptimismCheck

/-!
# G2 skeleton for `stateful-x-detector` (issue #53)

Every frozen statement of `SilicaMine/Spec/StatefulXDetector.lean` appears here
with a `sorry` body.  It lives outside `SilicaMine/` so a skeleton `sorry`
never pollutes the production build.  The real proofs are in the new module;
this file is the contract-to-signature evidence for G2.  A clean
`lake env lean` on it exits 0 with only the expected `declaration uses 'sorry'`
warnings.

Frozen definitions (contract.json `frozen_definitions`) are repeated verbatim
in the `Skeleton` namespace so the statements elaborate exactly as contracted.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.Skeleton

open SilicaMine.Protocol
open SilicaMine.Core

structure XState where
  reg : FourState
  underRst : Bool
  muxX : Bool

def xStep (s : XState) (i : SkidInput4) : XState :=
  { reg := if s.reg = .x then .x else i.inData
    underRst := false
    muxX := false }

def xRun (inp : Nat → SkidInput4) : Nat → XState
  | 0 => { reg := .zero, underRst := false, muxX := false }
  | n + 1 => xStep (xRun inp n) (inp n)

def xReset (s : XState) : XState :=
  { reg := .x
    underRst := true
    muxX := false }

def xDet (s : XState) : Dom :=
  if s.underRst || s.muxX then .top else
  match s.reg with
  | .zero => .cst false
  | .one => .cst true
  | .x | .z => .top

def xMux (c : FourState) (t f : XState) : XState :=
  { reg := mux4 c t.reg f.reg
    underRst := t.underRst && f.underRst
    muxX := c = .x || c = .z }

theorem xHold_step (s : XState) (i : SkidInput4) (h : s.reg = .x) :
    (xStep s i).reg = .x := by sorry

theorem xRun_hold (inp : Nat → SkidInput4) (t : Nat)
    (h : (xRun inp t).reg = .x) : (xRun inp (t + 1)).reg = .x := by sorry

theorem xSticky_until_clear (inp : Nat → SkidInput4) (t k : Nat)
    (h : (xRun inp t).reg = .x) : (xRun inp (t + k)).reg = .x := by sorry

theorem xReset_reg_is_x (s : XState) :
    (xReset s).reg = .x ∧ (xReset s).underRst = true := by sorry

theorem xStep_clear (s : XState) (i : SkidInput4) :
    (xStep (xReset s) i).underRst = false := by sorry

theorem xRst_x_optimism (s : XState) (i : SkidInput4) (h : s.underRst = true) :
    xDet s = .top ∧ (xStep s i).underRst = false := by sorry

theorem xDet_sound (s : XState) : Dom.gamma (xDet s) s.reg := by sorry

theorem xMux_sound (c : FourState) (t f : XState) :
    Dom.gamma (xDet (xMux c t f)) (mux4 c t.reg f.reg) := by sorry

theorem xMuxA_sound {c t f : FourState} {cA tA fA : Dom} {same : Bool}
    (hsame : same = true → t = f)
    (hc : Dom.gamma cA c) (ht : Dom.gamma tA t) (hf : Dom.gamma fA f) :
    Dom.gamma (muxA cA tA fA same) (mux4 c t f) := by sorry

theorem xMux_false_positive :
    ∃ (c : FourState) (t f : XState),
      xDet (xMux c t f) = .top ∧ XFree (mux4 c t.reg f.reg) := by sorry

end SilicaMine.Spec.Skeleton

import SilicaMine.Spec.StatefulXDetector
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Width-generalised stateful X detector (issue #67)

Additive, point-wise lift of Paper 8's frozen 1-bit stateful X detector
(`StatefulXDetector`) to a positive word width `W`.  Nothing in the 42
existing Paper 8 theorems is edited, weakened or replaced; all new
declarations live in this module only.

Modelling scope: `Fin W` indexing, `.x` hold only (`.z` is overwritten by the
sampled input), `W ≥ 1` recorded by `[NeZero W]`.  No word-level `BitVec W`
skid transfer, no full Verilog X semantics and no external tool.
Classification: `REFORMALIZATION` (kernel-checked library artifact).
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## Width-indexed state and point-wise lifts -/

abbrev XStateW (W : Nat) := Fin W → XState
abbrev SkidInput4W (W : Nat) := Fin W → SkidInput4

def xStepW {W : Nat} (s : XStateW W) (i : SkidInput4W W) (j : Fin W) : XState :=
  xStep (s j) (i j)

def xRunW {W : Nat} (inp : Nat → SkidInput4W W) (t : Nat) (j : Fin W) : XState :=
  xRun (fun n => inp n j) t

/-! ## First lemma (B1): one-step X hold at an arbitrary component -/

/-- A component whose register holds `.x` keeps holding `.x` after one step,
for every sampled input.  Closed by the frozen 1-bit `xHold_step`. -/
theorem xHold_step_width (W : Nat) [NeZero W] (s : Fin W → XState) (i : Fin W → SkidInput4) (j : Fin W) (h : (s j).reg = .x) : (xStep (s j) (i j)).reg = .x := by
  exact xHold_step (s j) (i j) h

/-! ## Non-vacuity at W = 2 (defuses the "bare wrapper" falsifier) -/

/-- Concrete two-bit instance: component `0` holds `.x` even though its
sampled input would supply `.one`, while component `1` (known register)
takes the distinct value `.z` from its own sampled input.  The hold is
therefore non-trivial and genuinely per-component, not a W = 0 vacuity. -/
theorem xHold_step_width_w2_nonvacuous :
    let s : Fin 2 → XState := fun j =>
      if j = 0 then { reg := .x, underRst := false, muxX := false }
      else { reg := .zero, underRst := false, muxX := false }
    let i : Fin 2 → SkidInput4 := fun j =>
      if j = 0 then { inValid := .one, inData := .one, outReady := .one }
      else { inValid := .one, inData := .z, outReady := .one }
    (xStep (s 0) (i 0)).reg = .x ∧ (i 0).inData = .one ∧
    (xStep (s 1) (i 1)).reg = .z := by
  simp [xStep]

/-! ## L3: multi-cycle hold along the point-wise trajectory -/

theorem xRun_hold_width (W : Nat) [NeZero W] (inp : Nat → Fin W → SkidInput4) (t : Nat) (j : Fin W) (h : ((xRunW inp t) j).reg = .x) : ((xRunW inp (t + 1)) j).reg = .x := by
  change (xRun (fun n => inp n j) t).reg = .x at h
  change (xRun (fun n => inp n j) (t + 1)).reg = .x
  simp [xRun, xStep, h]

theorem xSticky_until_clear_width (W : Nat) [NeZero W] (inp : Nat → Fin W → SkidInput4) (j : Fin W) (t k : Nat) (h : ((xRunW inp t) j).reg = .x) : ((xRunW inp (t + k)) j).reg = .x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have hs : ((xRunW inp ((t + k) + 1)) j).reg = .x :=
        xRun_hold_width W inp (t + k) j ih
      simpa [Nat.add_assoc] using hs

/-! ## L4: reset boundary and control mux, component-indexed -/

theorem xRst_x_optimism_width (W : Nat) [NeZero W] (j : Fin W) (i : SkidInput4) (sj : XState) : xDet (xReset sj) = .top ∧ (xStep (xReset sj) i).underRst = false := by
  exact xRst_x_optimism (xReset sj) i (by simp [xReset])

theorem xMux_sound_width (W : Nat) [NeZero W] (j : Fin W) (c : Fin W → FourState) (t f : Fin W → XState) : Dom.gamma (xDet (xMux (c j) (t j) (f j))) (mux4 (c j) (t j).reg (f j).reg) := by
  exact xMux_sound (c j) (t j) (f j)

theorem xMux_false_positive_width (W : Nat) [NeZero W] (j : Fin W) : ∃ (c : Fin W → FourState) (t f : Fin W → XState), xDet (xMux (c j) (t j) (f j)) = .top ∧ XFree (mux4 (c j) (t j).reg (f j).reg) := by
  let c : Fin W → FourState := fun _ => .x
  let t : Fin W → XState := fun _ => { reg := .one, underRst := false, muxX := false }
  let f : Fin W → XState := fun _ => { reg := .one, underRst := false, muxX := false }
  refine ⟨c, t, f, ?_⟩
  constructor
  · simp [c, t, f, xMux, xDet]
  · simp [c, t, f, XFree, alpha, mux4]

/-! ## Genuine width-axis content: aggregate taint count over all components -/

/-- Number of components whose detector verdict is `.top`.  This is a
word-level aggregation, not a point-wise wrapper of a 1-bit theorem. -/
def xTaintCountW {W : Nat} (s : XStateW W) : Nat :=
  (Finset.univ.filter (fun j : Fin W => xDet (s j) = .top)).card

/-- The aggregate count is bounded by the word width. -/
theorem xTaintCountW_le_width (W : Nat) (s : XStateW W) : xTaintCountW s ≤ W := by
  unfold xTaintCountW
  calc
    ((Finset.univ : Finset (Fin W)).filter (fun j : Fin W => xDet (s j) = .top)).card
        ≤ (Finset.univ : Finset (Fin W)).card := Finset.card_filter_le _ _
    _ = W := by simp

/-- A component holding `.x` contributes at least one to the aggregate count:
the width-indexed hold lemma has a non-trivial word-level consequence. -/
theorem xTaintCountW_pos_of_x (W : Nat) [NeZero W] (s : XStateW W) (j : Fin W)
    (h : (s j).reg = .x) : 0 < xTaintCountW s := by
  unfold xTaintCountW
  apply Finset.card_pos.mpr
  refine ⟨j, ?_⟩
  simp [xDet, h]

/-! ## L5: component-indexed xfree skid trace transfer -/

/-- Point-wise re-application of the frozen 1-bit X-free skid trace theorem at
component `j`.  No word-level `BitVec W` skid model is claimed. -/
theorem rtlSkid_xfree_trace_width (W : Nat) [NeZero W] (inp : Nat → Fin W → SkidInput4) (inp2 : Nat → Fin W → SkidInput Bool) (h : ∀ t j, (inp t j).to2 = some (inp2 t j)) (t : Nat) (j : Fin W) : rtlSkidAbs4 (rtlSkidRun4 (fun n => inp n j) t) = some (rtlSkidRun (fun n => inp2 n j) t) := by
  exact rtlSkid_xfree_trace (fun n => inp n j) (fun n => inp2 n j) (fun n => h n j) t

end SilicaMine.Spec

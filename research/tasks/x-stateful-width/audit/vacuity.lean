import SilicaMine.Spec.StatefulXDetectorWidth

/-!
# Vacuity witnesses for `x-stateful-width` (issue #67)

Concrete W = 2 and W = 1 instantiations of every width theorem's hypothesis,
as required by `acceptance.vacuity_witness`:

* W = 2, j = 0: `(s 0).reg = .x` while `(i 0).inData = .one`, so the hold
  fact is non-trivial (the sampled input would have supplied a different
  value);
* W = 2, j = 1: `(s 1).reg = .one`, reset gives `xDet (xReset (s 1)) = .top`
  and one step deasserts the local reset flag;
* W = 2, j = 1 with a `.z` register: `.z` is overwritten by the input, not
  held (the `.z`-sticky mutant is rejected);
* `mux4 .x .one .one = .one` is X-free while the detector reports `.top`,
  so the false-positive witness is real;
* W = 1 reduces `xHold_step_width` to the existing 1-bit `xHold_step`.

`[NeZero W]` rules out W = 0; the W = 2 witness above shows the constraint is
not the only instance.  This file contains concrete instantiations, not proofs
that replace the production ones.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## Concrete W = 2 bundle -/

/-- Component 0 holds `.x`; component 1 is known (`.one`). -/
def w2State : Fin 2 → XState := fun j =>
  if j = 0 then { reg := .x, underRst := false, muxX := false }
  else { reg := .one, underRst := false, muxX := false }

/-- Component 0 would supply `.one`; component 1 supplies `.zero`. -/
def w2Input : Fin 2 → SkidInput4 := fun j =>
  if j = 0 then { inValid := .one, inData := .one, outReady := .one }
  else { inValid := .one, inData := .zero, outReady := .one }

example : (w2State 0).reg = .x := by simp [w2State]
example : (w2State 1).reg = .one := by simp [w2State]
example : (w2Input 0).inData = .one := by simp [w2Input]

/-- The leaf hypothesis is satisfiable at j = 0 and the output holds `.x`. -/
example : (xStepW w2State w2Input 0).reg = .x :=
  xHold_step_width 2 w2State w2Input 0 (by simp [w2State])

/-- Non-triviality: the held value differs from the sampled input, so a
mutant that clears `.x` to the input value is detected. -/
example : (xStepW w2State w2Input 0).reg ≠ (w2Input 0).inData := by
  simp [xStepW, xStep, w2State, w2Input]

/-- The same hold fact also holds at j = 1 when that component holds `.x`. -/
def w2XBoth : Fin 2 → XState := fun _ => { reg := .x, underRst := false, muxX := false }

example : (xStepW w2XBoth w2Input 1).reg = .x :=
  xHold_step_width 2 w2XBoth w2Input 1 (by simp [w2XBoth])

/-- Multi-cycle stickiness is instantiated, not merely stated. -/
def w2Stream : Nat → Fin 2 → SkidInput4
  | 0, _ => ⟨.one, .x, .zero⟩
  | _ + 1, _ => ⟨.zero, .one, .zero⟩

example : ((xRunW w2Stream 1) 0).reg = .x := by
  simp [xRunW, xRun, xStep, w2Stream]

example : ((xRunW w2Stream 8) 0).reg = .x :=
  xSticky_until_clear_width 2 w2Stream 0 1 7 (by
    simp [xRunW, xRun, xStep, w2Stream])

/-! ## Reset boundary at W = 2, j = 1 -/

/-- Reset of the known component 1 is conservative (`.top`) and the flag
deasserts after one step. -/
example : xDet (xReset (w2State 1)) = .top ∧
    (xStep (xReset (w2State 1)) (w2Input 1)).underRst = false :=
  xRst_x_optimism_width 2 (1 : Fin 2) (w2Input 1) (w2State 1)

/-- `.z` is NOT sticky: at j = 1 a `.z` register takes `.zero` from its input. -/
def w2ZState : Fin 2 → XState := fun j =>
  if j = 0 then { reg := .x, underRst := false, muxX := false }
  else { reg := .z, underRst := false, muxX := false }

def w2ZeroInput : Fin 2 → SkidInput4 := fun _ =>
  { inValid := .one, inData := .zero, outReady := .one }

example : (xStepW w2ZState w2ZeroInput 1).reg = .zero := by
  simp [xStepW, xStep, w2ZState, w2ZeroInput]

/-! ## Component-indexed control mux and false positive -/

/-- A known state used at both mux branches. -/
abbrev w2One : XState := { reg := .one, underRst := false, muxX := false }

example : mux4 .x .one .one = .one := by simp [mux4]
example : XFree (mux4 .x .one .one) := by simp [XFree, alpha, mux4]

/-- Concrete false-positive witness at component 0: the mux result is X-free
but the state-level detector says `.top`. -/
example : xDet (xMux .x w2One w2One) = .top ∧ XFree (mux4 .x .one .one) := by
  constructor
  · simp [xMux, xDet]
  · simp [XFree, alpha, mux4]

/-- The width-indexed existential theorem instantiates at W = 2, j = 0. -/
example : ∃ (c : Fin 2 → FourState) (t f : Fin 2 → XState),
      xDet (xMux (c 0) (t 0) (f 0)) = .top ∧
        XFree (mux4 (c 0) (t 0).reg (f 0).reg) :=
  xMux_false_positive_width 2 (0 : Fin 2)

/-- Component-indexed mux soundness is also instantiated. -/
example : Dom.gamma (xDet (xMux (w2ZState 0).reg w2One w2One))
    (mux4 (w2ZState 0).reg w2One.reg w2One.reg) :=
  xMux_sound_width 2 (0 : Fin 2) (fun j => (w2ZState j).reg)
    (fun _ => w2One) (fun _ => w2One)

/-! ## W = 1 reduction to the frozen 1-bit theorem -/

def w1State : Fin 1 → XState := fun _ => { reg := .x, underRst := false, muxX := false }
def w1Input : Fin 1 → SkidInput4 := fun _ => { inValid := .one, inData := .one, outReady := .one }

example : (xStepW w1State w1Input 0).reg = .x :=
  xHold_step_width 1 w1State w1Input 0 (by simp [w1State])

/-- The width lift at W = 1 is definitionally the 1-bit theorem's target. -/
example : (xStepW w1State w1Input 0) = xStep (w1State 0) (w1Input 0) := rfl

example : (xStep (w1State 0) (w1Input 0)).reg = .x :=
  xHold_step (w1State 0) (w1Input 0) (by simp [w1State])

end SilicaMine.Spec

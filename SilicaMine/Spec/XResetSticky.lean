import SilicaMine.Spec.XStickyLatency

/-!
# Async-reset release X: reset-seeded register stays X (issue #85)

Additive artifact extension of the frozen stateful X carrier and the frozen
#73 latency blind-spot module.  The new circuit `xResetInitCircuit` is seeded
with the width image of frozen `xReset` (register `.x`, reset flag asserted)
and transitions with frozen `xStepW`.  One step deasserts the reset flag
(frozen `xStep_clear`) but never clears the register X, and this persistence
holds for *every* input stream, by induction over the `SeqCircuit` run using
frozen `xHold_step_width` -- not via the known-zero-initialised `xRunW`
trajectory, which would need an injection hypothesis.  Consequently no
finite bound clears the X (contrast with a Bool bounded clean release), and
against the frozen X-free ideal `xFreeStreamSpec` the observation gap at
cycle `1 + l` versus cycle `1` is exactly 1, blocking every sub-unity
`LatencyRefines` claim.  The witness stream for the latency block is
all-known: the reset origin, not an injected input sample, does the work.

`xTopObs` and `xFreeStreamSpec` are the frozen #73 declarations from
`SilicaMine.Spec.XStickyLatency`, imported verbatim and never redefined.
No frozen definition or theorem is edited, weakened or restated.  There is
no resolution-after-window claim (frozen `xStep` never clears `.x`), no
metastability-window physics, no new pin, and no mathematical novelty:
REFORMALIZATION.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## Frozen new definition -/

/-- The reset-seeded sequential circuit: the initial state is the width image
of frozen `xReset` (register `.x`, reset flag asserted, mux marker cleared),
the transition is the frozen absorbing `xStepW`, and the output is the state. -/
def xResetInitCircuit (W : Nat) : SeqCircuit (XStateW W) (SkidInput4W W) (XStateW W) where
  init := fun _ => { reg := .x, underRst := true, muxX := false }
  next s i := fun j => xStepW s i j
  out s := s

/-! ## L1--L2: one-bit leaves -/

/-- Leaf: one frozen step from a reset state keeps the register X, for every
sampled input.  Closes by frozen `xReset_reg_is_x` and frozen `xHold_step`. -/
theorem xResetRelease_sticky_after_step (s : XState) (i : SkidInput4) :
    (xStep (xReset s) i).reg = .x :=
  xHold_step (xReset s) i (xReset_reg_is_x s).1

/-- Flag/reg separation (1-bit): the frozen step deasserts the reset flag
(`xStep_clear`) but never clears the register X. -/
theorem xResetRelease_flag_clears_reg_stays_x (s : XState) (i : SkidInput4) :
    (xStep (xReset s) i).underRst = false ∧ (xStep (xReset s) i).reg = .x :=
  ⟨xStep_clear s i, xResetRelease_sticky_after_step s i⟩

/-! ## L3: width one-step from the reset-seeded circuit -/

/-- Width form of flag/reg separation at cycle 1: for every input stream the
reset flag is deasserted while the register is still `.x`.  The initial
component is the `xReset` image, so the 1-bit separation applies at `j`. -/
theorem xResetInit_eval_one (W : Nat) [NeZero W] (inp : Nat → SkidInput4W W) (j : Fin W) :
    (((xResetInitCircuit W).eval inp 1) j).reg = .x ∧
      (((xResetInitCircuit W).eval inp 1) j).underRst = false := by
  have hcomp : ((xResetInitCircuit W).eval inp 1) j =
      xStep (xReset { reg := .zero, underRst := false, muxX := false }) (inp 0 j) := by
    simp [SeqCircuit.eval, SeqCircuit.run, xResetInitCircuit, xStepW, xReset]
  rw [hcomp]
  exact ⟨xResetRelease_sticky_after_step _ _, (xResetRelease_flag_clears_reg_stays_x _ _).1⟩

/-! ## L4: forall-input persistence (independent F1 theorem) -/

/-- For every input stream, every component and every `k`, the reset-seeded
register holds `.x` at cycle `1 + k`.  Induction on `k` over the
`SeqCircuit` run: the base is `xResetInit_eval_one`, and the step is frozen
`xHold_step_width` at the run state.  This is deliberately not the
`xRunW` trajectory used by #73, whose initial state is known-zero and whose
persistence needs an injection hypothesis. -/
theorem xResetInit_eval_reg_x_all (W : Nat) [NeZero W] (inp : Nat → SkidInput4W W)
    (k : Nat) (j : Fin W) :
    (((xResetInitCircuit W).eval inp (1 + k)) j).reg = .x := by
  induction k with
  | zero => simpa using (xResetInit_eval_one W inp j).1
  | succ k ih =>
      have hstep : (((xResetInitCircuit W).eval inp ((1 + k) + 1)) j).reg = .x := by
        have hrun : (((xResetInitCircuit W).run inp (1 + k)) j).reg = .x := ih
        simp only [SeqCircuit.eval, SeqCircuit.run, xResetInitCircuit, xStepW]
        exact xHold_step_width W _ _ j hrun
      have harith : 1 + (k + 1) = (1 + k) + 1 := by omega
      rw [harith]
      exact hstep

/-! ## L5: unbounded persistence -/

/-- No finite bound clears the reset-origin X: for every bound `B` some cycle
`1 + k` with `B < k` still holds `.x`.  Corollary of the forall-input
persistence at any fixed (e.g. all-known) stream with `k := B + 1`. -/
theorem xResetRelease_unbounded_persistence (W : Nat) [NeZero W] (j : Fin W) (B : Nat) :
    ∃ (inp : Nat → SkidInput4W W) (k : Nat), B < k ∧
      (((xResetInitCircuit W).eval inp (1 + k)) j).reg = .x :=
  ⟨fun _ _ => { inValid := .one, inData := .one, outReady := .one }, B + 1,
    Nat.lt_succ_self B,
    xResetInit_eval_reg_x_all W _ (B + 1) j⟩

/-! ## L6: vacuity witness -/

/-- G4 vacuity witness: the all-known stream already exhibits the reset-origin
X at cycle `1 + l`, while the frozen X-free ideal observes a known bit
(observation 0) at cycle 1.  The witness is all-known, not an injection. -/
theorem xResetSticky_nonvacuous (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    ∃ inp : Nat → SkidInput4W W,
      (((xResetInitCircuit W).eval inp (1 + l)) j).reg = .x ∧
        xTopObs j (xFreeStreamSpec j false inp 1) = 0 := by
  refine ⟨fun _ _ => { inValid := .one, inData := .one, outReady := .one }, ?_, ?_⟩
  · exact xResetInit_eval_reg_x_all W _ l j
  · simp [xFreeStreamSpec, xTopObs, xDet]

/-! ## L7: headline -/

/-- **Reset-release blind spot.**  For every positive width, component, shift
and `ε < 1`, `LatencyRefines` fails against the frozen X-free ideal: at the
all-known stream the reset-seeded circuit observes 1 at cycle `1 + l`
(frozen `xTopObs_reg_x_eq_one` plus forall-input persistence) while the ideal
observes 0 at cycle 1, so the gap is exactly 1 and `1 ≤ ε` contradicts `hε`.
The reset init does the work; no injection stream is used. -/
theorem xResetRelease_blocks_latencyRefines (W : Nat) [NeZero W] (j : Fin W) (l : Nat)
    {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs j) ε l (xResetInitCircuit W) (xFreeStreamSpec j false) := by
  intro h
  have hcirc : xTopObs j
      ((xResetInitCircuit W).eval
        (fun _ _ => { inValid := .one, inData := .one, outReady := .one }) (1 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _ (xResetInit_eval_reg_x_all W _ l j)
  have hspec : xTopObs j (xFreeStreamSpec j false
      (fun _ _ => { inValid := .one, inData := .one, outReady := .one }) 1) = 0 := by
    simp [xFreeStreamSpec, xTopObs, xDet]
  have hle := h (fun _ _ => { inValid := .one, inData := .one, outReady := .one }) 1
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

end SilicaMine.Spec

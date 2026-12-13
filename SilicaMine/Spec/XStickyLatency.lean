import SilicaMine.Spec.StatefulXDetector
import SilicaMine.Spec.StatefulXDetectorWidth
import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Spec.XOptimismCheck
import SilicaMine.Core.Circuit
import SilicaMine.Core.LatencyRefinement
import SilicaMine.Core.CostRefinement
import SilicaMine.Spec.RtlCost

/-!
# Stateful X vs timing: a kernel-checked latency blind spot (issue #73, candidate 4)

Additive artifact extension of the frozen width-generic stateful X detector and
the frozen `LatencyRefines` / `CostRefines` relations.  A reset-free sticky X
carrier is injected into a `SeqCircuit`; against an X-free ideal stream
specification it refutes every sub-unity (`ε < 1`) latency claim, because an X
injected at component `j` at cycle 0 persists (`xSticky_until_clear_width`) to
the evaluation cycle `1 + l` while the ideal observes a known bit at cycle 1 —
an observation gap of exactly 1, the same shape as
`axi_write_no_const_latency` but driven by sticky X instead of handshake skew.

Everything is new-module-local: no frozen definition, theorem statement or
proof is edited.  There is no full Verilog X semantics, no new pin, no new cost
API, no external tool and no `decide`/`native_decide` in the trusted core.

**Repair half (contract's `xDefault_recovers_latency`) is KILLED and is NOT
proved here.**  Its frozen premise `hdef : ∀ inp t, XDefaultAt inp j (t + l) d`
quantifies over *every* input stream, so it forces every stream to hold a known
bit at component `j` at every cycle `≥ l`; no stream family satisfies it.  The
repair theorem can therefore only hold vacuously (from a false premise) and
establishes no X-default recovery.  Two kernel-checked unsatisfiability facts
below (`l = 0, d = true` and `l = 2, d = false`) demonstrate this.  The frozen
signature is kept verbatim in `sketches/Skeleton.lean` and is not weakened;
no recovery theorem is fabricated.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## Frozen new definitions (G1) -/

/-- The X-shadow sequential circuit: state is the width-indexed detector state,
the transition is the frozen absorbing `xStepW`, and the output is the state. -/
def xShadowCircuit (W : Nat) : SeqCircuit (XStateW W) (SkidInput4W W) (XStateW W) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := fun j => xStepW s i j
  out s := s

/-- Observation: a `.top` detector verdict contributes 1, a known bit 0. -/
def xTopObs {W : Nat} (j : Fin W) (s : XStateW W) : ℝ :=
  if xDet (s j) = .top then 1 else 0

/-- X-free ideal stream specification: at component `j` the observed bit is
the known image of `(inp t j).inData`, with X/Z defaulted to `d`; all other
components are known zero. -/
def xFreeStreamSpec {W : Nat} (j : Fin W) (d : Bool) :
    StreamSpec (SkidInput4W W) (XStateW W) :=
  fun inp t k =>
    let b : Bool := match (inp t j).inData with
      | .one => true | .zero => false | _ => d
    if k = j then { reg := if b then .one else .zero, underRst := false, muxX := false }
    else { reg := .zero, underRst := false, muxX := false }

/-- X-default interpretation of an observation: a known bit is that bit, any
uncertain verdict is the explicit default `d`. -/
def xDefObs {W : Nat} (j : Fin W) (d : Bool) (s : XStateW W) : ℝ :=
  match xDet (s j) with
  | .cst b => if b then 1 else 0
  | _ => if d then 1 else 0

/-- Explicit X-default premise: the sample at component `j` and cycle `τ` is
the known bit chosen by `d`. -/
def XDefaultAt {W : Nat} (inp : Nat → SkidInput4W W) (j : Fin W) (τ : Nat) (d : Bool) : Prop :=
  (inp τ j).inData = if d then .one else .zero

/-! ## Leaf bridges -/

/-- The new `SeqCircuit` trajectory is pointwise the frozen `xRunW`
trajectory, so `xSticky_until_clear_width` transfers verbatim. -/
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

/-- Observation leaf: a tainted (top) component contributes exactly 1. -/
theorem xTopObs_top_eq_one {W : Nat} (j : Fin W) (s : XStateW W)
    (h : xDet (s j) = .top) : xTopObs j s = 1 := by
  simp [xTopObs, h]

/-- Companion leaf: a component whose register holds `.x` is observed as 1
regardless of the two Boolean flags (both `.top` branches agree). -/
theorem xTopObs_reg_x_eq_one {W : Nat} (j : Fin W) (s : XStateW W)
    (h : (s j).reg = .x) : xTopObs j s = 1 := by
  simp [xTopObs, xDet, h]

/-! ## Concrete X-injecting stream and the gap-1 witness -/

/-- Adversarial stream: at cycle 0 component `j` samples `.x`; every other
sample is the known `.one`. -/
def xInjectStream {W : Nat} (j : Fin W) : Nat → SkidInput4W W := fun n k =>
  if k = j ∧ n = 0 then { inValid := .one, inData := .x, outReady := .one }
  else { inValid := .one, inData := .one, outReady := .one }

/-- One step after the injection the register holds `.x`; stickiness carries
it to every later cycle, in particular the evaluated cycle `1 + l`. -/
theorem xInjectStream_reg_x_at_eval (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    (((xShadowCircuit W).eval (xInjectStream j) (1 + l)) j).reg = .x := by
  have h1 : (xRunW (xInjectStream j) 1 j).reg = .x := by
    simp [xRunW, xRun, xStep, xInjectStream]
  have h2 : (xRunW (xInjectStream j) (1 + l) j).reg = .x :=
    xSticky_until_clear_width W (xInjectStream j) j 1 l h1
  rw [xShadow_eval_eq_xRunW]
  exact h2

/-- The X-free ideal spec observes a known bit (hence `xTopObs = 0`) at cycle
1 on the injected stream. -/
theorem xInjectStream_spec_zero {W : Nat} (j : Fin W) :
    xTopObs j (xFreeStreamSpec j false (xInjectStream j) 1) = 0 := by
  simp [xFreeStreamSpec, xTopObs, xDet, xInjectStream]

/-- G4 vacuity witness: hypotheses satisfiable and non-trivial at every
`W ≥ 1`, `j`, `l` (in particular at `W = 2, j = 0`). -/
theorem xSticky_latency_nonvacuous (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    ∃ inp : Nat → SkidInput4W W,
      (((xShadowCircuit W).eval inp (1 + l)) j).reg = .x ∧
      xTopObs j (xFreeStreamSpec j false inp 1) = 0 := by
  refine ⟨xInjectStream j, ?_, ?_⟩
  · exact xInjectStream_reg_x_at_eval W j l
  · exact xInjectStream_spec_zero j

/-! ## L4a: the impossibility core -/

/-- **Blind spot.**  For every positive width, component, shift and `ε < 1`,
`LatencyRefines` fails: the injected stream makes the circuit observe 1 at
`1 + l` while the X-free ideal observes 0 at cycle 1, so the inequality
collapses to `1 ≤ ε`, contradicting `hε`. -/
theorem xSticky_blocks_latencyRefines (W : Nat) [NeZero W] (j : Fin W) (l : Nat)
    {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs j) ε l (xShadowCircuit W) (xFreeStreamSpec j false) := by
  intro h
  have hcirc : xTopObs j ((xShadowCircuit W).eval (xInjectStream j) (1 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _ (xInjectStream_reg_x_at_eval W j l)
  have hspec : xTopObs j (xFreeStreamSpec j false (xInjectStream j) 1) = 0 :=
    xInjectStream_spec_zero j
  have hle := h (xInjectStream j) 1
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

/-! ## KILLED repair half: the frozen premise is unsatisfiable (kernel-checked) -/

/-- The frozen repair premise quantifies over *every* stream (`∀ inp t`), so at
`l = 0, d = true` it would require every stream to sample `.one` at component
`j` at every cycle.  The all-zero stream refutes it.  Hence the repair theorem
`xDefault_recovers_latency` can only hold vacuously (from a false premise) and
establishes no X-default recovery. -/
theorem xDefault_recovers_latency_premise_unsat_l0 (W : Nat) [NeZero W] (j : Fin W) :
    ¬ (∀ (inp : Nat → SkidInput4W W) (t : Nat), XDefaultAt inp j (t + 0) true) := by
  intro hdef
  have h := hdef (fun _ _ => { inValid := .one, inData := .zero, outReady := .one }) 0
  simp [XDefaultAt] at h

/-- Same at `l = 2, d = false`: the premise would require every stream to
sample `.zero` at component `j` from cycle 2 on; the all-one stream refutes it. -/
theorem xDefault_recovers_latency_premise_unsat_l2 (W : Nat) [NeZero W] (j : Fin W) :
    ¬ (∀ (inp : Nat → SkidInput4W W) (t : Nat), XDefaultAt inp j (t + 2) false) := by
  intro hdef
  have h := hdef (fun _ _ => { inValid := .one, inData := .one, outReady := .one }) 0
  simp [XDefaultAt] at h

end SilicaMine.Spec

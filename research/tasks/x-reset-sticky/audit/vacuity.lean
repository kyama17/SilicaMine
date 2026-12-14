import SilicaMine.Spec.XResetSticky

/-!
# Vacuity witnesses for `x-reset-sticky` (issue #85)

All witnesses are concrete `W = 2, j = 0` instantiations; `[NeZero W]`
already excludes `W = 0`, and the theorems are proved for every positive
width.

* reset-origin persistence: the all-known stream's register is `.x` at
  cycle `1 + l` (here `l = 3`), even though no input sample is ever X;
* flag/reg separation at cycle 1: `underRst = false` while `reg = .x`;
* gap-1 witness: the circuit observes 1 at `1 + l` while the frozen
  X-free ideal observes a known bit (observation 0) at cycle 1, so the
  `LatencyRefines` inequality collapses to `1 ≤ ε` for every `ε < 1`;
* unbounded persistence: some cycle beyond bound 50 still holds `.x`.

This file contains concrete instantiations, not replacements for the proofs.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-- All-known stream at `W = 2`: every component samples `.one` at every
cycle.  No input ever supplies `.x`, so any X present is reset-origin. -/
def w2AllKnown : Nat → SkidInput4W 2 := fun _ _ =>
  { inValid := .one, inData := .one, outReady := .one }

/-! ## Reset-origin persistence at W = 2, j = 0 -/

/-- The reset-seeded register is `.x` at cycle `1 + 3` under the all-known
stream: persistence for every input, not an injection effect. -/
example : (((xResetInitCircuit 2).eval w2AllKnown (1 + 3)) 0).reg = .x :=
  xResetInit_eval_reg_x_all 2 w2AllKnown 3 0

/-- The same persistence instantiated for an arbitrary (here universally
quantified) input stream and shift. -/
example (inp : Nat → SkidInput4W 2) (l : Nat) :
    (((xResetInitCircuit 2).eval inp (1 + l)) 0).reg = .x :=
  xResetInit_eval_reg_x_all 2 inp l 0

/-- The other component behaves the same in this uniform-init circuit. -/
example : (((xResetInitCircuit 2).eval w2AllKnown (1 + 4)) 1).reg = .x :=
  xResetInit_eval_reg_x_all 2 w2AllKnown 4 1

/-! ## Flag/reg separation at cycle 1 -/

/-- At cycle 1 the reset flag has cleared but the register is still `.x`. -/
example : (((xResetInitCircuit 2).eval w2AllKnown 1) 0).underRst = false ∧
    (((xResetInitCircuit 2).eval w2AllKnown 1) 0).reg = .x :=
  ⟨(xResetInit_eval_one 2 w2AllKnown 0).2, (xResetInit_eval_one 2 w2AllKnown 0).1⟩

/-- 1-bit separation instantiated at a concrete known state and input. -/
example : (xStep (xReset { reg := .one, underRst := false, muxX := true })
    { inValid := .one, inData := .one, outReady := .one }).underRst = false ∧
    (xStep (xReset { reg := .one, underRst := false, muxX := true })
    { inValid := .one, inData := .one, outReady := .one }).reg = .x :=
  xResetRelease_flag_clears_reg_stays_x _ _

/-! ## Gap-1 witness against the frozen X-free ideal -/

/-- Circuit observation at `1 + 3` is 1 (frozen top-observation leaf). -/
example : xTopObs (0 : Fin 2) ((xResetInitCircuit 2).eval w2AllKnown (1 + 3)) = 1 :=
  xTopObs_reg_x_eq_one 0 _ (xResetInit_eval_reg_x_all 2 w2AllKnown 3 0)

/-- Ideal observation at cycle 1 is 0: the all-known sample is a known bit. -/
example : xTopObs (0 : Fin 2) (xFreeStreamSpec (0 : Fin 2) false w2AllKnown 1) = 0 := by
  simp [xFreeStreamSpec, xTopObs, xDet, w2AllKnown]

/-- The non-vacuity witness is satisfiable at `W = 2, j = 0, l = 3`. -/
example : ∃ inp : Nat → SkidInput4W 2,
      (((xResetInitCircuit 2).eval inp (1 + 3)) 0).reg = .x ∧
      xTopObs (0 : Fin 2) (xFreeStreamSpec (0 : Fin 2) false inp 1) = 0 :=
  xResetSticky_nonvacuous 2 0 3

/-- The blind spot instantiates for every sub-unity budget, e.g. `ε = 1/2`. -/
example : ¬ LatencyRefines (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 3
    (xResetInitCircuit 2) (xFreeStreamSpec (0 : Fin 2) false) :=
  xResetRelease_blocks_latencyRefines 2 0 3 (by norm_num)

/-! ## Unbounded persistence -/

/-- Some cycle beyond bound 50 still holds `.x`: no finite bound clears it. -/
example : ∃ (inp : Nat → SkidInput4W 2) (k : Nat), 50 < k ∧
    (((xResetInitCircuit 2).eval inp (1 + k)) 0).reg = .x :=
  xResetRelease_unbounded_persistence 2 0 50

end SilicaMine.Spec

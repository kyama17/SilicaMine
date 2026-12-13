import SilicaMine.Spec.XStickyLatency

/-!
# Vacuity witnesses for `x-timing-latency` (issue #73, candidate 4)

All witnesses are concrete `W = 2, j = 0` instantiations; `[NeZero W]` already
excludes `W = 0`, and the theorem is proved for every positive width.

* cycle-0 `.x` at component 0 persists (via `xSticky_until_clear_width`) to the
  evaluated cycle `1 + l`;
* the injected stream gives `xTopObs = 1` at `1 + l` and `0` in the X-free ideal
  at cycle 1, so the `LatencyRefines` inequality collapses to `1 ≤ ε` and
  contradicts every `ε < 1`;
* the X-default interpretation *does* agree with the ideal at `l = 1` on a
  concrete stream satisfying `XDefaultAt` (the repair idea is not vacuous);
* the two kernel-checked refutations of the frozen general repair statement are
  instantiated at `W = 2, j = 0` (`l = 0, d = true` and `l = 2, d = false`).

This file contains concrete instantiations, not replacements for the proofs.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## Sticky-X impossibility at W = 2, j = 0 -/

/-- The injected stream's X is present at the evaluation cycle `1 + 3`. -/
example : (xRunW (xInjectStream (0 : Fin 2)) (1 + 3) 0).reg = .x := by
  apply xSticky_until_clear_width 2 (xInjectStream (0 : Fin 2)) 0 1 3
  simp [xRunW, xRun, xStep, xInjectStream]

/-- The circuit trajectory agrees with `xRunW` at the same witness. -/
example : ((xShadowCircuit 2).eval (xInjectStream (0 : Fin 2)) (1 + 3)) 0 =
    xRunW (xInjectStream (0 : Fin 2)) (1 + 3) 0 :=
  xShadow_eval_eq_xRunW 2 (xInjectStream (0 : Fin 2)) (1 + 3) 0

/-- Top observation leaf instantiated at a component holding `.x`. -/
example (s : XStateW 2) (h : xDet (s 0) = .top) : xTopObs (0 : Fin 2) s = 1 :=
  xTopObs_top_eq_one (0 : Fin 2) s h

/-- The non-vacuity witness is satisfiable and genuinely two-valued. -/
example : ∃ inp : Nat → SkidInput4W 2,
      (((xShadowCircuit 2).eval inp (1 + 3)) 0).reg = .x ∧
      xTopObs (0 : Fin 2) (xFreeStreamSpec (0 : Fin 2) false inp 1) = 0 :=
  xSticky_latency_nonvacuous 2 0 3

/-- The blind spot instantiates for every sub-unity budget, e.g. `ε = 1/2`. -/
example : ¬ LatencyRefines (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 3
    (xShadowCircuit 2) (xFreeStreamSpec (0 : Fin 2) false) :=
  xSticky_blocks_latencyRefines 2 0 3 (by norm_num)

/-! ## X-default recovery witness that *does* hold (shift one) -/

/-- W = 2 stream: component 0 samples `.x` at cycle 0 and the default `.one`
at every later cycle; component 1 is a known zero throughout. -/
def w2RepairStream : Nat → SkidInput4W 2 := fun n k =>
  if k = 0 then
    if n = 0 then { inValid := .one, inData := .x, outReady := .one }
    else { inValid := .one, inData := .one, outReady := .one }
  else { inValid := .one, inData := .zero, outReady := .one }

/-- The explicit premise `XDefaultAt` is satisfiable at shift one. -/
example (t : Nat) : XDefaultAt w2RepairStream 0 (t + 1) true := by
  cases t with
  | zero => simp [XDefaultAt, w2RepairStream]
  | succ n => simp [XDefaultAt, w2RepairStream]

/-- Concrete recovery: the X-default observation agrees with the X-free ideal
at cycles `t + 1` versus `t`, for `t = 0, 1, 2`.  The sticky X is defaulted to
`true`, which is exactly the ideal's known bit at those cycles. -/
example : xDefObs (0 : Fin 2) true ((xShadowCircuit 2).eval w2RepairStream 1) =
    xDefObs (0 : Fin 2) true (xFreeStreamSpec (0 : Fin 2) true w2RepairStream 0) := by
  simp [SeqCircuit.eval, xShadowCircuit, xStepW, xStep, xFreeStreamSpec,
    xDefObs, xDet, w2RepairStream]

example : xDefObs (0 : Fin 2) true ((xShadowCircuit 2).eval w2RepairStream 2) =
    xDefObs (0 : Fin 2) true (xFreeStreamSpec (0 : Fin 2) true w2RepairStream 1) := by
  simp [SeqCircuit.eval, xShadowCircuit, xStepW, xStep, xFreeStreamSpec,
    xDefObs, xDet, w2RepairStream]

example : xDefObs (0 : Fin 2) true ((xShadowCircuit 2).eval w2RepairStream 3) =
    xDefObs (0 : Fin 2) true (xFreeStreamSpec (0 : Fin 2) true w2RepairStream 2) := by
  simp [SeqCircuit.eval, xShadowCircuit, xStepW, xStep, xFreeStreamSpec,
    xDefObs, xDet, w2RepairStream]

/-! ## The frozen general repair claim is refuted at W = 2, j = 0 -/

/-- `l = 0, d = true`: the frozen repair premise forces *every* stream to hold
`.one` at component 0; the all-zero stream refutes it, so repair is vacuous. -/
example : ¬ (∀ (inp : Nat → SkidInput4W 2) (t : Nat), XDefaultAt inp 0 (t + 0) true) :=
  xDefault_recovers_latency_premise_unsat_l0 2 0

/-- `l = 2, d = false`: the premise forces every stream to hold `.zero` from
cycle 2 on; the all-one stream refutes it. -/
example : ¬ (∀ (inp : Nat → SkidInput4W 2) (t : Nat), XDefaultAt inp 0 (t + 2) false) :=
  xDefault_recovers_latency_premise_unsat_l2 2 0

end SilicaMine.Spec

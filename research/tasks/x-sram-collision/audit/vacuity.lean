import SilicaMine.Spec.XSramCollision

/-!
# Vacuity witnesses for `x-sram-collision` (issue #87)

Concrete `D = 2, a = 0, b = 1` instantiations:

* collision at cell `0` with known `din = .one` taints only the target
  (register `.x` at cycle 1) while the clean neighbour cell `1` stays the
  known-zero init cell — no whole-array taint;
* the tainted cell persists to cycle `1 + l`, including under a later
  other-address collision write, a later write to itself, and a no-write
  cycle (`memStep_preserves_x` instances);
* gap 1: the circuit observes 1 at `1 + l` while the transported frozen
  X-free ideal observes 0 at cycle 1, and the `ε = 1 / 2` headline instance
  fails `LatencyRefines`.

This file contains concrete instantiations, not replacements for the proofs.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-- Concrete two-cell state: cell `0` already `.x`, cell `1` known zero. -/
def w2TaintedState : XStateW 2 := fun k =>
  if k = 0 then { reg := .x, underRst := false, muxX := false }
  else { reg := .zero, underRst := false, muxX := false }

/-- A collision write at the *other* address `1`. -/
def w2OtherCollision : SRAMInput 2 :=
  { waddr := 1, raddr := 1, we := .one, re := .one, din := .one }

/-- A non-collision write to the tainted cell itself. -/
def w2SelfWrite : SRAMInput 2 :=
  { waddr := 0, raddr := 1, we := .one, re := .zero, din := .one }

/-- A no-write (read-only) cycle. -/
def w2NoWrite : SRAMInput 2 :=
  { waddr := 0, raddr := 0, we := .zero, re := .one, din := .one }

/-! ## Collision taints only the target at D = 2 -/

/-- The frozen non-vacuity witness itself: target `.x`, neighbour preserved
as the known-zero init cell, ideal observation 0 at cycle 1 (gap 1). -/
example : ∃ inp : Nat → SRAMInput 2,
      (((memCircuit 2).eval inp 1) 0).reg = .x ∧
      ((memCircuit 2).eval inp 1) 1 = { reg := .zero, underRst := false, muxX := false } ∧
      xTopObs 0 (memFreeStreamSpec 0 false inp 1) = 0 :=
  memCollision_nonvacuous

/-- Target taint on the witness stream at cycle 1, and persistence to
cycle `1 + 3`. -/
example : (((memCircuit 2).eval (memCollisionStream 0) 1) 0).reg = .x :=
  memCollisionStream_reg_x_at_eval 2 0 0

example : (((memCircuit 2).eval (memCollisionStream 0) (1 + 3)) 0).reg = .x :=
  memCollisionStream_reg_x_at_eval 2 0 3

/-- Clean-neighbour preservation: cell `1` is still the known-zero init
cell at cycle 1 on the collision stream. -/
example : ((memCircuit 2).eval (memCollisionStream 0) 1) 1 =
    { reg := .zero, underRst := false, muxX := false } := by
  have hnb := (memCollision_taints_only_target 2
    (fun _ => { reg := .zero, underRst := false, muxX := false })
    (memCollisionStream (0 : Fin 2) 0) (1 : Fin 2)
    (by simp [memCollisionStream]) (by simp [memCollisionStream])
    (by simp [memCollisionStream]) (by simp [memCollisionStream])).2
  simpa [SeqCircuit.eval, SeqCircuit.run, memCircuit, memCollisionStream] using hnb

/-! ## Persistence under arbitrary later accesses (concrete instances) -/

/-- A later collision write at the other address leaves cell `0` at `.x`. -/
example : ((memStep w2TaintedState w2OtherCollision) 0).reg = .x :=
  memStep_preserves_x 2 w2TaintedState w2OtherCollision 0 (by simp [w2TaintedState])

/-- A later write to the tainted cell itself (known `din`) keeps `.x`. -/
example : ((memStep w2TaintedState w2SelfWrite) 0).reg = .x :=
  memStep_preserves_x 2 w2TaintedState w2SelfWrite 0 (by simp [w2TaintedState])

/-- A later no-write cycle keeps `.x`. -/
example : ((memStep w2TaintedState w2NoWrite) 0).reg = .x :=
  memStep_preserves_x 2 w2TaintedState w2NoWrite 0 (by simp [w2TaintedState])

/-- The same persistence for an arbitrary access, universally quantified. -/
example (i : SRAMInput 2) : ((memStep w2TaintedState i) 0).reg = .x :=
  memStep_preserves_x 2 w2TaintedState i 0 (by simp [w2TaintedState])

/-! ## Gap-1 witness and the ε = 1/2 headline instance -/

/-- Circuit observation at `1 + 3` is 1 (frozen top-observation leaf). -/
example : xTopObs (0 : Fin 2) ((memCircuit 2).eval (memCollisionStream 0) (1 + 3)) = 1 :=
  xTopObs_reg_x_eq_one 0 _ (memCollisionStream_reg_x_at_eval 2 0 3)

/-- Transported ideal observation at cycle 1 is 0. -/
example : xTopObs (0 : Fin 2) (memFreeStreamSpec (0 : Fin 2) false (memCollisionStream 0) 1) = 0 :=
  memCollisionStream_spec_zero 0

/-- The adapter is definitionally the frozen spec on the converted stream. -/
example (inp : Nat → SRAMInput 2) (t : Nat) :
    memFreeStreamSpec (0 : Fin 2) false inp t =
      xFreeStreamSpec (0 : Fin 2) false (fun n => sramToSkidInput (inp n)) t :=
  memFreeStreamSpec_apply 0 false inp t

/-- The blind spot instantiates at `ε = 1 / 2`, shift `3`. -/
example : ¬ LatencyRefines (xTopObs (0 : Fin 2)) (1 / 2 : ℝ) 3
    (memCircuit 2) (memFreeStreamSpec (0 : Fin 2) false) :=
  memCollision_blocks_latencyRefines 2 0 3 (by norm_num)

end SilicaMine.Spec

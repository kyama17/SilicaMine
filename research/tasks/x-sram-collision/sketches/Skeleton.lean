import SilicaMine.Spec.StatefulXDetector
import SilicaMine.Spec.StatefulXDetectorWidth
import SilicaMine.Spec.XFreeRefinement
import SilicaMine.Spec.XOptimismCheck
import SilicaMine.Core.Circuit
import SilicaMine.Core.LatencyRefinement
import SilicaMine.Core.CostRefinement
import SilicaMine.Spec.RtlCost
import SilicaMine.Spec.XStickyLatency

/-!
# G2 skeleton for `x-sram-collision` (issue #87, candidate A1)

Status: **G2 typecheck sketch only — no G3 proof exists yet.** The frozen
signatures from `contract.json` are reproduced verbatim with intentionally
open `by sorry` bodies. This file lives outside `SilicaMine/` in
`research/tasks/x-sram-collision/sketches/` so an open proof never pollutes
the production build; the closed module will be
`SilicaMine.Spec.XSramCollision` (Stage 3).

`xTopObs` and `xFreeStreamSpec` are NOT redefined here: they are the frozen
#73 declarations from `SilicaMine.Spec.XStickyLatency`, resolved through the
parent namespace `SilicaMine.Spec`. Because `xFreeStreamSpec` has input type
`SkidInput4W D` while the SRAM circuit has input type `SRAMInput D`,
`LatencyRefines` (which requires one input type for circuit and spec) cannot
take `xFreeStreamSpec` literally against `memCircuit D`. The frozen adapter
`memFreeStreamSpec` is therefore the *transport* of the frozen spec along
the explicit conversion `sramToSkidInput`: its value at every stream/cycle
is exactly `xFreeStreamSpec` applied to the converted stream (see
`memFreeStreamSpec_apply`, by `rfl`). This is a type-forced adaptation of
the Stage 1 shorthand, recorded in `contract.json` `statement_note`; no
frozen declaration is redefined, weakened or restated.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.Skeleton

open SilicaMine.Protocol
open SilicaMine.Core

/-- Frozen new input structure: one SRAM access per cycle.  `we = .one` is
the asserted write (procedural reading: any other `we` value is no-write in
this discrete model); `re = .one` is the asserted read.  A same-address
asserted read+write (`waddr = raddr`) is the collision. -/
structure SRAMInput (D : Nat) where
  waddr : Fin D
  raddr : Fin D
  we : FourState
  re : FourState
  din : FourState
  deriving DecidableEq, Repr

/-- Frozen sparse memory step over the cells `Fin D → XState` (the frozen
`XStateW D`): an asserted write updates only the target cell; on a
same-address read/write collision the target cell is forced to `.x`
regardless of `din`; a non-collision write applies the frozen absorbing
`xStep` at the target cell only; no write is the identity on every cell. -/
def memStep {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    if i.re = .one ∧ i.raddr = i.waddr then
      Function.update s i.waddr { reg := .x, underRst := false, muxX := false }
    else
      Function.update s i.waddr
        (xStep (s i.waddr) { inValid := .one, inData := i.din, outReady := i.re })
  else s

/-- Frozen new circuit: all-known-zero initial cells, transition `memStep`,
output the cell state. -/
def memCircuit (D : Nat) : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := memStep s i
  out s := s

/-- Frozen conversion of one SRAM access to the frozen width input:
component `k` carries `din` at the write address and the known `.one`
elsewhere (reads / no-write observe a known bit). -/
def sramToSkidInput {D : Nat} (i : SRAMInput D) : SkidInput4W D :=
  fun k => { inValid := .one, inData := (if k = i.waddr then i.din else .one), outReady := .one }

/-- Frozen spec adapter: the frozen `xFreeStreamSpec` transported along
`sramToSkidInput`.  Never a redefinition of `xFreeStreamSpec`. -/
def memFreeStreamSpec {D : Nat} (a : Fin D) (d : Bool) :
    StreamSpec (SRAMInput D) (XStateW D) :=
  fun inp t => xFreeStreamSpec a d (fun n => sramToSkidInput (inp n)) t

/-- Frozen adapter leaf: the adapter *is* the frozen spec on the converted
stream, by `rfl`. -/
theorem memFreeStreamSpec_apply {D : Nat} (a : Fin D) (d : Bool)
    (inp : Nat → SRAMInput D) (t : Nat) :
    memFreeStreamSpec a d inp t =
      xFreeStreamSpec a d (fun n => sramToSkidInput (inp n)) t := by
  sorry

/-- Frozen witness stream: a collision write at cycle 0 to cell `a`
(known `din = .one`, so the taint is address-origin, not data-origin),
then all-known reads only (`we = .zero`) forever after. -/
def memCollisionStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun n => if n = 0 then
    { waddr := a, raddr := a, we := .one, re := .one, din := .one }
  else
    { waddr := a, raddr := a, we := .zero, re := .one, din := .one }

-- L1 first lemma: collision taints only the target ---------------------------

theorem memCollision_taints_only_target (D : Nat) (s : XStateW D) (i : SRAMInput D)
    (b : Fin D) (hwe : i.we = .one) (hre : i.re = .one) (hcol : i.raddr = i.waddr)
    (hb : b ≠ i.waddr) :
    ((memStep s i) i.waddr).reg = .x ∧ (memStep s i) b = s b := by
  sorry

-- L2 persistence under arbitrary later accesses ------------------------------

theorem memStep_preserves_x (D : Nat) (s : XStateW D) (i : SRAMInput D) (a : Fin D)
    (h : (s a).reg = .x) : ((memStep s i) a).reg = .x := by
  sorry

-- L3 witness-stream persistence to the evaluation cycle ----------------------

theorem memCollisionStream_reg_x_at_eval (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    (((memCircuit D).eval (memCollisionStream a) (1 + l)) a).reg = .x := by
  sorry

-- L4 spec-zero companion on the witness stream -------------------------------

theorem memCollisionStream_spec_zero {D : Nat} (a : Fin D) :
    xTopObs a (memFreeStreamSpec a false (memCollisionStream a) 1) = 0 := by
  sorry

-- L5 vacuity witness at D = 2 (F2) -------------------------------------------

theorem memCollision_nonvacuous :
    ∃ inp : Nat → SRAMInput 2,
      (((memCircuit 2).eval inp 1) 0).reg = .x ∧
      ((memCircuit 2).eval inp 1) 1 = { reg := .zero, underRst := false, muxX := false } ∧
      xTopObs 0 (memFreeStreamSpec 0 false inp 1) = 0 := by
  sorry

-- L6 headline -----------------------------------------------------------------

theorem memCollision_blocks_latencyRefines (D : Nat) [NeZero D] (a : Fin D) (l : Nat)
    {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false) := by
  sorry

end SilicaMine.Spec.Skeleton

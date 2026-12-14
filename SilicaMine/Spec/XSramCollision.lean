import SilicaMine.Spec.XStickyLatency

/-!
# SRAM/array read-write collision X (issue #87, candidate A1)

Additive artifact extension of the frozen stateful X detector (#53), its
width lift (#67), and the frozen latency blind spot (#73).  A sparse
FourState array step over `Fin D → XState` is added in this module only:
an asserted write updates only its target cell (`Function.update`); a
same-address asserted read+write collision forces the target cell to `.x`
regardless of the write data; a non-collision asserted write applies the
frozen absorbing `xStep` at the target cell only; no asserted write is the
identity.

The collision-tainted cell persists under arbitrary later accesses
(`memStep_preserves_x`, by address-equality case split combining the sparse
update with frozen `xHold_step` — not a pointwise `xStepW` over all cells),
while clean neighbours are preserved cell-for-cell
(`memCollision_taints_only_target`, second conjunct).  Against the frozen
X-free ideal, transported to SRAM inputs along `sramToSkidInput`, the
cycle-0 collision stream (known `din = .one`, so the taint is address-origin,
not data-origin) blocks every sub-unity `LatencyRefines` claim: the circuit
observes 1 at cycle `1 + l` while the ideal observes a known bit at cycle 1,
an observation gap of exactly 1.

`xTopObs` and `xFreeStreamSpec` are the frozen #73 declarations from
`SilicaMine.Spec.XStickyLatency`, imported verbatim and never redefined;
`memFreeStreamSpec` is their transport along `sramToSkidInput`
(`memFreeStreamSpec_apply` by `rfl`).  No frozen definition or theorem is
edited, weakened or restated.  There is no electrical SRAM timing, no
read-data path beyond cell state (`out := id`), no new pin, and no
mathematical novelty: REFORMALIZATION.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## Frozen new definitions -/

/-- One SRAM access per cycle.  `we = .one` is the asserted write and
`re = .one` the asserted read (any other value is not asserted in this
discrete procedural reading); `waddr = raddr` with both asserted is the
same-address collision. -/
structure SRAMInput (D : Nat) where
  waddr : Fin D
  raddr : Fin D
  we : FourState
  re : FourState
  din : FourState
  deriving DecidableEq, Repr

/-- Sparse memory step over the cells `Fin D → XState` (the frozen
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

/-- The SRAM circuit: all-known-zero initial cells, transition `memStep`,
output the cell state. -/
def memCircuit (D : Nat) : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := memStep s i
  out s := s

/-- Conversion of one SRAM access to the frozen width input: component `k`
carries `din` at the write address and the known `.one` elsewhere. -/
def sramToSkidInput {D : Nat} (i : SRAMInput D) : SkidInput4W D :=
  fun k => { inValid := .one, inData := (if k = i.waddr then i.din else .one), outReady := .one }

/-- The frozen X-free ideal transported along `sramToSkidInput`.  Never a
redefinition of `xFreeStreamSpec`. -/
def memFreeStreamSpec {D : Nat} (a : Fin D) (d : Bool) :
    StreamSpec (SRAMInput D) (XStateW D) :=
  fun inp t => xFreeStreamSpec a d (fun n => sramToSkidInput (inp n)) t

/-- Witness stream: a collision write at cycle 0 to cell `a` (known
`din = .one`, so the taint is address-origin, not data-origin), then
all-known reads only (`we = .zero`) forever after. -/
def memCollisionStream {D : Nat} (a : Fin D) : Nat → SRAMInput D :=
  fun n => if n = 0 then
    { waddr := a, raddr := a, we := .one, re := .one, din := .one }
  else
    { waddr := a, raddr := a, we := .zero, re := .one, din := .one }

/-! ## L1: collision taints only the target -/

/-- **First lemma.**  A same-address asserted read+write collision forces
the target cell to `.x` regardless of `din` (`Function.update_self`), and
every clean neighbour `b ≠ waddr` is preserved cell-for-cell
(`Function.update_of_ne`): target-only taint, never whole-array taint. -/
theorem memCollision_taints_only_target (D : Nat) (s : XStateW D) (i : SRAMInput D)
    (b : Fin D) (hwe : i.we = .one) (hre : i.re = .one) (hcol : i.raddr = i.waddr)
    (hb : b ≠ i.waddr) :
    ((memStep s i) i.waddr).reg = .x ∧ (memStep s i) b = s b := by
  have hstep : memStep s i =
      Function.update s i.waddr { reg := .x, underRst := false, muxX := false } := by
    simp [memStep, hwe, hre, hcol]
  rw [hstep]
  constructor
  · exact congrArg XState.reg (Function.update_self i.waddr _ s)
  · exact Function.update_of_ne hb _ s

/-! ## L2: persistence under arbitrary later accesses -/

/-- **Persistence core.**  A `.x` cell stays `.x` under any later access:
no-write is the identity; a collision at the cell forces `.x` and a
collision elsewhere leaves it unchanged; a non-collision write at the cell
applies the frozen `xStep` (frozen `xHold_step`) and elsewhere leaves it
unchanged.  The address-equality case split over the sparse update is the
content; it does not collapse to pointwise `xStepW` over all cells. -/
theorem memStep_preserves_x (D : Nat) (s : XStateW D) (i : SRAMInput D) (a : Fin D)
    (h : (s a).reg = .x) : ((memStep s i) a).reg = .x := by
  by_cases hwe : i.we = .one
  · by_cases hcol : i.re = .one ∧ i.raddr = i.waddr
    · by_cases ha : a = i.waddr
      · subst ha
        have hstep : memStep s i =
            Function.update s i.waddr
              { reg := .x, underRst := false, muxX := false } := by
          simp [memStep, hwe, hcol]
        rw [hstep, Function.update_self]
      · have hstep : memStep s i =
            Function.update s i.waddr
              { reg := .x, underRst := false, muxX := false } := by
          simp [memStep, hwe, hcol]
        rw [hstep, Function.update_of_ne ha]
        exact h
    · by_cases ha : a = i.waddr
      · subst ha
        have hstep : memStep s i =
            Function.update s i.waddr
              (xStep (s i.waddr) { inValid := .one, inData := i.din, outReady := i.re }) := by
          simp [memStep, hwe, hcol]
        rw [hstep, Function.update_self]
        exact xHold_step _ _ h
      · have hstep : memStep s i =
            Function.update s i.waddr
              (xStep (s i.waddr) { inValid := .one, inData := i.din, outReady := i.re }) := by
          simp [memStep, hwe, hcol]
        rw [hstep, Function.update_of_ne ha]
        exact h
  · have hstep : memStep s i = s := by simp [memStep, hwe]
    rw [hstep]
    exact h

/-! ## L3: witness-stream persistence to the evaluation cycle -/

/-- The collision at cycle 0 taints cell `a` at cycle 1 (known `din`; the
taint is address-origin), and `memStep_preserves_x` carries it to every
later cycle `1 + l` by induction over the `SeqCircuit` run. -/
theorem memCollisionStream_reg_x_at_eval (D : Nat) [NeZero D] (a : Fin D) (l : Nat) :
    (((memCircuit D).eval (memCollisionStream a) (1 + l)) a).reg = .x := by
  have h1 : (((memCircuit D).eval (memCollisionStream a) 1) a).reg = .x := by
    simp [SeqCircuit.eval, SeqCircuit.run, memCircuit, memStep, memCollisionStream]
  induction l with
  | zero => simpa using h1
  | succ l ih =>
      have hstep : (((memCircuit D).eval (memCollisionStream a) ((1 + l) + 1)) a).reg = .x := by
        have hrun : (((memCircuit D).run (memCollisionStream a) (1 + l)) a).reg = .x := ih
        simp only [SeqCircuit.eval, SeqCircuit.run, memCircuit]
        exact memStep_preserves_x D _ _ a hrun
      have harith : 1 + (l + 1) = (1 + l) + 1 := by omega
      rw [harith]
      exact hstep

/-! ## L4: spec companion and adapter leaf -/

/-- On the witness stream the transported frozen ideal observes a known bit
at cycle 1 (the converted `inData` at `a` is `.one`), so the observation
gap is exactly 1. -/
theorem memCollisionStream_spec_zero {D : Nat} (a : Fin D) :
    xTopObs a (memFreeStreamSpec a false (memCollisionStream a) 1) = 0 := by
  simp [memFreeStreamSpec, xFreeStreamSpec, xTopObs, xDet, sramToSkidInput,
    memCollisionStream]

/-- Adapter leaf: the transported spec *is* the frozen `xFreeStreamSpec` on
the converted stream, by `rfl` — auditable evidence that the transport
redefines and weakens nothing. -/
theorem memFreeStreamSpec_apply {D : Nat} (a : Fin D) (d : Bool)
    (inp : Nat → SRAMInput D) (t : Nat) :
    memFreeStreamSpec a d inp t =
      xFreeStreamSpec a d (fun n => sramToSkidInput (inp n)) t :=
  rfl

/-! ## L5: vacuity witness at D = 2 -/

/-- G4/F2 witness at `D = 2`: a collision at `a = 0` taints the target,
the clean neighbour `b = 1` remains the known-zero init cell, and the
transported ideal observes 0 at cycle 1 (gap 1).  Witnessed by
`memCollisionStream 0` via `memCollision_taints_only_target`. -/
theorem memCollision_nonvacuous :
    ∃ inp : Nat → SRAMInput 2,
      (((memCircuit 2).eval inp 1) 0).reg = .x ∧
      ((memCircuit 2).eval inp 1) 1 = { reg := .zero, underRst := false, muxX := false } ∧
      xTopObs 0 (memFreeStreamSpec 0 false inp 1) = 0 := by
  refine ⟨memCollisionStream 0, ?_, ?_, memCollisionStream_spec_zero 0⟩
  · simpa using memCollisionStream_reg_x_at_eval 2 (0 : Fin 2) 0
  · have hnb := (memCollision_taints_only_target 2
      (fun _ => { reg := .zero, underRst := false, muxX := false })
      (memCollisionStream (0 : Fin 2) 0) (1 : Fin 2)
      (by simp [memCollisionStream]) (by simp [memCollisionStream])
      (by simp [memCollisionStream]) (by simp [memCollisionStream])).2
    simpa [SeqCircuit.eval, SeqCircuit.run, memCircuit, memCollisionStream] using hnb

/-! ## L6: headline -/

/-- **Collision blind spot.**  For every positive depth, cell, shift and
`ε < 1`, `LatencyRefines` fails against the transported X-free ideal: the
cycle-0 collision stream (known `din`) makes the circuit observe 1 at
cycle `1 + l` (frozen `xTopObs_reg_x_eq_one` plus persistence) while the
ideal observes 0 at cycle 1, so the gap is exactly 1 and `1 ≤ ε`
contradicts `hε`. -/
theorem memCollision_blocks_latencyRefines (D : Nat) [NeZero D] (a : Fin D) (l : Nat)
    {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs a) ε l (memCircuit D) (memFreeStreamSpec a false) := by
  intro h
  have hcirc : xTopObs a ((memCircuit D).eval (memCollisionStream a) (1 + l)) = 1 :=
    xTopObs_reg_x_eq_one a _ (memCollisionStream_reg_x_at_eval D a l)
  have hspec : xTopObs a (memFreeStreamSpec a false (memCollisionStream a) 1) = 0 :=
    memCollisionStream_spec_zero a
  have hle := h (memCollisionStream a) 1
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

end SilicaMine.Spec

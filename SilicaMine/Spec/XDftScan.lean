import SilicaMine.Spec.XStickyLatency

/-!
# DFT / scan-boundary × X (`x-dft-scan`, issue #96)

Kernel-checked four-state DFT scan-boundary finite-state machine over the
frozen width-indexed detector state `XStateW`, with two independent
state-variable groups: a registered scan-enable mode register `seQ` and the
`W` scan-chain data registers `chain`.  The transition registers the incoming
scan-enable control into `seQ`; each chain cell holds `.x` if it was already
`.x`, otherwise it selects via frozen `mux4 s.seQ (shiftSource j) (din j)`:
known `.zero` mode samples functional `din`, known `.one` mode shifts the
chain predecessor (including serial `sin` at cell 0), and unknown `.x`/`.z`
mode merges the two branches.  Thus an unknown registered scan-enable can
taint a known chain cell to `.x` from known data (`mux4 .x .zero .one = .x`),
and in scan mode an `.x` cell bleeds along the shift chain into the next
known cell; both are known -> `.x` transitions absent from frozen absorbing
`xStep`.

Once a chain cell is `.x` it persists for every input stream and every later
cycle (`forall inp t k`).  On the explicit witness stream `dftXSelectStream j`
(all functional data and serial scan-in values are known; only the cycle-0
scan-enable boundary sample is `.x`), cycle 0 latches the unknown mode while
the chain samples known `.zero`, cycle 1 merges the unknown mode with known
`.zero` shift source and known `.one` functional data to taint only target
cell `j` at cycle 2, and the cell remains `.x` at every `2 + l`.  Against the
frozen X-free ideal transported definitionally along `dftToSkidInput`, the
ideal observes 0 at cycle 2 while the circuit observes 1 at `2 + l`, a gap of
exactly 1 that blocks every sub-unity `LatencyRefines` claim.

This is a REFORMALIZATION / artifact-library extension, not a mathematical
novelty claim.  It is not a pointwise frozen `xStepW` wrapper, not a
#73/#85/#87/#89/#90/#95 re-skin, and makes no full Verilog X semantics,
scan ATPG/compaction, resolution-after-window, fairness/liveness or physical
DFT timing claim.  Frozen imports reused verbatim (never redefined):
`FourState`, `mux4`, `SkidInput4`; `XState`, `xStep`, `xDet`;
`XStateW`, `SkidInput4W`, `xStepW`; `xTopObs`, `xFreeStreamSpec`,
`xTopObs_reg_x_eq_one`; and `SeqCircuit` / `LatencyRefines` / `StreamSpec`.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## Inputs, state, and helper functions -/

/-- Inputs to the DFT scan boundary: the scan-enable control, the serial
scan-in value, and the functional data input for each scan cell. -/
structure DftInput (W : Nat) where
  scanEn : FourState
  sin : FourState
  din : Fin W → FourState

/-- Frozen DFT scan-boundary state with independent state-variable groups:
the registered scan-enable / mode state `seQ` (normal vs scan, possibly
unknown) and the scan-chain data registers `chain` over frozen
`XStateW W`. -/
structure DftState (W : Nat) where
  seQ : FourState
  chain : XStateW W

/-- The shift input source for cell `j`: cell 0 takes serial `sin`, and cell
`j + 1` takes the current `.reg` of cell `j`. -/
def dftShiftSource (W : Nat) (s : DftState W) (i : DftInput W) (j : Fin W) : FourState :=
  if j.val = 0 then i.sin
  else (s.chain ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩).reg

/-- DFT scan-boundary transition:
* register the scan-enable mode `seQ := i.scanEn`;
* for each chain cell, if its current register is already `.x`, hold `.x`
  (frozen X-pessimism sticky absorption);
* otherwise the cell takes `mux4 s.seQ (shiftSource j) (din j)`: known `.zero`
  mode samples functional `din`, known `.one` mode shifts the chain
  predecessor (so an `.x` predecessor bleeds into a known cell), and unknown
  `.x`/`.z` mode merges the two branches (equal branches stay known, unequal
  branches generate a known -> `.x` taint).
The detector flags are cleared (false) on every updated cell. -/
def dftStep (W : Nat) (s : DftState W) (i : DftInput W) : DftState W :=
  { seQ := i.scanEn
    chain := fun j =>
      if (s.chain j).reg = .x then
        { reg := .x, underRst := false, muxX := false }
      else
        { reg := mux4 s.seQ (dftShiftSource W s i j) (i.din j),
          underRst := false, muxX := false } }

/-- Initial DFT state: known functional mode (`seQ = .zero`), all chain cells
known `.zero`. -/
def dftInit (W : Nat) : DftState W where
  seQ := .zero
  chain := fun _ => { reg := .zero, underRst := false, muxX := false }

/-- The DFT scan-boundary sequential circuit; the observed output is the
scan-chain register vector (`out s := s.chain`), compatible with frozen
`xTopObs`. -/
def dftCircuit (W : Nat) : SeqCircuit (DftState W) (DftInput W) (XStateW W) where
  init := dftInit W
  next := fun s i => dftStep W s i
  out := fun s => s.chain

/-- Definitional transport of a DFT input into the frozen width input type,
used only to transport the frozen X-free ideal stream specification.  The
control fields are known and the data field carries the functional `din`. -/
def dftToSkidInput {W : Nat} (i : DftInput W) : SkidInput4W W :=
  fun j => { inValid := .one, inData := i.din j, outReady := .one }

/-- Frozen X-free ideal transported along `dftToSkidInput`; never a
redefinition or weakening of `xFreeStreamSpec`. -/
def dftFreeStreamSpec {W : Nat} (j : Fin W) (d : Bool) :
    StreamSpec (DftInput W) (XStateW W) :=
  fun inp t => xFreeStreamSpec j d (fun n => dftToSkidInput (inp n)) t

/-- Explicit witness stream for target cell `j`: all functional data and scan
control values are known except the cycle-0 scan-enable boundary sample,
which is `.x`:
* cycle 0: `scanEn = .x`, `sin = .zero`, all `din = .zero` (so the registered
  mode becomes unknown while the cycle-0 chain latch samples known `.zero`);
* cycle 1: `scanEn = .zero`, `sin = .zero`, `din j = .one`, other `din = .zero`
  (unknown registered mode merges shift source `.zero` with functional `.one`
  at cell `j`, tainting target `j` to `.x` while every other cell sees equal
  `.zero` branches and stays clean `.zero`);
* cycles `>= 2`: `scanEn = .zero`, `sin = .zero`, all `din = .zero`. -/
def dftXSelectStream {W : Nat} (j : Fin W) : Nat → DftInput W
  | 0 =>
      { scanEn := .x
        sin := .zero
        din := fun _ => .zero }
  | n + 1 =>
      if n = 0 then
        { scanEn := .zero
          sin := .zero
          din := fun k => if k = j then .one else .zero }
      else
        { scanEn := .zero
          sin := .zero
          din := fun _ => .zero }

/-! ## Leaf transitions and state separation -/

/-- A known non-`.x` chain cell with a known `.zero` shift source and a known
`.one` functional data input is tainted from known to `.x` by the unknown
registered scan-enable selection `seQ = .x`, via the frozen `mux4` merge
semantics.  This known -> `.x` transition is absent from frozen absorbing
`xStep`. -/
theorem dft_x_scan_enable_taint (W : Nat) [NeZero W]
    (s : DftState W) (i : DftInput W) (j : Fin W)
    (hse : s.seQ = .x) (hcur : (s.chain j).reg ≠ .x)
    (hsrc : dftShiftSource W s i j = .zero)
    (hdin : i.din j = .one) :
    ((dftStep W s i).chain j).reg = .x := by
  simp [dftStep, hcur, hse, hsrc, hdin, mux4]

/-- In scan mode (`seQ = .one`), an `.x` cell `j` bleeds to the immediately
next cell `k` (`k.val = j.val + 1`) when `k` is not already `.x`, via the
shift-source coupling. -/
theorem dft_x_shift_bleeds_next_cell (W : Nat)
    (s : DftState W) (i : DftInput W) (j k : Fin W)
    (hnext : k.val = j.val + 1)
    (hse : s.seQ = .one)
    (hx : (s.chain j).reg = .x)
    (hcur : (s.chain k).reg ≠ .x) :
    ((dftStep W s i).chain k).reg = .x := by
  have hk0 : k.val ≠ 0 := by omega
  have hpred : (⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩ : Fin W) = j := by
    apply Fin.ext
    simp only
    omega
  simp [dftStep, hcur, hse, dftShiftSource, hk0, hpred, hx, mux4]

/-- Mode/data state separation: sampling a known scan-enable input updates
the registered mode `seQ` independently to that known value, while a chain
cell already holding `.x` remains `.x`. -/
theorem dft_x_mode_separation (W : Nat)
    (s : DftState W) (i : DftInput W) (j : Fin W)
    (hmode : i.scanEn = .zero ∨ i.scanEn = .one)
    (hx : (s.chain j).reg = .x) :
    (dftStep W s i).seQ = i.scanEn ∧
    ((dftStep W s i).seQ = .zero ∨ (dftStep W s i).seQ = .one) ∧
    ((dftStep W s i).chain j).reg = .x := by
  simp [dftStep, hx, hmode]

/-- In functional mode (`seQ = .zero`), a non-`.x` chain cell samples its
functional data input `din j` directly (mode separation from scan shift). -/
theorem dft_functional_mode_samples_din (W : Nat)
    (s : DftState W) (i : DftInput W) (j : Fin W)
    (hse : s.seQ = .zero) (hcur : (s.chain j).reg ≠ .x) :
    ((dftStep W s i).chain j).reg = i.din j := by
  simp [dftStep, hcur, hse, mux4]

/-! ## Forall-input multi-cycle persistence -/

/-- One-step hold of a chain `.x` cell across the DFT transition's absorbing
hold branch. -/
theorem dftCircuit_hold_step (W : Nat) (inp : Nat → DftInput W) (t : Nat) (j : Fin W)
    (h : (((dftCircuit W).eval inp t) j).reg = .x) :
    (((dftCircuit W).eval inp (t + 1)) j).reg = .x := by
  change (((dftCircuit W).run inp t).chain j).reg = .x at h
  change ((dftStep W ((dftCircuit W).run inp t) (inp t)).chain j).reg = .x
  simp [dftStep, h]

/-- **Seed first lemma `dft_x_sticky_persistence`.**  Once a scan-chain cell
`j` holds `.x` at any cycle of any run of the DFT circuit, it still holds
`.x` for every input stream and every `k` cycles later.  Proved via the DFT
state invariant / one-step hold across the mode and shift branches, not by
pointwise frozen `xStepW` re-application. -/
theorem dft_x_sticky_persistence (W : Nat) [NeZero W]
    (inp : Nat → DftInput W) (t k : Nat) (j : Fin W)
    (h : (((dftCircuit W).eval inp t) j).reg = .x) :
    (((dftCircuit W).eval inp (t + k)) j).reg = .x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have h' : (((dftCircuit W).eval inp (t + k + 1)) j).reg = .x :=
        dftCircuit_hold_step W inp (t + k) j ih
      simpa [Nat.add_assoc] using h'

/-! ## Witness stream evaluation, ideal spec, and definitional transport -/

/-- On the explicit witness stream `dftXSelectStream j`, chain cell `j` is
`.x` at every evaluation cycle `2 + l` (tainted at cycle 2 by the unknown
registered scan-enable select, then persistent). -/
theorem dftXSelectStream_x_at_eval (W : Nat) [NeZero W] (j : Fin W) (l : Nat) :
    (((dftCircuit W).eval (dftXSelectStream j) (2 + l)) j).reg = .x := by
  have h2 : (((dftCircuit W).eval (dftXSelectStream j) 2) j).reg = .x := by
    simp [SeqCircuit.eval, SeqCircuit.run, dftCircuit, dftStep, dftInit,
      dftShiftSource, dftXSelectStream, mux4]
  simpa using dft_x_sticky_persistence W (dftXSelectStream j) 2 l j h2

/-- For every bound `B` there is an input stream and a cycle beyond `B` at
which the target cell `j` is still `.x`. -/
theorem dft_x_unbounded_persistence (W : Nat) [NeZero W] (j : Fin W) (B : Nat) :
    ∃ (inp : Nat → DftInput W) (k : Nat), B < k ∧
      (((dftCircuit W).eval inp (2 + k)) j).reg = .x := by
  refine ⟨dftXSelectStream j, B + 1, by omega, ?_⟩
  exact dftXSelectStream_x_at_eval W j (B + 1)

/-- The frozen transported X-free ideal observes a known bit (observation 0)
at component `j` at cycle 2 on the witness stream. -/
theorem dftXSelectStream_spec_zero (W : Nat) (j : Fin W) :
    xTopObs j (dftFreeStreamSpec j false (dftXSelectStream j) 2) = 0 := by
  simp [dftFreeStreamSpec, dftToSkidInput, dftXSelectStream, xFreeStreamSpec,
    xTopObs, xDet]

/-- `dftFreeStreamSpec` is the definitional transport of frozen
`xFreeStreamSpec` along `dftToSkidInput` (never a redefinition). -/
theorem dftFreeStreamSpec_apply (W : Nat) (j : Fin W) (d : Bool)
    (inp : Nat → DftInput W) (t : Nat) :
    dftFreeStreamSpec j d inp t =
      xFreeStreamSpec j d (fun n => dftToSkidInput (inp n)) t := by
  rfl

/-! ## `W = 2` non-vacuity witness and headline obstruction -/

/-- G4/F2 witness at `W = 2`: on `dftXSelectStream 0`, chain cell 0 is `.x`
at cycle 2; the neighbour cell 1 and the registered mode `seQ` are known
(`.zero`); the ideal observes 0 while circuit top observations are 1 at
target cell 0 and 0 at clean neighbour cell 1. -/
theorem dft_x_nonvacuous :
    ∃ inp : Nat → DftInput 2,
      (((dftCircuit 2).eval inp 2) 0).reg = .x ∧
      (((dftCircuit 2).eval inp 2) 1).reg = .zero ∧
      ((dftCircuit 2).run inp 2).seQ = .zero ∧
      xTopObs 0 (dftFreeStreamSpec 0 false inp 2) = 0 ∧
      xTopObs 0 ((dftCircuit 2).eval inp 2) = 1 ∧
      xTopObs 1 ((dftCircuit 2).eval inp 2) = 0 := by
  refine ⟨dftXSelectStream (0 : Fin 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dftXSelectStream_x_at_eval 2 (0 : Fin 2) 0
  · simp [SeqCircuit.eval, SeqCircuit.run, dftCircuit, dftStep, dftInit,
      dftShiftSource, dftXSelectStream, mux4]
  · simp [SeqCircuit.run, dftCircuit, dftStep, dftInit, dftXSelectStream]
  · exact dftXSelectStream_spec_zero 2 (0 : Fin 2)
  · apply xTopObs_reg_x_eq_one
    exact dftXSelectStream_x_at_eval 2 (0 : Fin 2) 0
  · have hst : ((dftCircuit 2).eval (dftXSelectStream (0 : Fin 2)) 2) 1 =
        { reg := .zero, underRst := false, muxX := false } := by
      simp [SeqCircuit.eval, SeqCircuit.run, dftCircuit, dftStep, dftInit,
        dftShiftSource, dftXSelectStream, mux4]
    simp [xTopObs, xDet, hst]

/-- **DFT scan-boundary blind spot.**  For every positive width `W >= 1`,
target cell `j`, shift `l` and `ε < 1`, `LatencyRefines` fails against the
frozen transported X-free ideal: on the explicit witness stream
`dftXSelectStream j` the circuit observes 1 at `2 + l` while the ideal
observes 0 at cycle 2, so the gap is exactly 1 and `1 <= ε` contradicts
`hε`. -/
theorem dftScan_blocks_latencyRefines (W : Nat) [NeZero W]
    (j : Fin W) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs j) ε l (dftCircuit W)
      (dftFreeStreamSpec j false) := by
  intro h
  have hcirc : xTopObs j ((dftCircuit W).eval (dftXSelectStream j) (2 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _ (dftXSelectStream_x_at_eval W j l)
  have hspec : xTopObs j (dftFreeStreamSpec j false (dftXSelectStream j) 2) = 0 :=
    dftXSelectStream_spec_zero W j
  have hle := h (dftXSelectStream j) 2
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

end SilicaMine.Spec

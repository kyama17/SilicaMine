import SilicaMine.Spec.PrimFifoXBridge

/-!
# G4 vacuity witnesses for `prim-fifo-xbridge` (issue #146)

Concrete witnesses required by `contract.json#acceptance.vacuity_witness`:

(a) an all-`.x` initial shadow state under the clean protocol (cycle-0 reset,
    then known deasserted inputs) followed by a known push gives
    `PrimFifoXBridgeCleanInv`, a known output and decoded output data equal to
    the pushed word `0xA5` (write-before-read recovery even with initial `.x`
    storage);
(a0) after cycle-0 reset/empty with all-`.x` storage, pinned
    `OutputZeroIfEmpty=1` makes `outValid = .zero` and masks `outData` to
    known `.zero` via `mux4 outValid readBit .zero`, so all output components
    are known while every storage lane remains `.x` (raw `primFifoXBridgeReadBit`
    would be `.x`); this is why the mask is essential;
(b) at that concrete state the unoccupied storage lane 1 remains `.x` while
    the occupied read lane 0 is known and the output is valid/known, confirming
    the invariant is not full-state knownness (`¬ primFifoXShadowKnown`);
(c) an unknown reset port `.x` at cycle 0 gives `primFifoXBridgeObs = 1` at
    `t = 1` (`primFifoXBridge_unknown_reset_obs_failure`);
(d) a concrete all-known state under a clean stream instantiates the headline
    `primFifoXBridge_clean_recovery` and output compatibility with
    `Gen.PrimFifoD2.out`;
(e) the mid-stream reset with active write caveat (#46) is explicitly
    documented as outside scope and only the frozen reset-holds-storage
    behaviour is checked; no mid-stream reset recovery theorem is asserted.

All hypotheses are concrete and satisfiable; this file must compile with
exit 0.
-/

set_option autoImplicit false

namespace Vacuity

open SilicaMine.Protocol
open SilicaMine.Spec

private def idleIn : FifoInput (BitVec 8) :=
  { inValid := false, inData := 0, outReady := false }

private def pushA5 : FifoInput (BitVec 8) :=
  { inValid := true, inData := 0xA5, outReady := false }

private def allXState : PrimFifoXShadowState :=
  { wptr := fun _ => .x
    rptr := fun _ => .x
    underRst := .x
    mem := fun _ _ => .x }

private def knownState : PrimFifoXShadowState :=
  { wptr := fun _ => .zero
    rptr := fun _ => .zero
    underRst := .zero
    mem := fun _ _ => .zero }

/-- Clean stream: cycle 0 asserted reset, cycle 1 deasserted idle (clears
`underRst`), cycle 2 and later deasserted push `0xA5`. -/
private def cleanPushStream : Nat → PrimFifoXBridgeInput :=
  fun n =>
    if n = 0 then { rst_n := .zero, inp := idleIn }
    else if n = 1 then { rst_n := .one, inp := idleIn }
    else { rst_n := .one, inp := pushA5 }

/-- Clean all-idle stream: cycle 0 asserted reset, then deasserted idle. -/
private def cleanIdleStream : Nat → PrimFifoXBridgeInput :=
  fun n =>
    if n = 0 then { rst_n := .zero, inp := idleIn }
    else { rst_n := .one, inp := idleIn }

/-- Unknown reset stream: cycle 0 reset port `.x`. -/
private def unknownResetStream : Nat → PrimFifoXBridgeInput :=
  fun _ => { rst_n := .x, inp := idleIn }

private theorem cleanPushStream_protocol :
    PrimFifoXBridgeCleanProtocol cleanPushStream := by
  constructor
  · simp [cleanPushStream]
  · intro t
    by_cases h0 : t = 0
    · subst h0; simp [cleanPushStream]
    · by_cases h1 : t = 1
      · subst h1; simp [cleanPushStream]
      · simp [cleanPushStream, h0, h1]

private theorem cleanIdleStream_protocol :
    PrimFifoXBridgeCleanProtocol cleanIdleStream := by
  constructor
  · simp [cleanIdleStream]
  · intro t
    by_cases h0 : t = 0
    · subst h0; simp [cleanIdleStream]
    · simp [cleanIdleStream, h0]

/-- CleanInv at run 3 by two applications of the step invariant after reset. -/
private theorem allX_run3_clean_inv :
    PrimFifoXBridgeCleanInv
      (primFifoXBridgeRun allXState cleanPushStream 3) := by
  have h1 : PrimFifoXBridgeCleanInv
      (primFifoXBridgeRun allXState cleanPushStream 1) :=
    primFifoXBridge_clean_inv_after_reset allXState cleanPushStream
      (by simp [cleanPushStream])
  have h2 : PrimFifoXBridgeCleanInv
      (primFifoXBridgeRun allXState cleanPushStream 2) := by
    change PrimFifoXBridgeCleanInv
      (primFifoXShadowStep (primFifoXBridgeRun allXState cleanPushStream 1)
        (cleanPushStream 1).rst_n (cleanPushStream 1).inp)
    exact primFifoXBridge_clean_inv_step _ (cleanPushStream 1) h1
      (by simp [cleanPushStream])
  change PrimFifoXBridgeCleanInv
    (primFifoXShadowStep (primFifoXBridgeRun allXState cleanPushStream 2)
      (cleanPushStream 2).rst_n (cleanPushStream 2).inp)
  exact primFifoXBridge_clean_inv_step _ (cleanPushStream 2) h2
    (by simp [cleanPushStream])

/-- (a) All-`.x` initial storage + clean reset + known push: CleanInv, known
output, and recovered decoded output data `0xA5`. -/
example :
    PrimFifoXBridgeCleanInv
        (primFifoXBridgeRun allXState cleanPushStream 3) ∧
      primFifoXBridgeOutKnown
        (primFifoXBridgeOutput
          (primFifoXBridgeRun allXState cleanPushStream 3)) ∧
      (primFifoXBridgeOutToFifo
          (primFifoXBridgeOutput
            (primFifoXBridgeRun allXState cleanPushStream 3))).outData =
        some 0xA5 := by
  have hinv := allX_run3_clean_inv
  have hknown := primFifoXBridge_clean_reset_output_known
    allXState cleanPushStream cleanPushStream_protocol 3 (by omega)
  have hcompat := primFifoXBridge_clean_out_compatible
    allXState cleanPushStream cleanPushStream_protocol 3 (by omega)
  refine ⟨hinv, hknown, ?_⟩
  rw [hcompat]
  decide

/-- (a0) Reset/empty all-`.x` state exercises the pinned `OutputZeroIfEmpty=1`
mask: all output components are known `.zero` while every storage lane remains
`.x`; the raw read bit would be `.x`, showing why `mux4 outValid readBit .zero`
is essential. -/
example :
    let s := primFifoXBridgeRun allXState cleanPushStream 1
    s.mem 0 0 = .x ∧ s.mem 1 0 = .x ∧
      (primFifoXBridgeOutput s).outValid = .zero ∧
      (primFifoXBridgeOutput s).inReady = .zero ∧
      (primFifoXBridgeOutput s).outData 0 = .zero ∧
      primFifoXBridgeOutKnown (primFifoXBridgeOutput s) ∧
      primFifoXBridgeReadBit s 0 = .x := by
  have hstate : primFifoXBridgeRun allXState cleanPushStream 1 =
      { wptr := fun _ => .zero
        rptr := fun _ => .zero
        underRst := .one
        mem := fun _ _ => .x } := by
    change primFifoXShadowStep allXState (cleanPushStream 0).rst_n
      (cleanPushStream 0).inp = _
    simp [cleanPushStream, primFifoXShadowStep, primFifoD2UnderRstArst,
      allXState]
    refine ⟨rfl, rfl⟩
  simp [hstate, primFifoXBridgeOutput, primFifoXBridgeOutKnown,
    primFifoXBridgeFourKnown, primFifoXBridgeReadBit, primFifoEq2Vec,
    primFifoEq4, primFifoXor4, primFifoPlusTwoVec, primFifoFin2Bit4,
    and4, or4, not4, mux4]

/-- (b) Unoccupied lane 1 remains `.x` while the valid read lane 0 is known and
the output is known; the state is therefore not fully known. -/
example :
    (primFifoXBridgeRun allXState cleanPushStream 3).mem 1 0 = .x ∧
      (∀ bit : Fin 8,
        primFifoXBridgeFourKnown
          ((primFifoXBridgeOutput
            (primFifoXBridgeRun allXState cleanPushStream 3)).outData bit)) ∧
      (primFifoXBridgeOutput
          (primFifoXBridgeRun allXState cleanPushStream 3)).outValid = .one ∧
      ¬ primFifoXShadowKnown
          (primFifoXBridgeRun allXState cleanPushStream 3) := by
  have hknown := primFifoXBridge_clean_reset_output_known
    allXState cleanPushStream cleanPushStream_protocol 3 (by omega)
  refine ⟨?_, hknown.2.1, ?_, ?_⟩
  · decide
  · decide
  · intro hfull
    have hmem := hfull.2.2.2 1 0
    rw [show (primFifoXBridgeRun allXState cleanPushStream 3).mem 1 0 = .x
      by decide] at hmem
    rcases hmem with h | h <;> simp at h

/-- (c) Unknown reset `.x` at cycle 0 yields observer value 1 at `t = 1`. -/
example :
    primFifoXBridgeObs
      (primFifoXBridgeOutput
        (primFifoXBridgeRun allXState unknownResetStream 1)) = 1 :=
  primFifoXBridge_unknown_reset_obs_failure allXState unknownResetStream rfl

/-- (d) All-known concrete state under a clean stream instantiates the headline
recovery theorem and exact `Gen.PrimFifoD2.out` compatibility at `t = 1`. -/
example :
    primFifoXBridgeOutKnown
        (primFifoXBridgeOutput
          (primFifoXBridgeRun knownState cleanIdleStream 1)) ∧
      primFifoXBridgeOutToFifo
          (primFifoXBridgeOutput
            (primFifoXBridgeRun knownState cleanIdleStream 1)) =
        Gen.PrimFifoD2.out
          (primFifoXShadowToGState
            (primFifoXBridgeRun knownState cleanIdleStream 1)) := by
  have h := primFifoXBridge_clean_recovery
    knownState cleanIdleStream cleanIdleStream_protocol
  exact ⟨h.1 1 (by omega), h.2 1 (by omega)⟩

/-- (e) Mid-stream reset with active write caveat (#46): asserted reset holds
the reset-less storage `.x` even when a write input is asserted.  This checks
the documented out-of-scope boundary; it is **not** a mid-stream reset
recovery theorem. -/
example :
    let s : PrimFifoXShadowState :=
      { wptr := fun _ => .zero
        rptr := fun _ => .zero
        underRst := .zero
        mem := fun lane bit =>
          if lane = 0 ∧ bit = 0 then .x else .one }
    let i : FifoInput (BitVec 8) :=
      { inValid := true, inData := 0xA5, outReady := false }
    s.mem 0 0 = .x ∧ i.inValid = true ∧
      (primFifoXShadowStep s .zero i).mem 0 0 = .x := by
  intro s i
  refine ⟨?_, rfl, ?_⟩
  · simp [s]
  · have hx : s.mem 0 0 = .x := by simp [s]
    exact (primFifoXShadow_reset_keeps_storage_x s i 0 0 hx).1

end Vacuity

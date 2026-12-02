import SilicaMine.Spec.Gen.PrimFifoD2
import SilicaMine.Spec.RtlSyncFifo
import Mathlib

/-!
# G2 skeleton for `opentitan-fifo` (frozen statements only)

This file is the Gate G2 artefact: every frozen statement of
`SilicaMine/Spec/YosysPrimFifo.lean` appears here with a `sorry` body, and the
file typechecks with `set_option autoImplicit false`.  It lives outside
`SilicaMine/` on purpose, so a skeleton `sorry` never pollutes the production
build (`scripts/verify.sh` scans only `SilicaMine/` and `SilicaMine.lean`).

The real proofs are in `SilicaMine/Spec/YosysPrimFifo.lean`; this file is kept
only as the contract-to-signature evidence for G2.  Running `lake env lean` on
it reports the expected `declaration uses 'sorry'` warnings and exits 0.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Spec.Gen.PrimFifoD2

abbrev gStep (s : GState) (rst_n : Bool) (i : FifoInput (BitVec 8)) : GState :=
  Gen.PrimFifoD2.step s rst_n i

abbrev gOut (s : GState) : FifoOutput (BitVec 8) :=
  Gen.PrimFifoD2.out s

def gPost : GState :=
  { wptr := 0, rptr := 0, underRst := false, mem := fun _ => 0 }

def gRun (inp : Nat → FifoInput (BitVec 8)) : Nat → GState
  | 0 => gPost
  | t + 1 => gStep (gRun inp t) true (inp t)

def toRtl (s : GState) : RtlFifoState (BitVec 8) 1 where
  head := s.rptr.toNat % 2
  tail := s.wptr.toNat % 2
  count := if s.wptr = s.rptr then 0
           else if s.wptr = s.rptr + 2 then 2
           else 1
  mem := s.mem

def primFifoInv (s : GState) : Prop :=
  s.underRst = false ∧
    (s.wptr = s.rptr ∨ s.wptr = s.rptr + 1 ∨ s.wptr = s.rptr + 2)

theorem primFifo_one_step (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    toRtl (gStep s true i) = rtlFifoStep 1 (toRtl s) i := by
  sorry

theorem primFifo_abs_step (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    rtlFifoAbs 1 (toRtl (gStep s true i)) =
      fifoStep 1 (rtlFifoAbs 1 (toRtl s)) i := by
  sorry

theorem primFifo_reset (s : GState) (i : FifoInput (BitVec 8)) :
    gStep s false i = { wptr := 0, rptr := 0, underRst := true, mem := s.mem } := by
  sorry

theorem primFifo_warmup (s : GState) (i : FifoInput (BitVec 8)) :
    gStep { wptr := 0, rptr := 0, underRst := true, mem := s.mem } true i =
      { wptr := 0, rptr := 0, underRst := false, mem := s.mem } := by
  sorry

theorem primFifo_init : toRtl gPost = rtlFifoInit (α := BitVec 8) 1 := by
  sorry

theorem primFifo_out (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    gOut s = rtlFifoOut 1 (toRtl s) i := by
  sorry

theorem primFifo_run (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    toRtl (gRun inp t) = rtlFifoRun 1 inp t := by
  sorry

theorem primFifo_trace (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    rtlFifoAbs 1 (toRtl (gRun inp t)) = (fifoCircuit 1 (BitVec 8)).run inp t := by
  sorry

theorem Inv_toRtlInv (s : GState) (h : primFifoInv s) :
    rtlFifoInv 1 (toRtl s) := by
  sorry

theorem primFifoInv_post : primFifoInv gPost := by
  sorry

theorem primFifoInv_step (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) : primFifoInv (gStep s true i) := by
  sorry

theorem primFifoInv_run (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    primFifoInv (gRun inp t) := by
  sorry

theorem primFifo_inv (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    rtlFifoInv 1 (toRtl (gRun inp t)) := by
  sorry

theorem primFifo_output (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    gOut (gRun inp t) = (fifoCircuit 1 (BitVec 8)).eval inp t := by
  sorry

theorem primFifo_inStep_eq (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    rtlFifoInStep 1 (toRtl (gRun inp t)) (inp t) =
      fifoInStep 1 (rtlFifoAbs 1 (toRtl (gRun inp t))) (inp t) := by
  sorry

theorem primFifo_outStep_eq (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    rtlFifoOutStep 1 (toRtl (gRun inp t)) (inp t) =
      fifoOutStep (rtlFifoAbs 1 (toRtl (gRun inp t))) (inp t) := by
  sorry

theorem primFifo_step_queue_eq (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    rtlFifoOutStep 1 (toRtl s) i ++ rtlFifoAbs 1 (toRtl (gStep s true i)) =
      rtlFifoAbs 1 (toRtl s) ++ rtlFifoInStep 1 (toRtl s) i := by
  sorry

theorem primFifo_data_integrity (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    rtlFifoEmittedTrace 1 inp t ++ rtlFifoAbs 1 (toRtl (gRun inp t)) =
      rtlFifoAcceptedTrace 1 inp t := by
  sorry

theorem primFifo_bounded_occupancy (inp : Nat → FifoInput (BitVec 8)) (t : Nat) :
    (rtlFifoAbs 1 (toRtl (gRun inp t))).length ≤ fifoDepth 1 := by
  sorry

theorem primFifo_output_stable (inp : Nat → FifoInput (BitVec 8)) (t : Nat)
    (hval : (gOut (gRun inp t)).outValid = true)
    (hnr : (inp t).outReady = false) :
    (gOut (gRun inp (t + 1))).outValid = true ∧
      (gOut (gRun inp (t + 1))).outData = (gOut (gRun inp t)).outData := by
  sorry

end SilicaMine.Spec

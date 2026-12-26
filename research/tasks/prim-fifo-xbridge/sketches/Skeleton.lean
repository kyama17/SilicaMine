/-
# G2 skeleton for `prim-fifo-xbridge` (issue #146)

Stage 2 typecheck sketch only — no Stage 3 proof exists yet.  The frozen
signatures from `contract.json` are reproduced verbatim with open `by sorry`
bodies.  This file lives outside `SilicaMine/`; the closed production module
will be `SilicaMine.Spec.PrimFifoXBridge` in
`SilicaMine/Spec/PrimFifoXBridge.lean` at Stage 3.

Additive extension of the pinned 49-cell `prim_fifo_sync` four-state shadow
(`SilicaMine/Spec/PrimFifoXShadow.lean`, #115) and generated two-state model
(`Gen/PrimFifoD2.lean`, #46).  No frozen definition, theorem or JSON is edited.

Scope: the adapted 49-cell image at Depth=2, Width=8, Secure=0; arbitrary
initial storage (including `.x`) is allowed, and the clean-reset /
write-before-read protocol recovers known outputs after reset.  Projection is
restricted to the reset-deasserted trajectory after cycle-0 reset; mid-stream
reset with an active write is explicitly out of scope (#46 caveat).  `clr_i=0`
is fixed by the model convention and is a non-claim.  There is no full Verilog
X semantics, no synthesis/timing claim, no physical fault model, and no
mathematical novelty claim.
-/

import SilicaMine.Spec.PrimFifoXShadow
import SilicaMine.Protocol.SyncFifo
import SilicaMine.Core.LatencyRefinement

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- Input record for the pinned FIFO X-shadow bridge: a four-state reset port
plus the generated model's known two-state FIFO input. -/
structure PrimFifoXBridgeInput where
  rst_n : FourState
  inp : FifoInput (BitVec 8)

/-- Four-state output record of the pinned FIFO shadow. -/
structure PrimFifoXBridgeOut where
  outValid : FourState
  outData : Fin 8 → FourState
  inReady : FourState

def primFifoXBridgeFourKnown (v : FourState) : Prop :=
  v = .zero ∨ v = .one

def primFifoXBridgeRun (s0 : PrimFifoXShadowState)
    (inp : Nat → PrimFifoXBridgeInput) : Nat → PrimFifoXShadowState
  | 0 => s0
  | t + 1 => primFifoXShadowStep (primFifoXBridgeRun s0 inp t)
      (inp t).rst_n (inp t).inp

/-- Read-data lane mux using frozen `mux4`/`primFifoEq4`; conservative on
unknown pointer bits. -/
def primFifoXBridgeReadBit (s : PrimFifoXShadowState) (bit : Fin 8) : FourState :=
  mux4 (primFifoEq4 (s.rptr 0) (primFifoFin2Bit4 0)) (s.mem 0 bit)
    (mux4 (primFifoEq4 (s.rptr 0) (primFifoFin2Bit4 1)) (s.mem 1 bit) .x)

/-- Four-state output derived from the pinned shadow state. -/
def primFifoXBridgeOutput (s : PrimFifoXShadowState) : PrimFifoXBridgeOut :=
  let empty := primFifoEq2Vec s.wptr s.rptr
  let full := primFifoEq2Vec s.wptr (primFifoPlusTwoVec s.rptr)
  let outValid := and4 (not4 empty) (not4 s.underRst)
  let inReady := and4 (not4 full) (not4 s.underRst)
  { outValid := outValid
    outData := fun bit => mux4 outValid (primFifoXBridgeReadBit s bit) .zero
    inReady := inReady }

def primFifoXBridgeOutKnown (o : PrimFifoXBridgeOut) : Prop :=
  primFifoXBridgeFourKnown o.outValid ∧
    (∀ bit : Fin 8, primFifoXBridgeFourKnown (o.outData bit)) ∧
    primFifoXBridgeFourKnown o.inReady

noncomputable def primFifoXBridgeObs (o : PrimFifoXBridgeOut) : ℝ := by
  classical
  exact if primFifoXBridgeOutKnown o then (0 : ℝ) else 1

def PrimFifoXBridgeCleanProtocol (inp : Nat → PrimFifoXBridgeInput) : Prop :=
  (inp 0).rst_n = .zero ∧
    ∀ t, (inp t).rst_n = .zero ∨ (inp t).rst_n = .one

def primFifoXBridgePointersKnown (s : PrimFifoXShadowState) : Prop :=
  (∀ k : Fin 2, primFifoXBridgeFourKnown (s.wptr k)) ∧
    (∀ k : Fin 2, primFifoXBridgeFourKnown (s.rptr k)) ∧
    primFifoXBridgeFourKnown s.underRst

/-- Occupied lane predicate for the 2-entry FIFO decoded from the shadow
pointer pair.  Empty (`wptr = rptr`): no occupied lane; one entry
(`wptr = rptr + 1`): the `rptr % 2` lane; full (`wptr = rptr + 2`): both lanes.
Other pointer deltas are unreachable under the invariant. -/
def primFifoXBridgeOccupied (g : Gen.PrimFifoD2.GState) (lane : Fin 2) : Prop :=
  if g.wptr = g.rptr then False
  else if g.wptr = g.rptr + 1 then lane.val = g.rptr.toNat % 2
  else if g.wptr = g.rptr + 2 then True
  else False

def primFifoXBridgeValidPtrs (g : Gen.PrimFifoD2.GState) : Prop :=
  g.wptr = g.rptr ∨ g.wptr = g.rptr + 1 ∨ g.wptr = g.rptr + 2

/-- Write-before-read invariant: control fields are known, pointer deltas are
valid, and every lane currently occupied in the FIFO has known storage bits.
Unoccupied (initially `.x`) lanes are allowed. -/
def PrimFifoXBridgeCleanInv (s : PrimFifoXShadowState) : Prop :=
  primFifoXBridgePointersKnown s ∧
    primFifoXBridgeValidPtrs (primFifoXShadowToGState s) ∧
    ∀ (lane : Fin 2) (bit : Fin 8),
      primFifoXBridgeOccupied (primFifoXShadowToGState s) lane →
        primFifoXBridgeFourKnown (s.mem lane bit)

def primFifoXBridgeBitBool (v : FourState) : Bool :=
  v = .one

def primFifoXBridgeOutToFifo (o : PrimFifoXBridgeOut) : FifoOutput (BitVec 8) :=
  { outValid := primFifoXBridgeBitBool o.outValid
    outData := if primFifoXBridgeBitBool o.outValid then
        some (primFifoXWordToBitVec8 o.outData)
      else none
    inReady := primFifoXBridgeBitBool o.inReady }

theorem primFifoXBridge_clean_inv_after_reset
    (s0 : PrimFifoXShadowState) (inp : Nat → PrimFifoXBridgeInput)
    (h0 : (inp 0).rst_n = .zero) :
    PrimFifoXBridgeCleanInv (primFifoXBridgeRun s0 inp 1) := by
  sorry

theorem primFifoXBridge_clean_inv_step
    (s : PrimFifoXShadowState) (i : PrimFifoXBridgeInput)
    (hs : PrimFifoXBridgeCleanInv s)
    (hreset : i.rst_n = .zero ∨ i.rst_n = .one) :
    PrimFifoXBridgeCleanInv (primFifoXShadowStep s i.rst_n i.inp) := by
  sorry

theorem primFifoXBridge_clean_reset_output_known
    (s0 : PrimFifoXShadowState) (inp : Nat → PrimFifoXBridgeInput)
    (hclean : PrimFifoXBridgeCleanProtocol inp) :
    ∀ t, 1 ≤ t →
      primFifoXBridgeOutKnown
        (primFifoXBridgeOutput (primFifoXBridgeRun s0 inp t)) := by
  sorry

theorem primFifoXBridge_clean_out_compatible
    (s0 : PrimFifoXShadowState) (inp : Nat → PrimFifoXBridgeInput)
    (hclean : PrimFifoXBridgeCleanProtocol inp) :
    ∀ t, 1 ≤ t →
      primFifoXBridgeOutToFifo
          (primFifoXBridgeOutput (primFifoXBridgeRun s0 inp t)) =
        Gen.PrimFifoD2.out
          (primFifoXShadowToGState (primFifoXBridgeRun s0 inp t)) := by
  sorry

theorem primFifoXBridge_clean_recovery
    (s0 : PrimFifoXShadowState) (inp : Nat → PrimFifoXBridgeInput)
    (hclean : PrimFifoXBridgeCleanProtocol inp) :
    (∀ t, 1 ≤ t →
      primFifoXBridgeOutKnown
        (primFifoXBridgeOutput (primFifoXBridgeRun s0 inp t))) ∧
    (∀ t, 1 ≤ t →
      primFifoXBridgeOutToFifo
          (primFifoXBridgeOutput (primFifoXBridgeRun s0 inp t)) =
        Gen.PrimFifoD2.out
          (primFifoXShadowToGState (primFifoXBridgeRun s0 inp t))) := by
  sorry

theorem primFifoXBridge_unknown_reset_obs_failure
    (s0 : PrimFifoXShadowState) (inp : Nat → PrimFifoXBridgeInput)
    (hbad : (inp 0).rst_n = .x) :
    primFifoXBridgeObs
      (primFifoXBridgeOutput (primFifoXBridgeRun s0 inp 1)) = 1 := by
  sorry

end SilicaMine.Spec

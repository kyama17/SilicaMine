/-
INDEPENDENT MUTANT (Stage-4 reviewer; authored from contract.json only).
MUST FAIL to compile.

Contract text this is derived from (contract.json, no Miner proof consulted):
  * nl_spec / formal.statement_note: "ARST_POLARITY=0, ARST_VALUE=0" and
    ".one is the deasserted rst_n of the pinned async reset port."
  * formal.supporting_theorems[xControlFanoutW_w2], frozen def netShadowStep
    in frozen_definitions: the control select is netSelect rst_n i; at
    rst_n = .one it equals the sampled inValid net, so an X on inValid over
    differing data/register branches taints both W=2 lanes (xTaintCountW = 2).
  * acceptance.vacuity_witness (b): the pinned W=2 image with (i.inValid).reg
    = .x and both branches differing really yields count 2 (W=2 non-vacuity
    witness), not count 1 and not count 0.

Plausible misreading: "ARST_POLARITY = 0" is active-low, so the *deasserted*
reset line is thought to read logically low (.zero).  The mutant therefore
forms the control select as and4 (not4 rst_n) (i.inValid).reg, i.e. it inverts
the reset polarity: inValid passes when rst_n = .zero and is masked when
rst_n = .one.  Everything else (xStep / mux4 / xDet / xTaintCountW) is kept
verbatim from the frozen API.

Refuting witness (the contract's own W=2 non-vacuity shape): s.mainData = .one,
i.inData = .zero, i.inValid = .x, rst_n = .one.  Under the correct netSelect
.one i = .x, mux4 .x .zero .one = .x in both lanes, so xDet = .top in both and
xTaintCountW = 2.  Under the mutant, netSelectMut .one i = and4 .zero .x =
.zero, so mux4 .zero .zero .one = .one (the register branch), each lane is
.cst true and xTaintCountW = 0.  The contract's count-2 theorem below cannot
elaborate against the mutant step, so this file must be rejected.
-/
import SilicaMine.Spec.YosysNetlistXShadow

set_option autoImplicit false

namespace SilicaMine.Spec.IndepAudits

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

/-- Mutated control select: the async reset polarity is inverted, so the
    deasserted line is misread as `.zero` rather than the contract's `.one`. -/
def netSelectMut {W : Nat} (rst_n : FourState) (i : NetShadowInput W) : FourState :=
  and4 (not4 rst_n) (i.inValid).reg

/-- Mutated shadow step: identical to the frozen `netShadowStep` except that
    every control select goes through the inverted-polarity `netSelectMut`. -/
def netShadowStepMut {W : Nat} (s : NetShadowState W) (rst_n : FourState)
    (i : NetShadowInput W) : NetShadowState W where
  mainValid := xStep s.mainValid
    { inValid := netSelectMut rst_n i
      inData := netShadowLaneData i
      outReady := (i.outReady).reg }
  mainData := fun j =>
    { reg := mux4 (netSelectMut rst_n i) (i.inData j).reg (s.mainData j).reg
      underRst := false
      muxX := false }
  skidValid := xStep s.skidValid
    { inValid := or4 (i.inValid).reg (not4 (i.outReady).reg)
      inData := netShadowLaneData i
      outReady := (i.outReady).reg }
  skidData := fun j =>
    { reg := mux4 (netSelectMut rst_n i) (i.inData j).reg (s.skidData j).reg
      underRst := false
      muxX := false }

/-- The pinned W=2 non-vacuity witness (contract acceptance.vacuity_witness b):
    mainData known .one, control X, both input data branches .zero. -/
def w2Shadow : NetShadowState 2 :=
  { mainValid := { reg := .zero, underRst := false, muxX := false }
    mainData := fun _ => { reg := .one, underRst := false, muxX := false }
    skidValid := { reg := .zero, underRst := false, muxX := false }
    skidData := fun _ => { reg := .zero, underRst := false, muxX := false } }

def w2Input : NetShadowInput 2 :=
  { inValid := { reg := .x, underRst := false, muxX := false }
    inData := fun _ => { reg := .zero, underRst := false, muxX := false }
    outReady := { reg := .one, underRst := false, muxX := false } }

/-- The contract's novelty-core count at the pinned W=2 image and deasserted
    reset.  Correct netlist: xTaintCountW = 2.  Mutant: = 0, so this fails. -/
theorem indep_reset_polarity_fanout :
    xTaintCountW (netShadowOutData (netShadowStepMut w2Shadow .one w2Input)) = 2 := by
  simp [netShadowStepMut, netSelectMut, netShadowOutData, w2Shadow, w2Input,
    xTaintCountW, xDet, mux4, and4, not4]

end SilicaMine.Spec.IndepAudits

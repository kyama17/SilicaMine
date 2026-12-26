/-
# G2 skeleton for `prim-fifo-secure` (issue #148)

Stage 2 typecheck sketch only — no Stage 3 proof exists yet.  The frozen
signatures from `contract.json` are reproduced verbatim with open `by sorry`
bodies.  This file lives outside `SilicaMine/`; the closed production module
will be `SilicaMine.Spec.PrimFifoSecure` in
`SilicaMine/Spec/PrimFifoSecure.lean` at Stage 3.

Additive extension of the pinned OpenTitan prim_fifo_sync Secure=1 closure
(commit d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e; added upstream prim_count.sv,
prim_count_pkg.sv and generic flop closure with documented Yosys 0.71
representation-only shims; 140-cell adapted JSON SHA-256
83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20).  The hand
model models the 7 $adff cells (wptr/rptr primary+secondary 2-bit counters,
two 1-bit error registers, 1-bit under_rst) and 16-bit reset-less $dff storage,
plus projection to frozen Gen.PrimFifoD2.  The pinned JSON is crosschecked
independently against the hand model by scripts/crosscheck/prim-fifo-secure.py.

Scope: adapted image, clr_i=0 fixed, reset-deasserted trajectory projection
after cycle-0 reset; mid-stream reset storage write caveat is out of scope.
No physical fault-injection completeness, no full Verilog semantics, no
mathematical novelty claim.
-/

import SilicaMine.Spec.Gen.PrimFifoD2
import SilicaMine.Protocol.SyncFifo

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Spec.Gen

/-- Pinned-cell metadata for the adapted Secure=1 140-cell JSON image. -/
structure PrimFifoSecurePin where
  jsonPath : String
  jsonSha256 : String
  yosysVersion : String
  cells : Nat
  wptrPrimaryCell : String
  wptrSecondaryCell : String
  rptrPrimaryCell : String
  rptrSecondaryCell : String
  wptrErrCell : String
  rptrErrCell : String
  underRstCell : String
  storageCell : String
  storageWidth : Nat

def primFifoSecurePin : PrimFifoSecurePin :=
  { jsonPath := "research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json"
    jsonSha256 := "83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20"
    yosysVersion := "0.71+164"
    cells := 140
    wptrPrimaryCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.\\gen_secure_ptrs.u_wptr.\\gen_cnts[0].u_cnt_flop.$procdff$244"
    wptrSecondaryCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.\\gen_secure_ptrs.u_wptr.\\gen_cnts[1].u_cnt_flop.$procdff$249"
    rptrPrimaryCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.\\gen_secure_ptrs.u_rptr.\\gen_cnts[0].u_cnt_flop.$procdff$244"
    rptrSecondaryCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.\\gen_secure_ptrs.u_rptr.\\gen_cnts[1].u_cnt_flop.$procdff$249"
    wptrErrCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.\\gen_secure_ptrs.u_wptr.$procdff$239"
    rptrErrCell := "$flatten\\genblk1.gen_normal_fifo.u_fifo_cnt.\\gen_secure_ptrs.u_rptr.$procdff$239"
    underRstCell := "$procdff$234"
    storageCell := "$procdff$227"
    storageWidth := 16 }

/-- Full abstract state of the adapted Secure=1 image: primary/secondary
redundant 2-bit pointer counters, two registered error bits, one-cycle
under_rst flag, and two-word reset-less storage. -/
structure SecureFifoState where
  wptrPri : BitVec 2
  wptrSec : BitVec 2
  rptrPri : BitVec 2
  rptrSec : BitVec 2
  wErr : Bool
  rErr : Bool
  underRst : Bool
  mem : Fin 2 → BitVec 8

/-- Top error output is the OR of the two registered prim_count errors. -/
def secureFifoErr (s : SecureFifoState) : Bool :=
  s.wErr || s.rErr

/-- Redundant-counter complement invariant: each pointer's primary and
secondary counter sum to 2^2 - 1 = 3. -/
def secureFifoSumInv (s : SecureFifoState) : Prop :=
  s.wptrPri.toNat + s.wptrSec.toNat = 3 ∧
    s.rptrPri.toNat + s.rptrSec.toNat = 3

/-- Reachable-state invariant: complement sums and no registered error. -/
def secureFifoReachableInv (s : SecureFifoState) : Prop :=
  secureFifoSumInv s ∧ s.wErr = false ∧ s.rErr = false

/-- One pointer pair transition matching prim_count (Width=2, Clr|Set|Incr):
primary increments modulo 4 (wrap-set at low pointer bit 1 sets the wrapped
2-bit value), secondary is the complementary counter with set on wrap and
saturating decrement otherwise. -/
def secureNextCount (p sct : BitVec 2) (incr : Bool) : BitVec 2 × BitVec 2 :=
  let wrapSet : Bool := incr && decide (p.toNat % 2 = 1)
  let setVal : BitVec 2 := if p.toNat < 2 then (2 : BitVec 2) else 0
  let p' : BitVec 2 := if wrapSet then setVal else if incr then p + 1 else p
  let s' : BitVec 2 :=
    if wrapSet then (3 : BitVec 2) - setVal
    else if incr then
      if sct.toNat = 0 then (0 : BitVec 2) else sct - 1
    else sct
  (p', s')

/-- Two-state abstract transition of the Secure=1 adapted image with
clr_i fixed false.  Reset branch mirrors active-low $adff ARST values
(primary 00, secondary 11, error 0, under_rst 1) and holds reset-less storage.
Deasserted branch matches prim_count's primary/secondary update, registered
error cones, under_rst clear, and push/pop storage update. -/
def secureFifoStep (s : SecureFifoState) (rst_n : Bool)
    (i : FifoInput (BitVec 8)) : SecureFifoState :=
  if !rst_n then
    { wptrPri := (0 : BitVec 2), wptrSec := (3 : BitVec 2),
      rptrPri := (0 : BitVec 2), rptrSec := (3 : BitVec 2),
      wErr := false, rErr := false, underRst := true, mem := s.mem }
  else
    let full : Bool := (s.wptrPri.toNat + 2) % 4 == s.rptrPri.toNat
    let empty : Bool := s.wptrPri.toNat == s.rptrPri.toNat
    let push : Bool := i.inValid && !full && !s.underRst
    let pop : Bool := i.outReady && !empty && !s.underRst
    let wnext := secureNextCount s.wptrPri s.wptrSec push
    let rnext := secureNextCount s.rptrPri s.rptrSec pop
    { wptrPri := wnext.1, wptrSec := wnext.2,
      rptrPri := rnext.1, rptrSec := rnext.2,
      wErr := decide (s.wptrPri.toNat + s.wptrSec.toNat ≠ 3),
      rErr := decide (s.rptrPri.toNat + s.rptrSec.toNat ≠ 3),
      underRst := false,
      mem := if push then
          Function.update s.mem
            ⟨s.wptrPri.toNat % 2, Nat.mod_lt _ (by decide)⟩ i.inData
        else s.mem }

/-- Normalised projection to the frozen two-state generated model: primary
pointer counters, under_rst, and storage. -/
def secureFifoToGState (s : SecureFifoState) : Gen.PrimFifoD2.GState :=
  { wptr := s.wptrPri
    rptr := s.rptrPri
    underRst := s.underRst
    mem := s.mem }

/-- Kernel binding of the pinned 140-cell JSON SHA/census and register-cell
names/widths. -/
theorem primFifoSecure_pin_binding :
    primFifoSecurePin.jsonPath =
      "research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json" ∧
    primFifoSecurePin.jsonSha256 =
      "83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20" ∧
    primFifoSecurePin.yosysVersion = "0.71+164" ∧
    primFifoSecurePin.cells = 140 ∧
    primFifoSecurePin.storageWidth = 16 := by
  sorry

theorem secureFifo_err_zero_of_reachable
    (s : SecureFifoState) (rst_n : Bool) (i : FifoInput (BitVec 8))
    (hs : secureFifoReachableInv s) :
    secureFifoErr (secureFifoStep s rst_n i) = false ∧
      secureFifoReachableInv (secureFifoStep s rst_n i) := by
  sorry

theorem secureFifo_one_step_projection
    (s : SecureFifoState) (rst_n : Bool) (i : FifoInput (BitVec 8)) :
    secureFifoToGState (secureFifoStep s rst_n i) =
      Gen.PrimFifoD2.step (secureFifoToGState s) rst_n i := by
  sorry

theorem secureFifo_secure_bridge
    (s : SecureFifoState) (rst_n : Bool) (i : FifoInput (BitVec 8))
    (hs : secureFifoReachableInv s) :
    secureFifoToGState (secureFifoStep s rst_n i) =
        Gen.PrimFifoD2.step (secureFifoToGState s) rst_n i ∧
      secureFifoErr (secureFifoStep s rst_n i) = false ∧
      secureFifoReachableInv (secureFifoStep s rst_n i) := by
  sorry

end SilicaMine.Spec

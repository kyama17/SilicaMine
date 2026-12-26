import SilicaMine.Spec.PrimFifoSecure

/-!
# G4 vacuity witnesses for `prim-fifo-secure` (issue #148)

Concrete witnesses required by `contract.json#acceptance.vacuity_witness`:

(a) reachable post-reset state: primary `00`, secondary `11` for both
    pointers, `wErr = rErr = false`, `underRst = true`, with arbitrary
    (here non-zero) two-state storage held across reset.  The hand model is
    two-state, so "arbitrary initial storage" is an arbitrary `Fin 2 -> BitVec 8`
    function (the concrete witness uses distinct non-zero words);
(b) deasserted idle clears `underRst`, then a push increments the primary
    counter `0 -> 1`, decrements the secondary counter `3 -> 2`, keeps the
    complement sum `3` and keeps the error flag false; storage lane 0 is
    written and lane 1 is held;
(c) reset branch mirrors the active-low `$adff` ARST values (primary `00`,
    secondary `11`, error `0`, `underRst = 1`) and holds reset-less storage,
    even from a non-zero pre-reset state;
(d) concrete one-step projection to frozen `Gen.PrimFifoD2.step` on
    push, pop, full (push blocked), empty (pop blocked), and reset, plus the
    headline `secureFifo_secure_bridge` instantiated on a reachable state;
(e) pin binding is non-vacuous: JSON path/SHA, Yosys version, 140 cells,
    16-bit storage and distinct register cell names;
(f) mid-stream reset storage-write caveat and `clr_i = 0` are documented
    non-claims (the model intentionally holds storage on reset and has no
    `clr_i` input); no physical fault-injection or full-Verilog claim is made.

All hypotheses are concrete and satisfiable; every example compiles with exit
0.  No `.x` state is asserted: this is the two-state Secure=1 artifact.
-/

set_option autoImplicit false

namespace SecureFifoAudit

open SilicaMine.Protocol
open SilicaMine.Spec
open SilicaMine.Spec.Gen

private def idleIn : FifoInput (BitVec 8) :=
  { inValid := false, inData := 0x00, outReady := false }

private def pushA5 : FifoInput (BitVec 8) :=
  { inValid := true, inData := 0xA5, outReady := false }

private def popIn : FifoInput (BitVec 8) :=
  { inValid := false, inData := 0x00, outReady := true }

private def memAB : Fin 2 → BitVec 8 :=
  fun k => if (k : Nat) = 0 then 0xA5 else 0x5A

/-- Non-zero pre-reset state with both error bits set and arbitrary concrete
storage; reset must overwrite the `$adff` fields and hold storage. -/
private def preReset : SecureFifoState :=
  { wptrPri := 2, wptrSec := 1, rptrPri := 3, rptrSec := 0,
    wErr := true, rErr := true, underRst := false, mem := memAB }

/-- (a) Post-reset state reached by asserting `rst_n = false`. -/
private def postReset : SecureFifoState :=
  secureFifoStep preReset false idleIn

/-- (b) Deasserted idle clears `underRst` without moving pointers. -/
private def afterDeassert : SecureFifoState :=
  secureFifoStep postReset true idleIn

/-- (b) Deasserted push after the reset/deassert sequence. -/
private def afterPush : SecureFifoState :=
  secureFifoStep afterDeassert true pushA5

/-- Concrete empty state (valid pointers, arbitrary storage). -/
private def emptyState : SecureFifoState :=
  { wptrPri := 0, wptrSec := 3, rptrPri := 0, rptrSec := 3,
    wErr := false, rErr := false, underRst := false, mem := memAB }

/-- Concrete full state (`wptr = rptr + 2`, complement sums 3). -/
private def fullState : SecureFifoState :=
  { wptrPri := 2, wptrSec := 1, rptrPri := 0, rptrSec := 3,
    wErr := false, rErr := false, underRst := false, mem := memAB }

/-- Storage is held by the reset branch for every state and input (the
reset-less `$dff` storage convention; see caveat (f)). -/
private theorem reset_holds_arbitrary_mem (s : SecureFifoState)
    (i : FifoInput (BitVec 8)) :
    (secureFifoStep s false i).mem = s.mem := by
  simp [secureFifoStep]

/-! ## (a) reachable post-reset state with arbitrary storage -/

example :
    postReset.wptrPri = 0 ∧ postReset.wptrSec = 3 ∧
      postReset.rptrPri = 0 ∧ postReset.rptrSec = 3 ∧
      postReset.wErr = false ∧ postReset.rErr = false ∧
      postReset.underRst = true ∧
      postReset.mem 0 = 0xA5 ∧ postReset.mem 1 = 0x5A ∧
      secureFifoReachableInv postReset := by
  simp [postReset, preReset, secureFifoStep, secureNextCount, secureFifoReachableInv,
    secureFifoSumInv, idleIn, memAB]

/-- The reset branch preserves arbitrary reset-less storage for any concrete
state, including a non-zero word pair. -/
example :
    (secureFifoStep preReset false pushA5).mem 0 = 0xA5 ∧
      (secureFifoStep preReset false pushA5).mem 1 = 0x5A := by
  rw [reset_holds_arbitrary_mem preReset pushA5]
  simp [preReset, memAB]

/-! ## (b) push/deassert complement step -/

example : secureFifoReachableInv afterDeassert ∧
    afterDeassert.underRst = false ∧
    afterDeassert.wptrPri = 0 ∧ afterDeassert.wptrSec = 3 ∧
    afterDeassert.rptrPri = 0 ∧ afterDeassert.rptrSec = 3 := by
  simp [afterDeassert, postReset, preReset, secureFifoStep, secureNextCount,
    secureFifoReachableInv, secureFifoSumInv, idleIn, memAB]

example :
    afterPush.wptrPri = 1 ∧ afterPush.wptrSec = 2 ∧
      afterPush.rptrPri = 0 ∧ afterPush.rptrSec = 3 ∧
      afterPush.underRst = false ∧
      afterPush.wErr = false ∧ afterPush.rErr = false ∧
      afterPush.mem 0 = 0xA5 ∧ afterPush.mem 1 = 0x5A ∧
      afterPush.wptrPri.toNat + afterPush.wptrSec.toNat = 3 ∧
      secureFifoReachableInv afterPush ∧
      secureFifoErr afterPush = false := by
  simp [afterPush, afterDeassert, postReset, preReset, secureFifoStep, secureNextCount,
    secureFifoReachableInv, secureFifoSumInv, secureFifoErr, idleIn, pushA5,
    memAB]

/-- Secondary counter really wraps from 3 to 2 on the first push (the
non-zero secondary state is not constant). -/
example : (secureNextCount (0 : BitVec 2) (3 : BitVec 2) true).1 = 1 ∧
    (secureNextCount (0 : BitVec 2) (3 : BitVec 2) true).2 = 2 := by
  decide

/-! ## (c) reset branch ARST values and storage hold -/

example :
    let s := secureFifoStep afterPush false pushA5
    s.wptrPri = 0 ∧ s.wptrSec = 3 ∧ s.rptrPri = 0 ∧ s.rptrSec = 3 ∧
      s.wErr = false ∧ s.rErr = false ∧ s.underRst = true ∧
      s.mem 0 = 0xA5 ∧ s.mem 1 = 0x5A ∧
      secureFifoReachableInv s := by
  simp [afterPush, afterDeassert, postReset, preReset, secureFifoStep, secureNextCount,
    secureFifoReachableInv, secureFifoSumInv, idleIn, pushA5, memAB]

/-! ## (d) concrete one-step projection and headline witnesses -/

example :
    secureFifoToGState (secureFifoStep afterDeassert true pushA5) =
        Gen.PrimFifoD2.step (secureFifoToGState afterDeassert) true pushA5 ∧
      (secureFifoStep afterDeassert true pushA5).wptrPri = 1 ∧
      (secureFifoStep afterDeassert true pushA5).wptrSec = 2 ∧
      (secureFifoStep afterDeassert true pushA5).mem 0 = 0xA5 := by
  have h := secureFifo_one_step_projection afterDeassert true pushA5
  refine ⟨h, ?_⟩
  simp [afterDeassert, postReset, preReset, secureFifoStep, secureNextCount, idleIn, pushA5,
    memAB]

/-- Pop after the push empties the FIFO and advances the read pointer. -/
example :
    secureFifoToGState (secureFifoStep afterPush true popIn) =
        Gen.PrimFifoD2.step (secureFifoToGState afterPush) true popIn ∧
      (secureFifoStep afterPush true popIn).rptrPri = 1 ∧
      (secureFifoStep afterPush true popIn).rptrSec = 2 := by
  have h := secureFifo_one_step_projection afterPush true popIn
  refine ⟨h, ?_, ?_⟩
  · simp [afterPush, afterDeassert, postReset, preReset, secureFifoStep, secureNextCount, idleIn,
      pushA5, popIn]
  · simp [afterPush, afterDeassert, postReset, preReset, secureFifoStep, secureNextCount, idleIn,
      pushA5, popIn]

/-- Full FIFO: a push is blocked (`wptr = rptr + 2`), projection still holds. -/
example :
    secureFifoToGState (secureFifoStep fullState true pushA5) =
        Gen.PrimFifoD2.step (secureFifoToGState fullState) true pushA5 ∧
      (secureFifoStep fullState true pushA5).wptrPri = 2 ∧
      (secureFifoStep fullState true pushA5).mem 0 = 0xA5 ∧
      secureFifoReachableInv fullState := by
  have hs : secureFifoReachableInv fullState := by
    simp [fullState, secureFifoReachableInv, secureFifoSumInv, memAB]
  have h := secureFifo_one_step_projection fullState true pushA5
  refine ⟨h, ?_, ?_, hs⟩
  · simp [secureFifoStep, secureNextCount, fullState, memAB]
  · simp [secureFifoStep, secureNextCount, fullState, memAB]

/-- Empty FIFO: a pop is blocked (`wptr = rptr`), projection still holds. -/
example :
    secureFifoToGState (secureFifoStep emptyState true popIn) =
        Gen.PrimFifoD2.step (secureFifoToGState emptyState) true popIn ∧
      (secureFifoStep emptyState true popIn).rptrPri = 0 ∧
      secureFifoReachableInv emptyState := by
  have hs : secureFifoReachableInv emptyState := by
    simp [emptyState, secureFifoReachableInv, secureFifoSumInv, memAB]
  have h := secureFifo_one_step_projection emptyState true popIn
  refine ⟨h, ?_, hs⟩
  simp [secureFifoStep, secureNextCount, emptyState, memAB]

/-- Reset branch projection holds for a non-invariant state as well (the
projection theorem is unconditional). -/
example :
    secureFifoToGState (secureFifoStep preReset false pushA5) =
      Gen.PrimFifoD2.step (secureFifoToGState preReset) false pushA5 :=
  secureFifo_one_step_projection preReset false pushA5

/-- Headline instantiated on the concrete reachable state after reset/deassert. -/
example :
    secureFifoToGState (secureFifoStep afterDeassert true pushA5) =
        Gen.PrimFifoD2.step (secureFifoToGState afterDeassert) true pushA5 ∧
      secureFifoErr (secureFifoStep afterDeassert true pushA5) = false ∧
      secureFifoReachableInv (secureFifoStep afterDeassert true pushA5) := by
  have hs : secureFifoReachableInv afterDeassert := by
    simp [afterDeassert, postReset, preReset, secureFifoStep, secureNextCount,
      secureFifoReachableInv, secureFifoSumInv, idleIn, memAB]
  exact secureFifo_secure_bridge afterDeassert true pushA5 hs

/-! ## (e) non-vacuous pin binding -/

example :
    primFifoSecurePin.jsonPath =
      "research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json" ∧
    primFifoSecurePin.jsonSha256 =
      "83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20" ∧
    primFifoSecurePin.yosysVersion = "0.71+164" ∧
    primFifoSecurePin.cells = 140 ∧
    primFifoSecurePin.storageWidth = 16 :=
  primFifoSecure_pin_binding

example :
    primFifoSecurePin.wptrPrimaryCell ≠ primFifoSecurePin.wptrSecondaryCell ∧
      primFifoSecurePin.rptrPrimaryCell ≠ primFifoSecurePin.rptrSecondaryCell ∧
      primFifoSecurePin.wptrErrCell ≠ primFifoSecurePin.rptrErrCell ∧
      primFifoSecurePin.underRstCell = "$procdff$234" ∧
      primFifoSecurePin.storageCell = "$procdff$227" := by
  simp [primFifoSecurePin]

/-! ## (f) documented non-claims -/

/-- The model has no `clr_i` input (fixed to 0 by contract) and its reset
branch holds reset-less storage even with an active write input; this is the
frozen model convention and does not assert the mid-stream RTL storage-write
caveat (explicitly outside scope), nor physical fault-injection detection,
full Verilog semantics, or mathematical novelty. -/
example :
    (secureFifoStep afterPush false pushA5).mem 0 = 0xA5 ∧
      (secureFifoStep afterPush false pushA5).mem 1 = 0x5A ∧
      (secureFifoStep afterPush false pushA5).underRst = true := by
  simp [afterPush, afterDeassert, postReset, preReset, secureFifoStep, secureNextCount,
    idleIn, pushA5, memAB]

end SecureFifoAudit

import SilicaMine.Spec.Gen.PrimArbiterPpcN4
import SilicaMine.Protocol.RoundRobinArbiter
import Mathlib

/-!
# G2 skeleton for `prim-arbiter-curiosity` (issue #50)

Every frozen statement of `SilicaMine/Spec/YosysPrimArbiterPpc.lean` appears
here with a `sorry` body.  It lives outside `SilicaMine/` so a skeleton
`sorry` never pollutes the production build.  The real proofs are in the link
module; this file is the contract-to-signature evidence for G2.  A clean
`lake env lean` on it exits 0 with only the expected `declaration uses 'sorry'`
warnings.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Spec.Gen.PrimArbiterPpcN4

abbrev gStep (s : GState) (rst_n : Bool) (req : BitVec 4) (ready : Bool) : GState :=
  step s rst_n req ready

abbrev gOut (s : GState) (req : BitVec 4) (ready : Bool) : PpcOut :=
  out s req ready

abbrev gInit : GState := init

def maskTopInv (m : BitVec 4) : Prop :=
  forall i : Fin 3, m.getLsbD i.val = true -> m.getLsbD (i.val + 1) = true

def onehot0 (x : BitVec 4) : Prop :=
  x = 0 ∨ ∃ i : Fin 4, x = (1 : BitVec 4) <<< i.val

def gStepMutMaskWrap (s : GState) (rst_n : Bool) (req : BitVec 4) (ready : Bool) : GState :=
  let p := ppcOut s req
  { mask := if rst_n then
      (if req != 0 && ready then
        BitVec.ofBoolListLE [p.getLsbD 3, p.getLsbD 0, p.getLsbD 1, p.getLsbD 2]
       else if req != 0 && !ready then p else s.mask)
    else 0 }

theorem primArbiterPpc_first (s : GState) (req : BitVec 4) (ready : Bool)
    (hM : maskTopInv s.mask) :
    maskTopInv (gStep s true req ready).mask ∧
      onehot0 (gOut s req ready).gnt ∧
      (req ≠ 0 → ready = false →
        (gOut (gStep s true req false) req false).idx =
          (gOut s req false).idx) := by
  sorry

theorem primArbiterPpc_mask_top_step (s : GState) (req : BitVec 4) (ready : Bool)
    (hM : maskTopInv s.mask) : maskTopInv (gStep s true req ready).mask := by
  sorry

theorem primArbiterPpc_gnt_onehot0 (s : GState) (req : BitVec 4) (ready : Bool) :
    onehot0 (gOut s req ready).gnt := by
  sorry

theorem primArbiterPpc_backpressure_lock (s : GState) (req : BitVec 4)
    (hM : maskTopInv s.mask) (hreq : req ≠ 0) :
    (gOut (gStep s true req false) req false).idx = (gOut s req false).idx := by
  sorry

theorem primArbiterPpc_idx_gnt_agree (s : GState) (req : BitVec 4) (hreq : req ≠ 0) :
    (gOut s req true).gnt = (1 : BitVec 4) <<< (gOut s req true).idx.toNat := by
  sorry

theorem primArbiterPpc_reset (s : GState) (req : BitVec 4) (ready : Bool) :
    gStep s false req ready = gInit := by
  sorry

theorem primArbiterPpc_mask_wrap_killed (s : GState) (req : BitVec 4)
    (hM : maskTopInv s.mask) :
    (gStepMutMaskWrap s true req true).mask ≠ (gStep s true req true).mask := by
  sorry

end SilicaMine.Spec

/-
Frozen G2 skeleton for `arbiter-liveness` (issue #56).

This file lives outside `SilicaMine/`, is NOT imported by the production
build, and records the exact G3 signatures from `contract.json`.  The `sorry`
placeholders here are only for type elaboration of the frozen statement; the
production modules have no `sorry`, no `admit` and no `native_decide`.
-/

import SilicaMine.Spec.YosysPrimArbiterPpc
import SilicaMine.Spec.YosysPrimArbiterPpcLarge
import SilicaMine.Protocol.RoundRobinArbiter
import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

namespace SilicaMine.Spec

def ppcRun4 (s : SilicaMine.Spec.Gen.PrimArbiterPpcN4.GState) (req : BitVec 4) :
    Nat → SilicaMine.Spec.Gen.PrimArbiterPpcN4.GState
  | 0 => s
  | k + 1 => SilicaMine.Spec.PrimArbiterPpcLink.gStep (ppcRun4 s req k) true req true

def ppcRank4 (m : BitVec 4) (i : Fin 4) : Nat := (i.val + (BitVec.cpop m).toNat) % 4

theorem ppc_rank_step4 (s : SilicaMine.Spec.Gen.PrimArbiterPpcN4.GState)
    (req : BitVec 4) (i : Fin 4) (hM : SilicaMine.Spec.maskTopInv s.mask)
    (hi : req.getLsbD i.val = true) :
    (SilicaMine.Spec.PrimArbiterPpcLink.gOut s req true).gnt.getLsbD i.val = true ∨
      ppcRank4 (SilicaMine.Spec.PrimArbiterPpcLink.gStep s true req true).mask i <
        ppcRank4 s.mask i := by
  sorry

theorem ppc_bounded_response4 (s : SilicaMine.Spec.Gen.PrimArbiterPpcN4.GState)
    (req : BitVec 4) (i : Fin 4) (hM : SilicaMine.Spec.maskTopInv s.mask)
    (hi : req.getLsbD i.val = true) :
    ∃ k : Fin 5,
      (SilicaMine.Spec.PrimArbiterPpcLink.gOut (ppcRun4 s req k.val) req true).gnt.getLsbD i.val = true := by
  sorry

def ppcRun8 (s : SilicaMine.Spec.PrimArbiterPpcLargeLink.GState8) (req : BitVec 8) :
    Nat → SilicaMine.Spec.PrimArbiterPpcLargeLink.GState8
  | 0 => s
  | k + 1 => SilicaMine.Spec.PrimArbiterPpcLargeLink.gStep8 (ppcRun8 s req k) true req true

def ppcRank8 (m : BitVec 8) (i : Fin 8) : Nat := (i.val + (BitVec.cpop m).toNat) % 8

theorem ppc_rank_step8 (s : SilicaMine.Spec.PrimArbiterPpcLargeLink.GState8)
    (req : BitVec 8) (i : Fin 8) (hM : SilicaMine.Spec.maskTopInv8 s.mask)
    (hi : req.getLsbD i.val = true) :
    (SilicaMine.Spec.PrimArbiterPpcLargeLink.gOut8 s req true).gnt.getLsbD i.val = true ∨
      ppcRank8 (SilicaMine.Spec.PrimArbiterPpcLargeLink.gStep8 s true req true).mask i <
        ppcRank8 s.mask i := by
  sorry

theorem ppc_bounded_response8 (s : SilicaMine.Spec.PrimArbiterPpcLargeLink.GState8)
    (req : BitVec 8) (i : Fin 8) (hM : SilicaMine.Spec.maskTopInv8 s.mask)
    (hi : req.getLsbD i.val = true) :
    ∃ k : Fin 9,
      (SilicaMine.Spec.PrimArbiterPpcLargeLink.gOut8 (ppcRun8 s req k.val) req true).gnt.getLsbD i.val = true := by
  sorry

theorem eventually_granted (N : Nat) (inp : Nat → SilicaMine.Protocol.ArbInput)
    (i : Nat) (hi : i < N + 1) (hreq : ∀ t, (inp t).req i = true) :
    ∃ t, t ≤ N + 2 ∧ ((SilicaMine.Protocol.arbiterCircuit N).eval inp t).grant i = true := by
  sorry

theorem no_starvation (N : Nat) (inp : Nat → SilicaMine.Protocol.ArbInput)
    (i : Nat) (hi : i < N + 1) (hreq : ∀ t, (inp t).req i = true) :
    ∀ t0, ∃ t, t0 ≤ t ∧ t ≤ t0 + N + 2 ∧
      ((SilicaMine.Protocol.arbiterCircuit N).eval (fun u => inp (t0 + u)) (t - t0)).grant i = true := by
  sorry

-- Exact G3 signature of the RTL -> abstract transfer.  It states the
-- one-step commuting of `alpha(mask) = if m = 0 then 0 else N - popcount m`
-- with `gnt.getLsbD i <-> grant i`, the pointer update, and the time shift
-- t -> t+1 used by `eventually_granted` / `no_starvation`.
def alpha4 (m : BitVec 4) : Nat := if m = 0 then 0 else 4 - (BitVec.cpop m).toNat
def alpha8 (m : BitVec 8) : Nat := if m = 0 then 0 else 8 - (BitVec.cpop m).toNat

-- The abstract arbiter has N+1 clients; the idle client N is projected to 0.
def beta4 (p : Nat) : Nat := if p = 4 then 0 else p
def beta8 (p : Nat) : Nat := if p = 8 then 0 else p

def absReq4 (req : BitVec 4) : Nat → Bool :=
  fun j => if h : j < 4 then req.getLsbD j else false

def absReq8 (req : BitVec 8) : Nat → Bool :=
  fun j => if h : j < 8 then req.getLsbD j else false

theorem ppc_liveness_transfer (N : Nat) (hN : N = 4 ∨ N = 8) :
    (N = 4 →
      ((∀ (m : BitVec 4) (req : BitVec 4) (i : Fin 4),
          let s : SilicaMine.Spec.Gen.PrimArbiterPpcN4.GState := { mask := m }
          SilicaMine.Spec.maskTopInv m →
          (SilicaMine.Spec.PrimArbiterPpcLink.gOut s req true).gnt.getLsbD i.val = true →
            (SilicaMine.Protocol.mkGrant
                (SilicaMine.Protocol.findGrant 5 (alpha4 m) (absReq4 req)) i.val = true) ∧
            (beta4 (SilicaMine.Protocol.arbNextPtr 4 (alpha4 m) (absReq4 req)) =
              alpha4 (SilicaMine.Spec.PrimArbiterPpcLink.gStep s true req true).mask)) ∧
      (∀ (req : BitVec 4) (i : Fin 4) (hi : req.getLsbD i.val = true),
        ∃ t : Nat, t ≤ 5 ∧
          ((SilicaMine.Protocol.arbiterCircuit 4).eval
            (fun _ => ⟨absReq4 req⟩) (t + 1)).grant i.val = true))) ∧
    (N = 8 →
      ((∀ (m : BitVec 8) (req : BitVec 8) (i : Fin 8),
          let s : SilicaMine.Spec.PrimArbiterPpcLargeLink.GState8 := { mask := m }
          SilicaMine.Spec.maskTopInv8 m →
          (SilicaMine.Spec.PrimArbiterPpcLargeLink.gOut8 s req true).gnt.getLsbD i.val = true →
            (SilicaMine.Protocol.mkGrant
                (SilicaMine.Protocol.findGrant 9 (alpha8 m) (absReq8 req)) i.val = true) ∧
            (beta8 (SilicaMine.Protocol.arbNextPtr 8 (alpha8 m) (absReq8 req)) =
              alpha8 (SilicaMine.Spec.PrimArbiterPpcLargeLink.gStep8 s true req true).mask)) ∧
      (∀ (req : BitVec 8) (i : Fin 8) (hi : req.getLsbD i.val = true),
        ∃ t : Nat, t ≤ 9 ∧
          ((SilicaMine.Protocol.arbiterCircuit 8).eval
            (fun _ => ⟨absReq8 req⟩) (t + 1)).grant i.val = true))) := by
  sorry

end SilicaMine.Spec

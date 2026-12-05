import SilicaMine.Spec.ArbiterLiveness
import SilicaMine.Spec.ArbiterLivenessLarge
import SilicaMine.Protocol.RoundRobinArbiter
import Mathlib

/-
Abstract liveness wrappers and the kernel-checked RTL -> abstract transfer
(issue #56).  The frozen `RoundRobinArbiter.lean` is imported unchanged;
the wrappers only re-instantiate its existing starvation theorem.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- Thin wrapper of the frozen `arbiter_starvation_free`: a continuously
asserted request is granted within `N+2` cycles. -/
theorem eventually_granted (N : Nat) (inp : Nat → SilicaMine.Protocol.ArbInput)
    (i : Nat) (hi : i < N + 1) (hreq : ∀ t, (inp t).req i = true) :
    ∃ t, t ≤ N + 2 ∧ ((SilicaMine.Protocol.arbiterCircuit N).eval inp t).grant i = true := by
  exact SilicaMine.Protocol.arbiter_starvation_free N inp i hi hreq

/-- No starvation after any suffix of a continuously asserted request:
shift time by `t0` and keep the same `N+2` bound. -/
theorem no_starvation (N : Nat) (inp : Nat → SilicaMine.Protocol.ArbInput)
    (i : Nat) (hi : i < N + 1) (hreq : ∀ t, (inp t).req i = true) :
    ∀ t0, ∃ t, t0 ≤ t ∧ t ≤ t0 + N + 2 ∧
      ((SilicaMine.Protocol.arbiterCircuit N).eval (fun u => inp (t0 + u)) (t - t0)).grant i = true := by
  intro t0
  obtain ⟨t, ht, hg⟩ := eventually_granted N (fun u => inp (t0 + u)) i hi
    (fun t => hreq (t0 + t))
  refine ⟨t0 + t, by omega, by omega, ?_⟩
  simpa using hg

/-- One-step commutation plus the time shift `t -> t+1`: the RTL grant at a
cycle is the abstract (registered) grant one cycle later, with pointer
`alpha(mask)` and abstract client `N` idle.  The RTL bounded-response trace
therefore feeds `eventually_granted` / `no_starvation`. -/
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
  constructor
  · intro h4
    constructor
    · intro m req i s hM hg
      exact ppc_grant_abs4 m req i hM hg
    · intro req i hi
      obtain ⟨k, hk⟩ := ppc_bounded_response4 SilicaMine.Spec.Gen.PrimArbiterPpcN4.init
        req i (by decide) hi
      refine ⟨k.val, by omega, ?_⟩
      rw [SilicaMine.Protocol.arbEval_succ_grant]
      change SilicaMine.Protocol.mkGrant
        (SilicaMine.Protocol.findGrant 5
          (SilicaMine.Protocol.ptrRunFrom 4 0 (absInp4 req) k.val) (absReq4 req)) i.val = true
      have hproj := ppc_ptr_run4_eq_alpha req k.val
      have hfg := ppc_findGrant_beta4
        ⟨SilicaMine.Protocol.ptrRunFrom 4 0 (absInp4 req) k.val,
          SilicaMine.Protocol.ptrRunFrom_lt 4 0 (absInp4 req) k.val (by omega)⟩ req
      rw [hfg, hproj]
      exact (ppc_grant_abs4 (ppcRun4 SilicaMine.Spec.Gen.PrimArbiterPpcN4.init req k.val).mask
        req i (ppcRun4_top req k.val) hk).1
  · intro h8
    constructor
    · intro m req i s hM hg
      exact ppc_grant_abs8 m req i hM hg
    · intro req i hi
      obtain ⟨k, hk⟩ := ppc_bounded_response8 SilicaMine.Spec.PrimArbiterPpcLargeLink.gInit8
        req i (by decide) hi
      refine ⟨k.val, by omega, ?_⟩
      rw [SilicaMine.Protocol.arbEval_succ_grant]
      change SilicaMine.Protocol.mkGrant
        (SilicaMine.Protocol.findGrant 9
          (SilicaMine.Protocol.ptrRunFrom 8 0 (absInp8 req) k.val) (absReq8 req)) i.val = true
      have hproj := ppc_ptr_run8_eq_alpha req k.val
      have hfg := ppc_findGrant_beta8
        ⟨SilicaMine.Protocol.ptrRunFrom 8 0 (absInp8 req) k.val,
          SilicaMine.Protocol.ptrRunFrom_lt 8 0 (absInp8 req) k.val (by omega)⟩ req
      rw [hfg, hproj]
      exact (ppc_grant_abs8 (ppcRun8 SilicaMine.Spec.PrimArbiterPpcLargeLink.gInit8 req k.val).mask
        req i (ppcRun8_top req k.val) hk).1

end SilicaMine.Spec

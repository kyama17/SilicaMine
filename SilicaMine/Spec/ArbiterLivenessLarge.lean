import SilicaMine.Spec.YosysPrimArbiterPpcLarge
import SilicaMine.Protocol.RoundRobinArbiter
import Mathlib

/-
N=8 lift of the kernel-checked liveness contract (issue #56).  Additive to
the frozen #52 links.  The full 256-mask decision is avoided by first
enumerating the nine reachable top-closed masks; the theorem statements are
unchanged.  F1 fired: `decide` is the kernel acceptability test; the rank
is an explanatory certificate only.
-/

set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

attribute [instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

namespace SilicaMine.Spec

open SilicaMine.Spec.PrimArbiterPpcLargeLink

abbrev GState8 := SilicaMine.Spec.PrimArbiterPpcLargeLink.GState8

/-- Constant-request, ready-asserted run of the generated N=8 model. -/
def ppcRun8 (s : GState8) (req : BitVec 8) : Nat → GState8
  | 0 => s
  | k + 1 => gStep8 (ppcRun8 s req k) true req true

/-- Explanatory rank: cyclic distance from the priority cut `8 - popcount(m)`. -/
def ppcRank8 (m : BitVec 8) (i : Fin 8) : Nat :=
  (i.val + (BitVec.cpop m).toNat) % 8

/-- Exactly the nine reachable top-closed masks (suffixes of ones from the
MSB).  Kernel-decided once over the 8-bit state space. -/
theorem maskTopInv8_cases (m : BitVec 8) (hM : maskTopInv8 m) :
    m = 0 ∨ m = 0x80 ∨ m = 0xC0 ∨ m = 0xE0 ∨ m = 0xF0 ∨
    m = 0xF8 ∨ m = 0xFC ∨ m = 0xFE ∨ m = 0xFF := by
  decide +revert

/-- Case-split rank step: 9 masks x 256 requests x 8 indices. -/
theorem ppc_rank_step8_cases (m : BitVec 8)
    (hm : m = 0 ∨ m = 0x80 ∨ m = 0xC0 ∨ m = 0xE0 ∨ m = 0xF0 ∨
      m = 0xF8 ∨ m = 0xFC ∨ m = 0xFE ∨ m = 0xFF)
    (req : BitVec 8) (i : Fin 8) (hi : req.getLsbD i.val = true) :
    (gOut8 ({ mask := m } : GState8) req true).gnt.getLsbD i.val = true ∨
      ppcRank8 (gStep8 ({ mask := m } : GState8) true req true).mask i < ppcRank8 m i := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +revert

/-- One-step rank certificate at N=8.  The disjunct is necessary: a bare
strict inequality is false at the granting cycle. -/
theorem ppc_rank_step8 (s : GState8) (req : BitVec 8) (i : Fin 8)
    (hM : maskTopInv8 s.mask) (hi : req.getLsbD i.val = true) :
    (gOut8 s req true).gnt.getLsbD i.val = true ∨
      ppcRank8 (gStep8 s true req true).mask i < ppcRank8 s.mask i := by
  simpa using ppc_rank_step8_cases s.mask (maskTopInv8_cases s.mask hM) req i hi

/-- Case-split bounded response: 9 masks x 256 requests x 8 indices x 9 k.
The bound is deliberately not sharpened (exploratory worst case k=7). -/
theorem ppc_bounded_response8_cases (m : BitVec 8)
    (hm : m = 0 ∨ m = 0x80 ∨ m = 0xC0 ∨ m = 0xE0 ∨ m = 0xF0 ∨
      m = 0xF8 ∨ m = 0xFC ∨ m = 0xFE ∨ m = 0xFF)
    (req : BitVec 8) (i : Fin 8) (hi : req.getLsbD i.val = true) :
    ∃ k : Fin 9,
      (gOut8 (ppcRun8 ({ mask := m } : GState8) req k.val) req true).gnt.getLsbD i.val = true := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +revert

/-- **N=8 headline.**  A continuously asserted requester is granted within
`k <= 8` edges under `rst_n=true, ready=true`. -/
theorem ppc_bounded_response8 (s : GState8) (req : BitVec 8) (i : Fin 8)
    (hM : maskTopInv8 s.mask) (hi : req.getLsbD i.val = true) :
    ∃ k : Fin 9, (gOut8 (ppcRun8 s req k.val) req true).gnt.getLsbD i.val = true := by
  rcases s with ⟨mask⟩
  simpa using ppc_bounded_response8_cases mask (maskTopInv8_cases mask hM) req i hi

/-! ### RTL -> abstract one-step transfer data (N=8)

As at N=4, the frozen abstract arbiter has 9 clients while the RTL has 8;
abstract client 8 is held idle and `beta8` projects it back to 0. -/

def alpha8 (m : BitVec 8) : Nat := if m = 0 then 0 else 8 - (BitVec.cpop m).toNat

def beta8 (p : Nat) : Nat := if p = 8 then 0 else p

def absReq8 (req : BitVec 8) : Nat → Bool :=
  fun j => if j < 8 then req.getLsbD j else false

def absInp8 (req : BitVec 8) : Nat → SilicaMine.Protocol.ArbInput :=
  fun _ => ⟨absReq8 req⟩

theorem ppcRun8_top (req : BitVec 8) : ∀ t, maskTopInv8 (ppcRun8 gInit8 req t).mask := by
  intro t
  induction t with
  | zero => simp [ppcRun8, gInit8]; decide
  | succ t ih =>
      change maskTopInv8 (gStep8 (ppcRun8 gInit8 req t) true req true).mask
      exact primArbiterPpcN8MaskTopStep (ppcRun8 gInit8 req t) req true ih

theorem ppc_grant_abs8_cases (m : BitVec 8)
    (hm : m = 0 ∨ m = 0x80 ∨ m = 0xC0 ∨ m = 0xE0 ∨ m = 0xF0 ∨
      m = 0xF8 ∨ m = 0xFC ∨ m = 0xFE ∨ m = 0xFF)
    (req : BitVec 8) (i : Fin 8) :
    (gOut8 ({ mask := m } : GState8) req true).gnt.getLsbD i.val = true →
      (SilicaMine.Protocol.mkGrant
          (SilicaMine.Protocol.findGrant 9 (alpha8 m) (absReq8 req)) i.val = true) ∧
      (beta8 (SilicaMine.Protocol.arbNextPtr 8 (alpha8 m) (absReq8 req)) =
        alpha8 (gStep8 ({ mask := m } : GState8) true req true).mask) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +revert

theorem ppc_grant_abs8 (m : BitVec 8) (req : BitVec 8) (i : Fin 8)
    (hM : maskTopInv8 m) :
    (gOut8 ({ mask := m } : GState8) req true).gnt.getLsbD i.val = true →
      (SilicaMine.Protocol.mkGrant
          (SilicaMine.Protocol.findGrant 9 (alpha8 m) (absReq8 req)) i.val = true) ∧
      (beta8 (SilicaMine.Protocol.arbNextPtr 8 (alpha8 m) (absReq8 req)) =
        alpha8 (gStep8 ({ mask := m } : GState8) true req true).mask) := by
  exact ppc_grant_abs8_cases m (maskTopInv8_cases m hM) req i

theorem ppc_findGrant_beta8 (p : Fin 9) (req : BitVec 8) :
    SilicaMine.Protocol.findGrant 9 p.val (absReq8 req) =
      SilicaMine.Protocol.findGrant 9 (beta8 p.val) (absReq8 req) := by
  decide +revert

theorem ppc_alpha_step8_proj_cases (m : BitVec 8)
    (hm : m = 0 ∨ m = 0x80 ∨ m = 0xC0 ∨ m = 0xE0 ∨ m = 0xF0 ∨
      m = 0xF8 ∨ m = 0xFC ∨ m = 0xFE ∨ m = 0xFF)
    (req : BitVec 8) (p : Fin 9) (hp : beta8 p.val = alpha8 m) :
    beta8 (SilicaMine.Protocol.arbNextPtr 8 p.val (absReq8 req)) =
      alpha8 (gStep8 ({ mask := m } : GState8) true req true).mask := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +revert

theorem ppc_alpha_step8_proj (m : BitVec 8) (req : BitVec 8) (p : Fin 9)
    (hM : maskTopInv8 m) (hp : beta8 p.val = alpha8 m) :
    beta8 (SilicaMine.Protocol.arbNextPtr 8 p.val (absReq8 req)) =
      alpha8 (gStep8 ({ mask := m } : GState8) true req true).mask := by
  exact ppc_alpha_step8_proj_cases m (maskTopInv8_cases m hM) req p hp

theorem ppc_ptr_run8_eq_alpha (req : BitVec 8) (t : Nat) :
    beta8 (SilicaMine.Protocol.ptrRunFrom 8 0 (absInp8 req) t) =
      alpha8 (ppcRun8 gInit8 req t).mask := by
  induction t with
  | zero => simp [SilicaMine.Protocol.ptrRunFrom, ppcRun8,
      SilicaMine.Spec.Gen.PrimArbiterPpcN8Edp0.init, beta8, alpha8]
  | succ t ih =>
      simp only [SilicaMine.Protocol.ptrRunFrom, absInp8, ppcRun8]
      have hlt : SilicaMine.Protocol.ptrRunFrom 8 0 (absInp8 req) t < 9 := by
        exact SilicaMine.Protocol.ptrRunFrom_lt 8 0 (absInp8 req) t (by omega)
      exact ppc_alpha_step8_proj (ppcRun8 gInit8 req t).mask req
        ⟨SilicaMine.Protocol.ptrRunFrom 8 0 (absInp8 req) t, hlt⟩
        (ppcRun8_top req t) ih

end SilicaMine.Spec

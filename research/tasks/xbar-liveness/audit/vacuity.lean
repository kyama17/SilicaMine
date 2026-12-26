import SilicaMine.Protocol.Axi4LiteCrossbarLiveness

/-!
# Vacuity witnesses for `xbar-liveness` (issue #147)

Concrete, non-vacuous instantiations of the frozen contract:

* (a) `N = 2` fair stream `xbarFairWitnessInput` (all requests true,
  `slaveResp` on odd cycles) is fair, with explicit busy and `slaveResp`
  cycles;
* (b) concrete service: master 0 receives `mresp` at cycle 2 and master 1 at
  cycle 4 (and both persistently requesting masters are served), including
  headline instantiations with arbitrary positive start time `t0 = 5` and
  arbitrary in-range master under the concrete `N = 2` witness;
* (c) the constant false `slaveResp` stream is busy at cycle 1, has no future
  `slaveResp` at all, is not fair, and never serves master 0;
* (d) `N = 3` and `N = 4` concrete fair schedules serve every persistent
  in-range master (concrete response cycles, plus headline instantiations);
* (e) explicit instantiations of Phase 1 `xbar_busy_eventually_response` and
  the headline `xbar_persistent_eventually_served` with non-vacuous
  hypotheses;
* (f) no-request idle edge and out-of-range master edge: an idle no-request
  stream stays idle and never satisfies persistence; an out-of-range master
  `2` for `N = 2` is never served; the `N = 0` boundary is outside the scope
  of the non-vacuous claim and remains idle.

All hypotheses are concrete and satisfiable; no `False` or empty hypotheses
are used.  This file contains concrete instantiations only, adds or weakens
no frozen definition, and does not replace the proofs.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbarLiveness.Vacuity

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar
open SilicaMine.Protocol.Axi4LiteCrossbarLiveness

/-- The alternating parity witness stream is fair for any `N`. -/
private theorem xbar_fair_witness_input_fair (N : Nat) :
    XbarFairSlave N xbarFairWitnessInput := by
  intro t _hbusy
  by_cases ht : t % 2 = 1
  · refine ⟨t, Nat.le_refl t, ?_⟩
    simp [xbarFairWitnessInput, ht]
  · have ht0 : t % 2 = 0 := by
      have hlt : t % 2 < 2 := Nat.mod_lt t (by decide)
      omega
    refine ⟨t + 1, by omega, ?_⟩
    have hone : (t + 1) % 2 = 1 := by
      rw [Nat.add_mod, ht0]
    simp [xbarFairWitnessInput, hone]

/-! ## (a) `N = 2` fair witness: fairness with explicit busy/slaveResp cycles -/

example : XbarFairSlave 2 xbarFairWitnessInput :=
  xbar_fair_witness_is_fair

example : (xbarFairWitnessInput 1).slaveResp = true := by decide

example : (xbarFairWitnessInput 2).slaveResp = false := by decide

example : (xbarRun 2 xbarFairWitnessInput 1).busy = true := by decide

example : (xbarRun 2 xbarFairWitnessInput 1).owner = 0 := by decide

example : (xbarRun 2 xbarFairWitnessInput 4).busy = false := by decide

/-! ## (b) Concrete service at cycles 2 and 4 -/

example : (xbarOut (xbarRun 2 xbarFairWitnessInput 2)).mresp 0 = true := by
  decide

example : (xbarOut (xbarRun 2 xbarFairWitnessInput 2)).mresp 1 = false := by
  decide

example : (xbarOut (xbarRun 2 xbarFairWitnessInput 4)).mresp 1 = true := by
  decide

example : (xbarOut (xbarRun 2 xbarFairWitnessInput 4)).mresp 0 = false := by
  decide

/-- Both persistent masters are eventually served (concrete `N = 2`). -/
example :
    (∃ t, (xbarOut (xbarRun 2 xbarFairWitnessInput t)).mresp 0 = true) ∧
      (∃ t, (xbarOut (xbarRun 2 xbarFairWitnessInput t)).mresp 1 = true) :=
  xbar_fair_witness_serves_both

/-- The `N = 2` stream is persistently requesting for both masters from any
start time `t0`. -/
example (t0 : Nat) : XbarPersistentReq xbarFairWitnessInput 0 t0 ∧
    XbarPersistentReq xbarFairWitnessInput 1 t0 := by
  constructor <;> intro t _ <;> rfl

/-! ## (c) Unfair constant-false stream: busy, never responds, not fair -/

example : (xbarRun 2 xbarUnfairInput 1).busy = true := by decide

example : (xbarRun 2 xbarUnfairInput 3).busy = true := by decide

example : (xbarRun 2 xbarUnfairInput 3).resp = false := by decide

example : ∀ u, (xbarUnfairInput u).slaveResp = false := by
  intro u
  rfl

example : ¬ XbarFairSlave 2 xbarUnfairInput := xbar_unfair_not_fair

example : ∀ t, (xbarOut (xbarRun 2 xbarUnfairInput t)).mresp 0 = false :=
  xbar_unfair_slave_no_mresp0

example : (xbarOut (xbarRun 2 xbarUnfairInput 0)).mresp 0 = false := by
  decide

example : (xbarOut (xbarRun 2 xbarUnfairInput 5)).mresp 0 = false := by
  decide

/-- Explicit derivation from fairness failure at the busy cycle 1:
there is no future `slaveResp` witness. -/
example : ∀ u, 1 ≤ u → ¬ ((xbarUnfairInput u).slaveResp = true) := by
  intro u _ h
  simp [xbarUnfairInput] at h

/-! ## (d) `N = 3` and `N = 4` concrete fair schedules -/

example : XbarFairSlave 3 xbarFairWitnessInput :=
  xbar_fair_witness_input_fair 3

example : XbarFairSlave 4 xbarFairWitnessInput :=
  xbar_fair_witness_input_fair 4

example : (xbarRun 3 xbarFairWitnessInput 1).busy = true ∧
    (xbarRun 3 xbarFairWitnessInput 1).owner = 0 := by
  decide

example : (xbarOut (xbarRun 3 xbarFairWitnessInput 2)).mresp 0 = true := by
  decide

example : (xbarOut (xbarRun 3 xbarFairWitnessInput 4)).mresp 1 = true := by
  decide

example : (xbarOut (xbarRun 3 xbarFairWitnessInput 6)).mresp 2 = true := by
  decide

example : (xbarOut (xbarRun 4 xbarFairWitnessInput 2)).mresp 0 = true := by
  decide

example : (xbarOut (xbarRun 4 xbarFairWitnessInput 4)).mresp 1 = true := by
  decide

example : (xbarOut (xbarRun 4 xbarFairWitnessInput 6)).mresp 2 = true := by
  decide

example : (xbarOut (xbarRun 4 xbarFairWitnessInput 8)).mresp 3 = true := by
  decide

/-- Headline instantiated at `N = 3`: every persistent in-range master is
eventually served under the concrete fair schedule from start `t0 = 0`. -/
example : ∀ i, i < 3 →
    ∃ t, (xbarOut (xbarRun 3 xbarFairWitnessInput t)).mresp i = true := by
  intro i hi
  obtain ⟨t, _ht, hresp⟩ :=
    xbar_persistent_eventually_served 3 (by decide) xbarFairWitnessInput i hi
      0 (by intro u _; rfl) (xbar_fair_witness_input_fair 3)
  exact ⟨t, hresp⟩

/-- Headline instantiated at `N = 4`. -/
example : ∀ i, i < 4 →
    ∃ t, (xbarOut (xbarRun 4 xbarFairWitnessInput t)).mresp i = true := by
  intro i hi
  obtain ⟨t, _ht, hresp⟩ :=
    xbar_persistent_eventually_served 4 (by decide) xbarFairWitnessInput i hi
      0 (by intro u _; rfl) (xbar_fair_witness_input_fair 4)
  exact ⟨t, hresp⟩

/-! ## (e) Explicit Phase 1 and headline instantiations -/

/-- Phase 1 applied to the concrete busy cycle 1 of the `N = 2` witness. -/
example : ∃ v, 1 ≤ v ∧ (xbarRun 2 xbarFairWitnessInput v).resp = true :=
  xbar_busy_eventually_response 2 xbarFairWitnessInput
    xbar_fair_witness_is_fair 1 (by decide)

example : 1 ≤ 2 ∧ (xbarRun 2 xbarFairWitnessInput 2).resp = true :=
  ⟨by decide, by decide⟩

/-- Phase 1 at a concrete `N = 3` busy cycle. -/
example : ∃ v, 1 ≤ v ∧ (xbarRun 3 xbarFairWitnessInput v).resp = true :=
  xbar_busy_eventually_response 3 xbarFairWitnessInput
    (xbar_fair_witness_input_fair 3) 1 (by decide)

/-- Headline at `N = 2`, master 0 and master 1, from start time `t0 = 0`. -/
example : ∃ t, (xbarOut (xbarRun 2 xbarFairWitnessInput t)).mresp 0 = true := by
  obtain ⟨t, _ht, hresp⟩ :=
    xbar_persistent_eventually_served 2 (by decide) xbarFairWitnessInput 0
      (by decide) 0 (by intro u _; rfl) xbar_fair_witness_is_fair
  exact ⟨t, hresp⟩

example : ∃ t, (xbarOut (xbarRun 2 xbarFairWitnessInput t)).mresp 1 = true := by
  obtain ⟨t, _ht, hresp⟩ :=
    xbar_persistent_eventually_served 2 (by decide) xbarFairWitnessInput 1
      (by decide) 0 (by intro u _; rfl) xbar_fair_witness_is_fair
  exact ⟨t, hresp⟩

/-- Arbitrary positive start time `t0 = 5`: the in-range master 0 persistently
requests from cycle 5 onward and the headline returns a service cycle `t ≥ 5`. -/
example : XbarPersistentReq xbarFairWitnessInput 0 5 := by
  intro t _ht
  rfl

example : ∃ t, 5 ≤ t ∧
    (xbarOut (xbarRun 2 xbarFairWitnessInput t)).mresp 0 = true :=
  xbar_persistent_eventually_served 2 (by decide) xbarFairWitnessInput 0
    (by decide) 5 (by intro t _ht; rfl) xbar_fair_witness_is_fair

/-- Arbitrary positive start time `t0 = 7` for master 1 (`t ≥ 7`). -/
example : ∃ t, 7 ≤ t ∧
    (xbarOut (xbarRun 2 xbarFairWitnessInput t)).mresp 1 = true :=
  xbar_persistent_eventually_served 2 (by decide) xbarFairWitnessInput 1
    (by decide) 7 (by intro t _ht; rfl) xbar_fair_witness_is_fair

/-- `t0` is semantically visible: a request asserted only from cycle 5 onward
is persistent from `t0 = 5` but not from `t0 = 0`. -/
private def xbarDelayedReqInput (t : Nat) : XbarInput :=
  { req := fun i => decide (i = 0 ∧ 5 ≤ t), slaveResp := false }

example : XbarPersistentReq xbarDelayedReqInput 0 5 := by
  intro t ht
  simp [xbarDelayedReqInput, ht]

example : ¬ XbarPersistentReq xbarDelayedReqInput 0 0 := by
  intro h
  have h0 := h 0 (Nat.le_refl 0)
  simp [xbarDelayedReqInput] at h0

/-! ## (f) No-request idle, out-of-range, and `N = 0` boundary edges -/

private def xbarNoReqInput (t : Nat) : XbarInput :=
  { req := fun _ => false, slaveResp := decide (t % 2 = 1) }

/-- A no-request stream never satisfies `XbarPersistentReq` (for any `i, t0`). -/
example (i t0 : Nat) : ¬ XbarPersistentReq xbarNoReqInput i t0 := by
  intro h
  have h0 := h t0 (Nat.le_refl t0)
  simp [xbarNoReqInput] at h0

example : (xbarRun 2 xbarNoReqInput 0).busy = false ∧
    (xbarRun 2 xbarNoReqInput 1).busy = false ∧
    (xbarRun 2 xbarNoReqInput 2).busy = false ∧
    (xbarRun 2 xbarNoReqInput 2).ptr = 0 ∧
    (xbarRun 2 xbarNoReqInput 2).resp = false := by
  decide

example : ∀ i, (xbarOut (xbarRun 2 xbarNoReqInput 4)).mresp i = false := by
  intro i
  have hresp : (xbarRun 2 xbarNoReqInput 4).resp = false := by decide
  simp [xbarOut, hresp]

/-- Out-of-range master 2 is persistently requesting in the `N = 2` stream
but is never served; `2 < 2` fails, matching the `i < N` contract hypothesis. -/
example : ¬ (2 < 2) := by decide

example : ∀ t, (xbarOut (xbarRun 2 xbarFairWitnessInput t)).mresp 2 = false := by
  intro t
  have h := xbar_response_exactly_one (N := 2) (by decide : 0 < 2)
    xbarFairWitnessInput t
  by_cases hr : (xbarRun 2 xbarFairWitnessInput t).resp = true
  · obtain ⟨i, hi, _hiOwner, _hiTrue, hother⟩ := h.1 hr
    exact hother 2 (by omega)
  · have hrf : (xbarRun 2 xbarFairWitnessInput t).resp = false :=
      Bool.eq_false_iff.mpr hr
    exact h.2 hrf 2

/-- `N = 0` is the excluded boundary: no grant occurs and the run stays idle. -/
example : ¬ (0 < 0) := by decide

example : (xbarRun 0 xbarFairWitnessInput 3).busy = false := by decide

example : (xbarRun 0 xbarFairWitnessInput 3).resp = false := by decide

end SilicaMine.Protocol.Axi4LiteCrossbarLiveness.Vacuity

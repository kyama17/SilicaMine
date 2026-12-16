import SilicaMine.Spec.XStickyLatency

/-!
# Bus-arbitration / backpressure boundary × X (`x-bus-arbiter`, issue #95)

Additive artifact extension of the frozen width-indexed stateful X detector
`XStateW` and the frozen latency blind-spot layer (`xTopObs`,
`xFreeStreamSpec`, `xTopObs_reg_x_eq_one`, `LatencyRefines`).  A new bus
arbitration / backpressure finite-state machine separates the sampled pending
request register `reqLatch` from the registered in-flight grant vector `grant`
(plus `inFlight` and the round-robin pointer `ptr`).  Under backpressure the
grant vector is held while `reqLatch` independently takes the new sampled
request; a stalled in-flight known `.one` grant whose requester withdraws or
changes is tainted to `.x` (a known -> `.x` transition absent from frozen
absorbing `xStep`); a grant containing `.x` can never retire safely; and every
grant cell `.x` persists for every input stream and every later cycle.

An explicit all-known witness stream (`busAbortStream`, no input `.x`/`.z`)
reaches known `.one` grant at cycle 1, known `.one` -> `.x` at cycle 2, and
stays `.x` forever, while the frozen transported X-free ideal observes 0 at
cycle 2, so the observation gap is exactly 1 and every sub-unity
`LatencyRefines` claim fails.

Frozen imports reused verbatim (never redefined): `FourState` / `SkidInput4`
from `SilicaMine.Spec.XFreeRefinement`; `XState` / `xStep` / `xDet` from
`SilicaMine.Spec.StatefulXDetector` (#53); `XStateW` / `SkidInput4W` / `xStepW`
from `StatefulXDetectorWidth` (#67); `xTopObs` / `xFreeStreamSpec` /
`xTopObs_reg_x_eq_one` from `XStickyLatency` (#73); and `SeqCircuit` /
`LatencyRefines` / `StreamSpec` from `SilicaMine.Core`.

This is a REFORMALIZATION / artifact extension: no full Verilog X semantics,
no fairness/starvation/liveness, no resolution-after-window, no CDC FIFO
resolve rename, no new pin or cost API, and no mathematical novelty.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Core

/-! ## Inputs, state, and helper functions -/

/-- Inputs to the bus arbitration boundary: one four-state request per
requester and a four-state downstream `ready` (backpressure) signal. -/
structure BusInput (N : Nat) where
  req : Fin N → FourState
  ready : FourState

/-- Frozen bus-arbitration state with independent state-variable groups:
the sampled/pending request register, the registered in-flight grant vector,
the in-flight flag, and the round-robin pointer. -/
structure BusState (N : Nat) where
  reqLatch : Fin N → FourState
  grant : XStateW N
  inFlight : Bool
  ptr : Nat

/-- Known-zero grant vector. -/
def zeroGrantX (N : Nat) : XStateW N :=
  fun _ => { reg := .zero, underRst := false, muxX := false }

/-- Cyclic scan of `k` positions starting at `p`, returning the first index
whose request is not `.zero`.  For `N = 0` the scan returns `none`. -/
def scanReq (N : Nat) (req : Fin N → FourState) (p : Nat) : Nat → Option (Fin N)
  | 0 => none
  | k + 1 =>
      if h : p % N < N then
        if req ⟨p % N, h⟩ = .zero then scanReq N req (p + 1) k else some ⟨p % N, h⟩
      else none

/-- Combinational round-robin grant selection over all `N` positions. -/
def busFindGrant (N : Nat) (p : Nat) (req : Fin N → FourState) : Option (Fin N) :=
  scanReq N req p N

/-- Rotating pointer update after granting `sel`. -/
def busNextPtr (N : Nat) (p : Nat) (sel : Option (Fin N)) : Nat :=
  match sel with
  | some j => (j.val + 1) % N
  | none => p % N

/-- Grant latch from a selected request: a known `.one` request yields a known
`.one` grant; any other non-zero (`.x`/`.z`) selected request yields an
unknown-owner `.x` grant; all other entries are known zero. -/
def latchGrant (N : Nat) (sel : Option (Fin N)) (req : Fin N → FourState) : XStateW N :=
  fun k =>
    match sel with
    | none => { reg := .zero, underRst := false, muxX := false }
    | some j =>
        if k = j then
          { reg := if req j = .one then .one else .x, underRst := false, muxX := false }
        else { reg := .zero, underRst := false, muxX := false }

/-- True iff some grant entry is unknown (`.x` or `.z`). -/
def grantUnknownB {N : Nat} (g : XStateW N) : Bool :=
  decide (∃ k : Fin N, (g k).reg = .x ∨ (g k).reg = .z)

/-- In-flight non-retiring update: an in-flight grant is held when the granted
requester keeps its request `.one`, but a known `.one` grant whose requester
withdraws/changes (request not `.one`) is tainted to `.x`.  Existing `.x`
entries are preserved. -/
def taintGrant {N : Nat} (g : XStateW N) (req : Fin N → FourState) : XStateW N :=
  fun j =>
    match (g j).reg with
    | .x => g j
    | .one => if req j = .one then g j else { reg := .x, underRst := false, muxX := false }
    | .zero => g j
    | .z => g j

/-- Initial bus state: no pending request, known-zero grant, idle, pointer 0. -/
def busInit (N : Nat) : BusState N where
  reqLatch := fun _ => .zero
  grant := zeroGrantX N
  inFlight := false
  ptr := 0

/-- Bus arbitration / backpressure transition:
* idle (`inFlight = false`): sample requests into `reqLatch`, cyclically scan
  from `ptr` and latch a grant if any non-zero request exists, enter flight,
  and advance the pointer;
* in-flight (`inFlight = true`): update `reqLatch`, and either retire to idle
  with a known-zero grant only when `ready = .one` and the grant vector has no
  unknown `.x`/`.z` entry, or stay in flight while holding/tainting the grant
  (`taintGrant`).  A `.x` grant can never retire safely. -/
def busStep (N : Nat) (s : BusState N) (i : BusInput N) : BusState N :=
  if s.inFlight then
    if i.ready = .one ∧ grantUnknownB s.grant = false then
      { reqLatch := i.req, grant := zeroGrantX N, inFlight := false, ptr := s.ptr }
    else
      { reqLatch := i.req, grant := taintGrant s.grant i.req, inFlight := true, ptr := s.ptr }
  else
    let sel := busFindGrant N s.ptr i.req
    { reqLatch := i.req
      grant := latchGrant N sel i.req
      inFlight := sel.isSome
      ptr := match sel with
             | some _ => busNextPtr N s.ptr sel
             | none => s.ptr }

/-- The bus-arbitration sequential circuit; the observed output is the
registered grant vector (`out s := s.grant`), compatible with frozen
`xTopObs`. -/
def busCircuit (N : Nat) : SeqCircuit (BusState N) (BusInput N) (XStateW N) where
  init := busInit N
  next := fun s i => busStep N s i
  out := fun s => s.grant

/-- Definitional transport of a bus input into the frozen width input type,
used only to transport the frozen X-free ideal stream specification. -/
def busToSkidInput {N : Nat} (i : BusInput N) : SkidInput4W N :=
  fun j => { inValid := i.req j, inData := i.req j, outReady := i.ready }

/-- Frozen X-free ideal transported along `busToSkidInput`; never a
redefinition of `xFreeStreamSpec`. -/
def busFreeStreamSpec {N : Nat} (j : Fin N) (d : Bool) :
    StreamSpec (BusInput N) (XStateW N) :=
  fun inp t => xFreeStreamSpec j d (fun n => busToSkidInput (inp n)) t

/-- Explicit all-known witness stream for requester `j` (no input `.x` or `.z`
is ever used):
* cycle 0: only requester `j` asserts `.one`, `ready = .one` (idle latch);
* cycle 1: downstream backpressure `ready = .zero`, all requests `.zero`
  (requester `j` withdraws while in flight);
* cycle >= 2: requester `j` drives `.one`, `ready = .one` (known stream that
  cannot retire the tainted grant). -/
def busAbortStream {N : Nat} (j : Fin N) : Nat → BusInput N
  | 0 =>
      { req := fun k => if k = j then .one else .zero
        ready := .one }
  | n + 1 =>
      if n = 0 then
        { req := fun _ => .zero
          ready := .zero }
      else
        { req := fun k => if k = j then .one else .zero
          ready := .one }

/-! ## L1: backpressure holds grant while reqLatch updates (state separation) -/

theorem bus_backpressure_holds_grant (N : Nat)
    (s : BusState N) (i : BusInput N)
    (hmode : s.inFlight = true) (hready : i.ready = .zero)
    (hstable : ∀ j, (s.grant j).reg = .one → i.req j = .one) :
    (busStep N s i).inFlight = true ∧
    (busStep N s i).grant = s.grant ∧
    (busStep N s i).reqLatch = i.req := by
  have hret : ¬ (i.ready = .one ∧ grantUnknownB s.grant = false) := by
    intro h
    have h1 : i.ready = .one := h.1
    rw [hready] at h1
    simp at h1
  refine ⟨?_, ?_, ?_⟩
  · simp [busStep, hmode, hret]
  · simp [busStep, hmode, hret]
    apply funext
    intro j
    cases hreg : (s.grant j).reg with
    | x => unfold taintGrant; rw [hreg]
    | zero => unfold taintGrant; rw [hreg]
    | z => unfold taintGrant; rw [hreg]
    | one =>
        have hr : i.req j = .one := hstable j hreg
        unfold taintGrant
        rw [hreg]
        simp [hr]
  · simp [busStep, hmode, hret]

/-! ## L2: stalled withdrawal taints known grant to .x (new transition leaf) -/

theorem bus_request_withdrawal_taints_inflight (N : Nat)
    (s : BusState N) (i : BusInput N) (j : Fin N)
    (hmode : s.inFlight = true) (hready : i.ready ≠ .one)
    (hgrant : (s.grant j).reg = .one) (hwithdraw : i.req j ≠ .one) :
    ((busStep N s i).grant j).reg = .x := by
  have hret : ¬ (i.ready = .one ∧ grantUnknownB s.grant = false) := by
    intro h; exact hready h.1
  simp [busStep, hmode, hret, taintGrant, hgrant, hwithdraw]

/-! ## L3: internal bus invariant and forall-input multi-cycle X persistence -/

/-- The bus invariant: an `.x` grant cell implies the transaction is still in
flight (so a retired known-zero idle state can never carry `.x`). -/
def stickyInv {N : Nat} (s : BusState N) : Prop :=
  ∀ j : Fin N, (s.grant j).reg = .x → s.inFlight = true

lemma stickyInv_init (N : Nat) : stickyInv (busInit N) := by
  intro j h
  simp [busInit, zeroGrantX] at h

lemma stickyInv_step (N : Nat) (s : BusState N) (i : BusInput N)
    (hinv : stickyInv s) : stickyInv (busStep N s i) := by
  intro j hj
  by_cases hf : s.inFlight = true
  · by_cases hret : (i.ready = .one ∧ grantUnknownB s.grant = false)
    · simp [busStep, hf, hret, zeroGrantX] at hj
    · simp [busStep, hf, hret]
  · have hfalse : s.inFlight = false := by
      cases h : s.inFlight <;> simp_all
    simp [busStep, hfalse] at hj ⊢
    cases hs : busFindGrant N s.ptr i.req with
    | none =>
        rw [hs] at hj
        unfold latchGrant at hj
        simp at hj
    | some j' =>
        rfl

lemma stickyInv_step_x (N : Nat) (s : BusState N) (i : BusInput N) (j : Fin N)
    (hinv : stickyInv s) (hx : (s.grant j).reg = .x) :
    ((busStep N s i).grant j).reg = .x := by
  have hf : s.inFlight = true := hinv j hx
  have hex : ∃ k : Fin N, (s.grant k).reg = .x ∨ (s.grant k).reg = .z := ⟨j, Or.inl hx⟩
  have hb : grantUnknownB s.grant = true := by
    unfold grantUnknownB
    exact decide_eq_true hex
  have hret : ¬ (i.ready = .one ∧ grantUnknownB s.grant = false) := by
    intro h; rw [hb] at h; simp at h
  simp [busStep, hf, hret, taintGrant, hx]

lemma busCircuit_inv (N : Nat) (inp : Nat → BusInput N) (t : Nat) :
    stickyInv ((busCircuit N).run inp t) := by
  apply SeqCircuit.invariant_holds (busCircuit N) stickyInv (stickyInv_init N)
  intro s i hs
  exact stickyInv_step N s i hs

lemma busCircuit_step_x (N : Nat) (inp : Nat → BusInput N) (t : Nat) (j : Fin N)
    (h : (((busCircuit N).eval inp t) j).reg = .x) :
    (((busCircuit N).eval inp (t + 1)) j).reg = .x := by
  have hinv := busCircuit_inv N inp t
  have hx : (((busCircuit N).run inp t).grant j).reg = .x := by
    simpa [SeqCircuit.eval, busCircuit] using h
  have hstep := stickyInv_step_x N ((busCircuit N).run inp t) (inp t) j hinv hx
  simpa [SeqCircuit.eval, SeqCircuit.run, busCircuit] using hstep

/-- **Seed first lemma `bus_x_sticky_persistence`.**  Once grant component `j`
holds `.x` at any cycle of any run of the bus circuit, it still holds `.x`
for every input stream and every `k` cycles later.  Proved via the bus state
invariant (an x-grant is in flight and cannot retire; non-retiring taint
preserves x) over the phase/backpressure/request branches, not by pointwise
frozen `xStepW` re-application. -/
theorem bus_x_sticky_persistence (N : Nat) [NeZero N]
    (inp : Nat → BusInput N) (t k : Nat) (j : Fin N)
    (h : (((busCircuit N).eval inp t) j).reg = .x) :
    (((busCircuit N).eval inp (t + k)) j).reg = .x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
      have hs := busCircuit_step_x N inp (t + k) j ih
      simpa [Nat.add_assoc] using hs

/-! ## All-known witness stream trajectory -/

lemma busStep_inflight (N : Nat) (s : BusState N) (i : BusInput N)
    (hin : s.inFlight = true)
    (hret : ¬ (i.ready = .one ∧ grantUnknownB s.grant = false)) :
    busStep N s i =
      { reqLatch := i.req, grant := taintGrant s.grant i.req,
        inFlight := true, ptr := s.ptr } := by
  simp [busStep, hin, hret]

lemma scanReq_eq_none (N : Nat) (req : Fin N → FourState) (p k : Nat) (hN : 0 < N) :
    scanReq N req p k = none ↔
      ∀ m, m < k → req ⟨(p + m) % N, Nat.mod_lt _ hN⟩ = .zero := by
  induction k generalizing p with
  | zero => simp [scanReq]
  | succ k ih =>
      have hlt : p % N < N := Nat.mod_lt p hN
      rw [scanReq]
      simp only [dif_pos hlt]
      by_cases hz : req ⟨p % N, hlt⟩ = .zero
      · simp only [if_pos hz]
        rw [ih (p + 1)]
        constructor
        · intro H m hm
          cases m with
          | zero => simpa using hz
          | succ m' =>
              have hm' : m' < k := by omega
              have H' := H m' hm'
              have he : p + 1 + m' = p + (m' + 1) := by omega
              rw [he] at H'
              exact H'
        · intro H m hm
          have H' := H (m + 1) (by omega)
          have he : p + 1 + m = p + (m + 1) := by omega
          rw [he]
          exact H'
      · simp only [if_neg hz]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro H
          have h0 := H 0 (Nat.succ_pos k)
          simp [hz] at h0

lemma scanReq_some_spec (N : Nat) (req : Fin N → FourState) (p k : Nat) :
    ∀ {j : Fin N}, scanReq N req p k = some j →
      req j ≠ .zero ∧ ∃ m, m < k ∧ j.val = (p + m) % N := by
  induction k generalizing p with
  | zero =>
      intro j h
      simp [scanReq] at h
  | succ k ih =>
      intro j h
      by_cases hlt : p % N < N
      · rw [scanReq] at h
        simp only [dif_pos hlt] at h
        by_cases hz : req ⟨p % N, hlt⟩ = .zero
        · simp only [if_pos hz] at h
          obtain ⟨hne, m, hm, hmj⟩ := ih (p + 1) h
          refine ⟨hne, m + 1, by omega, ?_⟩
          have he : p + 1 + m = p + (m + 1) := by omega
          rw [hmj, he]
        · simp only [if_neg hz] at h
          have hjeq : (⟨p % N, hlt⟩ : Fin N) = j := by
            injection h
          subst hjeq
          exact ⟨hz, 0, Nat.succ_pos k, by simp⟩
      · rw [scanReq] at h
        simp only [dif_neg hlt] at h
        simp at h

lemma busFindGrant_abort (N : Nat) [NeZero N] (j : Fin N) :
    busFindGrant N 0 (fun k => if k = j then FourState.one else FourState.zero) = some j := by
  set req : Fin N → FourState := fun k => if k = j then .one else .zero
  have hN : 0 < N := Nat.pos_of_neZero N
  cases h : busFindGrant N 0 req with
  | none =>
      exfalso
      have hnone : scanReq N req 0 N = none := by simpa [busFindGrant] using h
      have hall := (scanReq_eq_none N req 0 N hN).mp hnone
      have h0 := hall j.val j.isLt
      have he : (0 + j.val) % N = j.val := by
        simp [Nat.mod_eq_of_lt j.isLt]
      have hreq : req j = .zero := by
        have hfin : (⟨(0 + j.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = j := by
          apply Fin.ext
          simp [Nat.mod_eq_of_lt j.isLt]
        rw [← hfin]
        exact h0
      simp [req] at hreq
  | some k =>
      have hsome : scanReq N req 0 N = some k := by simpa [busFindGrant] using h
      obtain ⟨hne, _⟩ := scanReq_some_spec N req 0 N hsome
      have hkj : k = j := by
        by_cases hk : k = j
        · exact hk
        · exfalso
          apply hne
          simp [req, hk]
      subst hkj
      rfl

lemma busAbortStream_step0_inFlight (N : Nat) [NeZero N] (j : Fin N) :
    (busStep N (busInit N) (busAbortStream j 0)).inFlight = true := by
  have hfg := busFindGrant_abort N j
  simp [busStep, busInit, busAbortStream, hfg, latchGrant]

lemma busAbortStream_step0_grant (N : Nat) [NeZero N] (j : Fin N) :
    ((busStep N (busInit N) (busAbortStream j 0)).grant j).reg = .one := by
  have hfg := busFindGrant_abort N j
  simp [busStep, busInit, busAbortStream, hfg, latchGrant]

lemma busAbortStream_step0_grant_other (N : Nat) [NeZero N] (j k : Fin N) (hk : k ≠ j) :
    (busStep N (busInit N) (busAbortStream j 0)).grant k =
      { reg := .zero, underRst := false, muxX := false } := by
  have hfg := busFindGrant_abort N j
  simp [busStep, busInit, busAbortStream, hfg, latchGrant, hk]

lemma busAbortStream_eval_one (N : Nat) [NeZero N] (j : Fin N) :
    (((busCircuit N).eval (busAbortStream j) 1) j).reg = .one := by
  have h := busAbortStream_step0_grant N j
  simpa [SeqCircuit.eval, SeqCircuit.run, busCircuit] using h

lemma busAbortStream_eval_one_other (N : Nat) [NeZero N] (j k : Fin N) (hk : k ≠ j) :
    (((busCircuit N).eval (busAbortStream j) 1) k).reg = .zero := by
  have h := busAbortStream_step0_grant_other N j k hk
  have h' : (((busCircuit N).eval (busAbortStream j) 1) k) =
      { reg := .zero, underRst := false, muxX := false } := by
    simpa [SeqCircuit.eval, SeqCircuit.run, busCircuit] using h
  simp [h']

lemma busAbortStream_step1_retire_false (N : Nat) [NeZero N] (j : Fin N) :
    ¬ ((busAbortStream j 1).ready = .one ∧
        grantUnknownB (busStep N (busInit N) (busAbortStream j 0)).grant = false) := by
  intro h
  have h1 : (busAbortStream j 1).ready = .one := h.1
  simp [busAbortStream] at h1

lemma busAbortStream_step1_eq (N : Nat) [NeZero N] (j : Fin N) :
    busStep N (busStep N (busInit N) (busAbortStream j 0)) (busAbortStream j 1) =
      { reqLatch := (busAbortStream j 1).req,
        grant := taintGrant (busStep N (busInit N) (busAbortStream j 0)).grant
          (busAbortStream j 1).req,
        inFlight := true,
        ptr := (busStep N (busInit N) (busAbortStream j 0)).ptr } := by
  apply busStep_inflight
  · exact busAbortStream_step0_inFlight N j
  · exact busAbortStream_step1_retire_false N j

lemma busAbortStream_eval_two_eq (N : Nat) [NeZero N] (j : Fin N) :
    (busCircuit N).eval (busAbortStream j) 2 =
      (busStep N (busStep N (busInit N) (busAbortStream j 0))
        (busAbortStream j 1)).grant := by
  rfl

lemma busAbortStream_eval_two (N : Nat) [NeZero N] (j : Fin N) :
    (((busCircuit N).eval (busAbortStream j) 2) j).reg = .x := by
  have hg := busAbortStream_step0_grant N j
  have hreq : (busAbortStream j 1).req j = .zero := by simp [busAbortStream]
  rw [busAbortStream_eval_two_eq, busAbortStream_step1_eq]
  simp [taintGrant, hg, hreq]

lemma busAbortStream_eval_two_other (N : Nat) [NeZero N] (j k : Fin N) (hk : k ≠ j) :
    ((busCircuit N).eval (busAbortStream j) 2) k =
      { reg := .zero, underRst := false, muxX := false } := by
  have hg := busAbortStream_step0_grant_other N j k hk
  rw [busAbortStream_eval_two_eq]
  rw [busAbortStream_step1_eq]
  simp [taintGrant, hg]

lemma busAbortStream_run_two_inFlight (N : Nat) [NeZero N] (j : Fin N) :
    ((busCircuit N).run (busAbortStream j) 2).inFlight = true := by
  have hr : (busCircuit N).run (busAbortStream j) 2 =
      busStep N (busStep N (busInit N) (busAbortStream j 0)) (busAbortStream j 1) := rfl
  rw [hr, busAbortStream_step1_eq]

lemma busAbortStream_run_two_reqLatch (N : Nat) [NeZero N] (j k : Fin N) :
    ((busCircuit N).run (busAbortStream j) 2).reqLatch k = .zero := by
  have hr : (busCircuit N).run (busAbortStream j) 2 =
      busStep N (busStep N (busInit N) (busAbortStream j 0)) (busAbortStream j 1) := rfl
  rw [hr, busAbortStream_step1_eq]
  simp [busAbortStream]

/-! ## L5: all-known witness stream persistence to evaluation cycle -/

theorem busAbortStream_x_at_eval (N : Nat) [NeZero N] (j : Fin N) (l : Nat) :
    (((busCircuit N).eval (busAbortStream j) (2 + l)) j).reg = .x := by
  have h2 := busAbortStream_eval_two N j
  have h := bus_x_sticky_persistence N (busAbortStream j) 2 l j h2
  simpa using h

/-! ## L4: unbounded persistence contrast -/

theorem bus_x_unbounded_persistence (N : Nat) [NeZero N] (j : Fin N) (B : Nat) :
    ∃ (inp : Nat → BusInput N) (k : Nat), B < k ∧
      (((busCircuit N).eval inp (2 + k)) j).reg = .x := by
  refine ⟨busAbortStream j, B + 1, Nat.lt_succ_self B, ?_⟩
  exact busAbortStream_x_at_eval N j (B + 1)

/-! ## L6: ideal-spec companion and definitional-transport lemma -/

theorem busAbortStream_spec_zero (N : Nat) (j : Fin N) :
    xTopObs j (busFreeStreamSpec j false (busAbortStream j) 2) = 0 := by
  simp [busFreeStreamSpec, xFreeStreamSpec, xTopObs, xDet, busToSkidInput, busAbortStream]

/-- `busFreeStreamSpec` is the definitional transport of frozen
`xFreeStreamSpec` along `busToSkidInput` (never a redefinition). -/
theorem busFreeStreamSpec_apply (N : Nat) (j : Fin N) (d : Bool)
    (inp : Nat → BusInput N) (t : Nat) :
    busFreeStreamSpec j d inp t =
      xFreeStreamSpec j d (fun n => busToSkidInput (inp n)) t := by
  rfl

/-! ## L7: N = 2 vacuity / non-vacuity witness -/

theorem bus_x_nonvacuous :
    ∃ inp : Nat → BusInput 2,
      (((busCircuit 2).eval inp 1) 0).reg = .one ∧
      (((busCircuit 2).eval inp 2) 0).reg = .x ∧
      (((busCircuit 2).eval inp 2) 1).reg = .zero ∧
      ((busCircuit 2).run inp 2).inFlight = true ∧
      ((busCircuit 2).run inp 2).reqLatch 0 = .zero ∧
      xTopObs 0 (busFreeStreamSpec 0 false inp 2) = 0 ∧
      xTopObs 0 ((busCircuit 2).eval inp 2) = 1 ∧
      xTopObs 1 ((busCircuit 2).eval inp 2) = 0 := by
  refine ⟨busAbortStream (0 : Fin 2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact busAbortStream_eval_one 2 0
  · exact busAbortStream_eval_two 2 0
  · rw [busAbortStream_eval_two_other 2 0 1 (by decide)]
  · exact busAbortStream_run_two_inFlight 2 0
  · exact busAbortStream_run_two_reqLatch 2 0 0
  · exact busAbortStream_spec_zero 2 0
  · exact xTopObs_reg_x_eq_one 0 _ (busAbortStream_eval_two 2 0)
  · simp [xTopObs, xDet, busAbortStream_eval_two_other 2 0 1 (by decide)]

/-! ## L8: headline latency obstruction -/

theorem busArbiter_blocks_latencyRefines (N : Nat) [NeZero N]
    (j : Fin N) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs j) ε l (busCircuit N)
      (busFreeStreamSpec j false) := by
  intro h
  have hcirc : xTopObs j ((busCircuit N).eval (busAbortStream j) (2 + l)) = 1 :=
    xTopObs_reg_x_eq_one j _ (busAbortStream_x_at_eval N j l)
  have hspec : xTopObs j (busFreeStreamSpec j false (busAbortStream j) 2) = 0 :=
    busAbortStream_spec_zero N j
  have hle := h (busAbortStream j) 2
  rw [hcirc, hspec] at hle
  norm_num at hle
  linarith

end SilicaMine.Spec

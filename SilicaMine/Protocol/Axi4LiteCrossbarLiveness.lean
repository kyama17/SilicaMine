import SilicaMine.Protocol.Axi4LiteCrossbar

/-!
# Parametric AXI4-Lite crossbar liveness: fair-slave eventual response and persistent service

Additive artifact-library extension (issue #147) over the frozen
`SilicaMine.Protocol.Axi4LiteCrossbar` (#126) transaction-level single-slave
crossbar model.  This module imports only the frozen crossbar module (which
transitively imports `RoundRobinArbiter` for `findGrant`/`scanFrom`) and edits
no frozen definition or generated file.

The liveness development is two-phased:

* `XbarFairSlave N inp` is the explicit fair-slave environment assumption: every
  busy cycle has some later cycle (no fixed bound) where `slaveResp` is true.
  `xbar_busy_eventually_response` turns it into eventual response of a busy
  transaction.
* `XbarPersistentReq inp i t0` is the persistent-request assumption from
  arbitrary start time `t0` onward.  Under both fairness and a persistent
  in-range master, `xbar_persistent_eventually_served` shows that master
  eventually receives `mresp` at some `t ≥ t0`.  If the crossbar is idle at
  `t0`, the Phase 2 idle-grant induction starts there; if a transaction is
  already busy at `t0`, it first completes by the busy first-response lemma
  (which uses frozen `xbar_resp_is_completed_owner`), reaching an idle state
  after `t0`.  Each busy transaction completes by Phase 1 (a direct
  `xbarStep` induction over busy cycles driven by the fair-slave assumption;
  no fixed cycle bound), and each idle grant advances the round-robin pointer
  past the granted requester, decreasing the cyclic distance to `i`; the
  round-robin scan specification bounds this by finitely many transactions.

Concrete `N = 2` witness streams show non-vacuity (alternating `slaveResp` is
fair and serves both masters) and necessity of fairness (constant false
`slaveResp` is not fair and never returns a response to master 0).

`0 < N` is essential for the non-vacuous persistent service theorem.  No fixed
cycle bound is claimed: the slave's response delay is arbitrary finite under
fairness.  Non-claims: full AXI4 bursts/IDs/outstanding ordering/interleaving,
write/read response ordering, address/data channels, multi-slave interconnect,
response data/error codes, handshake/backpressure/fairness scheduling, RTL or
Yosys netlist linkage, synthesis/simulation, physical timing, full
`SeqCircuit`/`Tick`/four-state modeling, mathematical novelty, and any external
publication or artifact metadata change.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol.Axi4LiteCrossbarLiveness

open SilicaMine.Protocol
open SilicaMine.Protocol.Axi4LiteCrossbar

/-- Fair-slave environment assumption: every busy state has some later cycle
(with no claim of a fixed bound) where the slave asserts `slaveResp`. -/
def XbarFairSlave (N : Nat) (inp : Nat → XbarInput) : Prop :=
  ∀ t, (xbarRun N inp t).busy = true →
    ∃ u, t ≤ u ∧ (inp u).slaveResp = true

/-- A master `i` keeps its request asserted from start time `t0` onward. -/
def XbarPersistentReq (inp : Nat → XbarInput) (i : Nat) (t0 : Nat) : Prop :=
  ∀ t, t0 ≤ t → (inp t).req i = true

/-- Concrete fair-slave witness stream for N = 2: all masters request every
cycle and slaveResp alternates (asserted on odd cycles while busy). -/
def xbarFairWitnessInput (t : Nat) : XbarInput :=
  { req := fun _ => true, slaveResp := decide (t % 2 = 1) }

/-- Concrete unfair-slave witness stream: all masters request forever and
slaveResp is always false. -/
def xbarUnfairInput : Nat → XbarInput :=
  fun _ => { req := fun _ => true, slaveResp := false }

/-! ## Helper arithmetic lemmas -/

/-- Cyclic offset from pointer `p` to master `i`, shifted back by `p`, recovers
`i` modulo `N`. -/
private theorem xbar_mod_offset (N p i : Nat) (hp : p < N) (hi : i < N)
    (_hN : 0 < N) :
    (p + (i + N - p) % N) % N = i := by
  by_cases h : p ≤ i
  · have hrew : i + N - p = N + (i - p) := by omega
    have hlt : i - p < N := by omega
    have hNd : (N + (i - p)) % N = i - p := by
      rw [Nat.add_comm N (i - p), Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have hpadd : p + (i - p) = i := by omega
    rw [hrew, hNd, hpadd, Nat.mod_eq_of_lt hi]
  · have hlt1 : i + N - p < N := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    have hadd : p + (i + N - p) = i + N := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Modular subtraction uniqueness: from `(q + b) % N = i` with `q, b, i < N`,
the cyclic offset from `q` to `i` is exactly `b`. -/
private theorem xbar_mod_sub_eq (N q b i : Nat) (_hN : 0 < N) (hq : q < N)
    (hb : b < N) (_hi : i < N) (h : (q + b) % N = i) :
    (i + N - q) % N = b := by
  by_cases hlt : q + b < N
  · have heq : q + b = i := by
      rw [Nat.mod_eq_of_lt hlt] at h
      exact h
    have hrew : i + N - q = b + N := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have hge : N ≤ q + b := by omega
    have hsub : (q + b) % N = (q + b - N) % N :=
      Nat.mod_eq_sub_mod hge
    have hlt2 : q + b - N < N := by omega
    have heq : q + b - N = i := by
      rw [Nat.mod_eq_of_lt hlt2] at hsub
      rw [hsub] at h
      exact h
    have hrew : i + N - q = b := by omega
    rw [hrew, Nat.mod_eq_of_lt hb]

/-! ## Phase 1: eventual response of a busy transaction -/

/-- Induction core for eventual response: while the crossbar stays busy with
`slaveResp` false, it remains busy and a future `slaveResp` produces a response
on the following cycle. -/
private theorem xbar_busy_aux (N : Nat) (inp : Nat → XbarInput) :
    ∀ k t, (xbarRun N inp t).busy = true →
      (∃ u, t ≤ u ∧ u ≤ t + k ∧ (inp u).slaveResp = true) →
      ∃ v, t ≤ v ∧ (xbarRun N inp v).resp = true := by
  intro k
  induction k with
  | zero =>
      intro t hbusy hex
      obtain ⟨u, htu, hule, hsr⟩ := hex
      have hut : u = t := by omega
      rw [hut] at hsr
      refine ⟨t + 1, by omega, ?_⟩
      change (xbarStep N (xbarRun N inp t) (inp t)).resp = true
      simp [xbarStep, hbusy, hsr]
  | succ k ih =>
      intro t hbusy hex
      by_cases hsr_t : (inp t).slaveResp = true
      · refine ⟨t + 1, by omega, ?_⟩
        change (xbarStep N (xbarRun N inp t) (inp t)).resp = true
        simp [xbarStep, hbusy, hsr_t]
      · have hsr_f : (inp t).slaveResp = false := Bool.eq_false_iff.mpr hsr_t
        have hbusy' : (xbarRun N inp (t + 1)).busy = true := by
          change (xbarStep N (xbarRun N inp t) (inp t)).busy = true
          simp [xbarStep, hbusy, hsr_f]
        obtain ⟨u, htu, hule, hsr⟩ := hex
        have hutu : t < u := by
          rcases Nat.lt_or_eq_of_le htu with h | h
          · exact h
          · subst h
            rw [hsr_f] at hsr
            exact Bool.noConfusion hsr
        obtain ⟨v, htv, hresp⟩ :=
          ih (t + 1) hbusy' ⟨u, by omega, by omega, hsr⟩
        exact ⟨v, by omega, hresp⟩

/-- Phase 1 liveness: every busy transaction eventually presents a response
under the fair-slave assumption.  No fixed cycle bound is claimed. -/
theorem xbar_busy_eventually_response (N : Nat) (inp : Nat → XbarInput)
    (hfair : XbarFairSlave N inp) (t : Nat)
    (hbusy : (xbarRun N inp t).busy = true) :
    ∃ v, t ≤ v ∧ (xbarRun N inp v).resp = true := by
  obtain ⟨u, htu, hsr⟩ := hfair t hbusy
  exact xbar_busy_aux N inp (u - t) t hbusy
    ⟨u, htu, by omega, hsr⟩

/-! ## First response of a busy transaction

For a busy state at `s` under a fair slave, the first future response cycle
preserves the pointer, the locked owner and routes the response to that owner.
-/

private theorem xbar_owner_step_invariant (N : Nat) (inp : Nat → XbarInput)
    (s k : Nat)
    (hbusy : (xbarRun N inp s).busy = true)
    (hnorsp : ∀ u, u < k → (inp (s + u)).slaveResp = false) :
    (xbarRun N inp (s + k)).busy = true ∧
      (xbarRun N inp (s + k)).ptr = (xbarRun N inp s).ptr ∧
      (xbarRun N inp (s + k)).owner = (xbarRun N inp s).owner := by
  induction k with
  | zero => exact ⟨hbusy, rfl, rfl⟩
  | succ k ih =>
      have hprev := ih (fun u hu => hnorsp u (by omega))
      have hsr : (inp (s + k)).slaveResp = false := hnorsp k (by omega)
      have hrun : xbarRun N inp (s + (k + 1)) =
          xbarStep N (xbarRun N inp (s + k)) (inp (s + k)) := by
        rw [Nat.add_succ]; rfl
      rw [hrun]
      simp [xbarStep, hprev.1, hsr, hprev.2.1, hprev.2.2]

/-- First future response from a busy state, by strong induction on a
response time: at the first response `w > s` the bus is idle, the response is
routed to the locked owner, and pointer/owner are preserved from `s`. -/
private theorem xbar_busy_first_resp_aux (N : Nat) (hN : 0 < N)
    (inp : Nat → XbarInput) (s : Nat)
    (hbusy : (xbarRun N inp s).busy = true) :
    ∀ w, s ≤ w → (xbarRun N inp w).resp = true →
      ∃ w', s < w' ∧ (xbarRun N inp w').resp = true ∧
        (xbarRun N inp w').busy = false ∧
        (xbarRun N inp w').ptr = (xbarRun N inp s).ptr ∧
        (xbarRun N inp w').respOwner = (xbarRun N inp s).owner := by
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hsw hrespw
      by_cases hws : w = s
      · rw [hws] at hrespw
        have hinv := xbar_run_inv hN inp s
        have hnb := hinv.2.2.2 hrespw
        rw [hbusy] at hnb
        exact Bool.noConfusion hnb
      · have hsw' : s < w := by omega
        by_cases hearly : ∃ w', s ≤ w' ∧ w' < w ∧
            (xbarRun N inp w').resp = true
        · obtain ⟨w', hswp, hltp, hrespp⟩ := hearly
          exact ih w' hltp hswp hrespp
        · have hnoResp : ∀ r, s ≤ r → r < w →
              (xbarRun N inp r).resp = false := by
            intro r hsr hrw
            cases h : (xbarRun N inp r).resp with
            | false => rfl
            | true => exact False.elim (hearly ⟨r, hsr, hrw, h⟩)
          have hlockState : ∀ k, s + k ≤ w - 1 →
              (xbarRun N inp (s + k)).busy = true ∧
                (xbarRun N inp (s + k)).ptr = (xbarRun N inp s).ptr ∧
                (xbarRun N inp (s + k)).owner = (xbarRun N inp s).owner := by
            intro k
            induction k with
            | zero => intro _; exact ⟨hbusy, rfl, rfl⟩
            | succ k ihk =>
                intro hle
                have hprev := ihk (by omega)
                have hresp_f : (xbarRun N inp (s + k + 1)).resp = false :=
                  hnoResp (s + k + 1) (by omega) (by omega)
                have hrun : xbarRun N inp (s + k + 1) =
                    xbarStep N (xbarRun N inp (s + k)) (inp (s + k)) := by
                  rw [Nat.add_succ]; rfl
                cases hsr : (inp (s + k)).slaveResp with
                | false =>
                    rw [show s + (k + 1) = s + k + 1 by omega, hrun]
                    simp [xbarStep, hprev.1, hsr, hprev.2.1, hprev.2.2]
                | true =>
                    exfalso
                    rw [hrun] at hresp_f
                    simp [xbarStep, hprev.1, hsr] at hresp_f
          have hlock := hlockState (w - 1 - s) (by omega)
          have hsum : s + (w - 1 - s) = w - 1 := by omega
          rw [hsum] at hlock
          have hcomp := xbar_resp_is_completed_owner (N := N) hN inp (w - 1)
            (by rw [show w - 1 + 1 = w by omega]; exact hrespw)
          have hbusyw : (xbarRun N inp w).busy = false := by
            have hb := hcomp.2.2.2.2
            rwa [show w - 1 + 1 = w by omega] at hb
          have hptrw : (xbarRun N inp w).ptr = (xbarRun N inp s).ptr := by
            have hrun : xbarRun N inp w =
                xbarStep N (xbarRun N inp (w - 1)) (inp (w - 1)) := by
              rw [show w = (w - 1) + 1 by omega]
              rfl
            rw [hrun]
            have hb := hlock.1
            cases hsr : (inp (w - 1)).slaveResp <;>
              simp [xbarStep, hb, hsr, hlock.2.1]
          have hownerw : (xbarRun N inp w).respOwner =
              (xbarRun N inp s).owner := by
            have ho := hcomp.2.2.1
            rw [show w - 1 + 1 = w by omega] at ho
            exact ho.trans hlock.2.2
          exact ⟨w, hsw', hrespw, hbusyw, hptrw, hownerw⟩

private theorem xbar_busy_first_resp (N : Nat) (hN : 0 < N)
    (inp : Nat → XbarInput) (hfair : XbarFairSlave N inp) (s : Nat)
    (hbusy : (xbarRun N inp s).busy = true) :
    ∃ w, s < w ∧ (xbarRun N inp w).resp = true ∧
      (xbarRun N inp w).busy = false ∧
      (xbarRun N inp w).ptr = (xbarRun N inp s).ptr ∧
      (xbarRun N inp w).respOwner = (xbarRun N inp s).owner := by
  obtain ⟨w0, hsle, hresp0⟩ :=
    xbar_busy_eventually_response N inp hfair s hbusy
  exact xbar_busy_first_resp_aux N hN inp s hbusy w0 hsle hresp0

/-- Eventual service of a currently locked busy transaction's owner. -/
private theorem xbar_busy_owner_eventually_served (N : Nat) (hN : 0 < N)
    (inp : Nat → XbarInput) (hfair : XbarFairSlave N inp) (t i : Nat)
    (hbusy : (xbarRun N inp t).busy = true)
    (howner : (xbarRun N inp t).owner = i) :
    ∃ v, t ≤ v ∧ (xbarOut (xbarRun N inp v)).mresp i = true := by
  obtain ⟨w, htw, hresp, _hbusy, _hptr, hownw⟩ :=
    xbar_busy_first_resp N hN inp hfair t hbusy
  refine ⟨w, by omega, ?_⟩
  have hown : (xbarRun N inp w).respOwner = i := by
    rw [hownw, howner]
  simp [xbarOut, hresp, hown]

/-! ## Phase 2: persistent-request eventual service -/

/-- Progress from an idle state at time `t` with cyclic distance `D` from the
pointer to master `i`. -/
private theorem xbar_eventually_served_idle_aux
    (N : Nat) (hN : 0 < N) (inp : Nat → XbarInput) (i : Nat) (hi : i < N)
    (t0 : Nat) (hreq : XbarPersistentReq inp i t0) (hfair : XbarFairSlave N inp) :
    ∀ D t, t0 ≤ t → (xbarRun N inp t).busy = false →
      D = (i + N - (xbarRun N inp t).ptr) % N →
      ∃ v, t ≤ v ∧ (xbarOut (xbarRun N inp v)).mresp i = true := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
      intro t ht0 hidle hD
      have hp : (xbarRun N inp t).ptr < N :=
        (xbar_run_inv hN inp t).1
      have hreqex : ∃ k, k < N ∧ (inp t).req k = true :=
        ⟨i, hi, hreq t ht0⟩
      obtain ⟨j, hfg, hjlt, hbusyStep, hownerStep, hreqj, hownerReq,
        hptrStep, hrespStep, hrespOwnerStep⟩ :=
        xbar_idle_grant_spec (N := N) hN (s := xbarRun N inp t) (inp := inp t)
          hidle hp hreqex
      -- At `t + 1` the granted transaction is busy with owner `j`, and its
      -- pointer is `(j + 1) % N`.
      have hrunStep : xbarRun N inp (t + 1) =
          xbarStep N (xbarRun N inp t) (inp t) := rfl
      have hrunBusy : (xbarRun N inp (t + 1)).busy = true := by
        rw [hrunStep]; exact hbusyStep
      have hrunOwner : (xbarRun N inp (t + 1)).owner = j := by
        rw [hrunStep]; exact hownerStep
      have hrunPtr : (xbarRun N inp (t + 1)).ptr = (j + 1) % N := by
        rw [hrunStep]; exact hptrStep
      by_cases hji : j = i
      · have hownerI : (xbarRun N inp (t + 1)).owner = i := by
          rw [hrunOwner, hji]
        obtain ⟨v, htv, hmresp⟩ :=
          xbar_busy_owner_eventually_served N hN inp hfair (t + 1) i
            hrunBusy hownerI
        exact ⟨v, by omega, hmresp⟩
      · -- Locate `j` in the cyclic scan relative to the pointer and `i`.
        have hscan : scanFrom N (inp t).req (xbarRun N inp t).ptr N = some j := by
          simpa [findGrant] using hfg
        let p := (xbarRun N inp t).ptr
        have hpD : D < N := by
          rw [hD]
          exact Nat.mod_lt _ hN
        have hreqD : (inp t).req ((p + D) % N) = true := by
          have hoff : (p + D) % N = i := by
            rw [hD]
            exact xbar_mod_offset N p i hp hi hN
          rw [hoff]
          exact hreq t ht0
        obtain ⟨k, hkD, hjk⟩ :=
          scanFrom_first_le (n := N) (req := (inp t).req) p N hscan hpD hreqD
        have hkne : k ≠ D := by
          intro hk
          apply hji
          rw [hjk, hk]
          rw [hD]
          exact xbar_mod_offset N p i hp hi hN
        have hklt : k < D := Nat.lt_of_le_of_ne hkD hkne
        -- Complete the transaction granted at `t`: this reaches an idle state
        -- while preserving the updated pointer `(j + 1) % N`.
        obtain ⟨w, htw, _hrespw, hbusyw, hptrw, _hownw⟩ :=
          xbar_busy_first_resp N hN inp hfair (t + 1) hrunBusy
        have hwPtr : (xbarRun N inp w).ptr = (j + 1) % N := by
          rw [hptrw, hrunPtr]
        -- The cyclic distance to `i` strictly decreases.
        let D' := (i + N - (xbarRun N inp w).ptr) % N
        have hD'eq : D' = D - k - 1 := by
          let q := (((p + k) % N + 1) % N)
          have hq : q = (xbarRun N inp w).ptr := by
            rw [hwPtr, hjk]
          have hstepmod : (q + (D - k - 1)) % N = i := by
            have hs := step_mod_eq N p k D hklt
            have hpi : (p + D) % N = i := by
              rw [hD]
              exact xbar_mod_offset N p i hp hi hN
            rw [hpi] at hs
            exact hs
          have hqlt : q < N := Nat.mod_lt _ hN
          have hblt : D - k - 1 < N := by omega
          have hsub :=
            xbar_mod_sub_eq N q (D - k - 1) i hN hqlt hblt hi hstepmod
          have hqeq : q = (xbarRun N inp w).ptr := hq
          show (i + N - (xbarRun N inp w).ptr) % N = D - k - 1
          rw [← hqeq]
          exact hsub
        have hD'lt : D' < D := by
          rw [hD'eq]
          omega
        obtain ⟨v, hwv, hmresp⟩ :=
          ih D' hD'lt w (by omega) hbusyw rfl
        exact ⟨v, by omega, hmresp⟩

/-- Headline: for arbitrary `N > 0`, an in-range master that persistently
requests from arbitrary start time `t0` onward under a fair slave eventually
receives `mresp` at some cycle `t ≥ t0`. -/
theorem xbar_persistent_eventually_served (N : Nat) (hN : 0 < N)
    (inp : Nat → XbarInput) (i : Nat) (hi : i < N) (t0 : Nat)
    (hreq : XbarPersistentReq inp i t0) (hfair : XbarFairSlave N inp) :
    ∃ t, t0 ≤ t ∧ (xbarOut (xbarRun N inp t)).mresp i = true := by
  cases hbusy : (xbarRun N inp t0).busy with
  | false =>
      obtain ⟨v, htv, hmresp⟩ :=
        xbar_eventually_served_idle_aux N hN inp i hi t0 hreq hfair
          ((i + N - (xbarRun N inp t0).ptr) % N) t0 (Nat.le_refl t0)
          hbusy rfl
      exact ⟨v, htv, hmresp⟩
  | true =>
      -- A transaction already busy at `t0` completes first, reaching an idle
      -- state at `w > t0` while preserving the pointer; then the idle-grant
      -- induction applies from `w` onward.
      obtain ⟨w, htw, _hrespw, hbusyw, _hptrw, _hownw⟩ :=
        xbar_busy_first_resp N hN inp hfair t0 hbusy
      obtain ⟨v, hwv, hmresp⟩ :=
        xbar_eventually_served_idle_aux N hN inp i hi t0 hreq hfair
          ((i + N - (xbarRun N inp w).ptr) % N) w (by omega) hbusyw rfl
      exact ⟨v, by omega, hmresp⟩

/-! ## Concrete N = 2 witnesses -/

/-- Non-vacuity: the concrete alternating `N = 2` stream satisfies fairness. -/
theorem xbar_fair_witness_is_fair :
    XbarFairSlave 2 xbarFairWitnessInput := by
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

/-- Concrete `N = 2` witness: both persistent masters are eventually served. -/
theorem xbar_fair_witness_serves_both :
    (∃ t, (xbarOut (xbarRun 2 xbarFairWitnessInput t)).mresp 0 = true) ∧
      (∃ t, (xbarOut (xbarRun 2 xbarFairWitnessInput t)).mresp 1 = true) := by
  constructor
  · obtain ⟨t, _ht, hresp⟩ :=
      xbar_persistent_eventually_served 2 (by decide) xbarFairWitnessInput
        0 (by decide) 0 (by intro u _; rfl) xbar_fair_witness_is_fair
    exact ⟨t, hresp⟩
  · obtain ⟨t, _ht, hresp⟩ :=
      xbar_persistent_eventually_served 2 (by decide) xbarFairWitnessInput
        1 (by decide) 0 (by intro u _; rfl) xbar_fair_witness_is_fair
    exact ⟨t, hresp⟩

/-- Necessity: the constant false `slaveResp` stream is not fair (it is busy at
cycle 1 and has no future response). -/
theorem xbar_unfair_not_fair :
    ¬ XbarFairSlave 2 xbarUnfairInput := by
  intro hfair
  have hbusy1 : (xbarRun 2 xbarUnfairInput 1).busy = true := by decide
  obtain ⟨u, _hu, hsr⟩ := hfair 1 hbusy1
  simp [xbarUnfairInput] at hsr

/-- A step with `slaveResp = false` never asserts `resp`, from any state. -/
private theorem xbar_step_resp_false_of_slaveResp_false (N : Nat) (s : XbarState)
    (inp : XbarInput) (h : inp.slaveResp = false) :
    (xbarStep N s inp).resp = false := by
  cases hb : s.busy with
  | true => simp [xbarStep, hb, h]
  | false =>
      cases hfg : findGrant N s.ptr inp.req <;>
        simp [xbarStep, hb, hfg]

/-- Under the constant false `slaveResp` stream, `resp` is always false. -/
private theorem xbar_unfair_resp_false :
    ∀ t, (xbarRun 2 xbarUnfairInput t).resp = false := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
      show (xbarStep 2 (xbarRun 2 xbarUnfairInput t) (xbarUnfairInput t)).resp = false
      exact xbar_step_resp_false_of_slaveResp_false 2
        (xbarRun 2 xbarUnfairInput t) (xbarUnfairInput t) rfl

/-- Unfair counterexample: constant `slaveResp = false` never returns a
response to master 0. -/
theorem xbar_unfair_slave_no_mresp0 :
    ∀ t, (xbarOut (xbarRun 2 xbarUnfairInput t)).mresp 0 = false := by
  intro t
  simp [xbarOut, xbar_unfair_resp_false t]

end SilicaMine.Protocol.Axi4LiteCrossbarLiveness

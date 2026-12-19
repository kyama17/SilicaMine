/-!
# Asynchronous four-phase bundled-data handshake event-trace model (issue #125)

Additive, pure-prelude Boolean atomic-event model of a clock-free four-phase
bundled-data request/acknowledge link.  State carries the handshake wires
`req`/`ack`, the sender's bundled payload `data`, and the receiver's captured
copy `rxData`.  Events are `setData`, `raiseReq`, `capture`, `lowerReq`,
`lowerAck`, with definite guards; `HsTrace` is a finite list of arbitrarily
interleaved events and `HsActiveTrace` denotes traces whose step sources stay
in flight (`req = true ∨ ack = true`).

Scope is **safety-only / finite-trace**: fairness, liveness, progress,
termination and deadlock-freedom are explicit non-claims.  The module imports
only the Lean prelude and uses the unique declaration prefix `Hs*`/`hs_*`.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake

/-- State of a 4-phase asynchronous request/acknowledge link with bundled data.
`data` is the sender's bundled payload; `rxData` is the receiver's captured
copy; `req` and `ack` are the handshake wires. -/
structure HsState where
  req : Bool
  ack : Bool
  data : Bool
  rxData : Bool
  deriving Repr, DecidableEq

/-- Atomic events of the asynchronous link (arbitrary interleaving). -/
inductive HsEvent where
  | setData (b : Bool)
  | raiseReq
  | capture
  | lowerReq
  | lowerAck
  deriving Repr, DecidableEq

/-- Enabled guarded asynchronous transitions.  `setData` is enabled only in
the quiescent phase (`req = false ∧ ack = false`), enforcing bundled-data
stability while a request is in flight; `capture` is enabled only on a pending
request; `lowerReq` requires both wires high and `lowerAck` requires only
`ack` high. -/
inductive HsStep : HsState → HsEvent → HsState → Prop
  | setData {s : HsState} {b : Bool} (hreq : s.req = false) (hack : s.ack = false) :
      HsStep s (HsEvent.setData b) { s with data := b }
  | raiseReq {s : HsState} (hreq : s.req = false) (hack : s.ack = false) :
      HsStep s HsEvent.raiseReq { s with req := true }
  | capture {s : HsState} (hreq : s.req = true) (hack : s.ack = false) :
      HsStep s HsEvent.capture { s with ack := true, rxData := s.data }
  | lowerReq {s : HsState} (hreq : s.req = true) (hack : s.ack = true) :
      HsStep s HsEvent.lowerReq { s with req := false }
  | lowerAck {s : HsState} (hreq : s.req = false) (hack : s.ack = true) :
      HsStep s HsEvent.lowerAck { s with ack := false }

/-- Finite asynchronous traces (arbitrary interleavings). -/
inductive HsTrace : HsState → List HsEvent → HsState → Prop
  | nil (s : HsState) : HsTrace s [] s
  | cons {s s' s'' : HsState} {e : HsEvent} {es : List HsEvent} :
      HsStep s e s' → HsTrace s' es s'' → HsTrace s (e :: es) s''

/-- Initial quiescent state. -/
def hsInit : HsState :=
  { req := false, ack := false, data := false, rxData := false }

/-- Safety invariant: once a response is acknowledged, the receiver's captured
payload equals the sender's bundled payload. -/
def HsInv (s : HsState) : Prop :=
  s.ack = true → s.rxData = s.data

/-- Four-phase control phase number: `0` quiescent `(false,false)`, `1` request
pending `(true,false)`, `2` acknowledged `(true,true)`, `3` acknowledge-pending
lowering `(false,true)`. -/
def HsPhase (s : HsState) : Nat :=
  if s.req = true then
    (if s.ack = true then 2 else 1)
  else
    (if s.ack = true then 3 else 0)

/-- Phase-to-phase event correspondence: `setData` stays in phase 0,
`raiseReq` advances 0→1, `capture` advances 1→2, `lowerReq` advances 2→3, and
`lowerAck` returns 3→0. -/
def HsPhaseStep (e : HsEvent) (p q : Nat) : Prop :=
  match e with
  | HsEvent.setData _ => p = 0 ∧ q = 0
  | HsEvent.raiseReq => p = 0 ∧ q = 1
  | HsEvent.capture => p = 1 ∧ q = 2
  | HsEvent.lowerReq => p = 2 ∧ q = 3
  | HsEvent.lowerAck => p = 3 ∧ q = 0

/-- Traces every step of which is taken while the transaction is in flight
(`req = true ∨ ack = true` at each step source). -/
inductive HsActiveTrace : HsState → List HsEvent → HsState → Prop
  | nil (s : HsState) : HsActiveTrace s [] s
  | cons {s s' s'' : HsState} {e : HsEvent} {es : List HsEvent} :
      HsStep s e s' → (s.req = true ∨ s.ack = true) →
      HsActiveTrace s' es s'' → HsActiveTrace s (e :: es) s''

/-- Weakened transition relation used to state `setData` guard necessity:
identical to `HsStep` except that the `setData` constructor carries no
`req = false ∧ ack = false` guard. -/
inductive HsWeakStep : HsState → HsEvent → HsState → Prop
  | setData {s : HsState} {b : Bool} :
      HsWeakStep s (HsEvent.setData b) { s with data := b }
  | raiseReq {s : HsState} (hreq : s.req = false) (hack : s.ack = false) :
      HsWeakStep s HsEvent.raiseReq { s with req := true }
  | capture {s : HsState} (hreq : s.req = true) (hack : s.ack = false) :
      HsWeakStep s HsEvent.capture { s with ack := true, rxData := s.data }
  | lowerReq {s : HsState} (hreq : s.req = true) (hack : s.ack = true) :
      HsWeakStep s HsEvent.lowerReq { s with req := false }
  | lowerAck {s : HsState} (hreq : s.req = false) (hack : s.ack = true) :
      HsWeakStep s HsEvent.lowerAck { s with ack := false }

/-- Finite traces of the weakened transition relation. -/
inductive HsWeakTrace : HsState → List HsEvent → HsState → Prop
  | nil (s : HsState) : HsWeakTrace s [] s
  | cons {s s' s'' : HsState} {e : HsEvent} {es : List HsEvent} :
      HsWeakStep s e s' → HsWeakTrace s' es s'' → HsWeakTrace s (e :: es) s''

/-! ## Supporting theorems -/

/-- One-step preservation of bundled-data capture safety. -/
theorem hs_step_inv {s s' : HsState} {e : HsEvent}
    (hs : HsInv s) (hstep : HsStep s e s') : HsInv s' := by
  cases hstep with
  | setData hreq hack =>
      intro h
      simp [hack] at h
  | raiseReq hreq hack =>
      intro h
      simp [hack] at h
  | capture hreq hack =>
      intro _
      rfl
  | lowerReq hreq hack =>
      intro h
      exact hs h
  | lowerAck hreq hack =>
      intro h
      simp at h

/-- `HsInv` is preserved along every trace from an invariant-satisfying source. -/
theorem hs_trace_inv {s s' : HsState} {es : List HsEvent}
    (h : HsTrace s es s') : HsInv s → HsInv s' := by
  induction h with
  | nil s =>
      intro hs
      exact hs
  | cons step rest ih =>
      intro hs
      exact ih (hs_step_inv hs step)

/-- Initial state satisfies the safety invariant. -/
theorem hs_init_inv : HsInv hsInit := by
  intro h
  simp [hsInit] at h

/-- Arbitrary finite-trace capture safety from `hsInit`. -/
theorem hs_trace_ack_captured {es : List HsEvent} {s' : HsState}
    (h : HsTrace hsInit es s') : HsInv s' :=
  hs_trace_inv h hs_init_inv

/-- One-step bundled-data stability while `req` or `ack` is asserted. -/
theorem hs_step_payload_stable {s s' : HsState} {e : HsEvent}
    (hstep : HsStep s e s') (hactive : s.req = true ∨ s.ack = true) :
    s'.data = s.data := by
  cases hstep with
  | setData hreq hack =>
      exfalso
      rcases hactive with hr | ha
      · exact Bool.noConfusion (hreq.symm.trans hr)
      · exact Bool.noConfusion (hack.symm.trans ha)
  | raiseReq hreq hack =>
      exfalso
      rcases hactive with hr | ha
      · exact Bool.noConfusion (hreq.symm.trans hr)
      · exact Bool.noConfusion (hack.symm.trans ha)
  | capture hreq hack =>
      rfl
  | lowerReq hreq hack =>
      rfl
  | lowerAck hreq hack =>
      rfl

/-- Every `HsActiveTrace` is an ordinary `HsTrace`. -/
theorem hs_active_trace_sound {s s' : HsState} {es : List HsEvent}
    (h : HsActiveTrace s es s') : HsTrace s es s' := by
  induction h with
  | nil s =>
      exact HsTrace.nil s
  | cons step active rest ih =>
      exact HsTrace.cons step ih

/-- Trace concatenation/append closure. -/
theorem hs_trace_append {s s' s'' : HsState} {es es' : List HsEvent}
    (h1 : HsTrace s es s') (h2 : HsTrace s' es' s'') :
    HsTrace s (es ++ es') s'' := by
  induction h1 generalizing es' s'' with
  | nil s =>
      exact h2
  | cons step rest ih =>
      exact HsTrace.cons step (ih h2)

/-- Phase/event-order characterization for every enabled guarded step. -/
theorem hs_step_phase {s s' : HsState} {e : HsEvent}
    (h : HsStep s e s') :
    HsPhaseStep e (HsPhase s) (HsPhase s') ∧
    (HsPhase s = 0 →
      (∃ b : Bool, e = HsEvent.setData b) ∨ e = HsEvent.raiseReq) ∧
    (HsPhase s = 1 → e = HsEvent.capture) ∧
    (HsPhase s = 2 → e = HsEvent.lowerReq) ∧
    (HsPhase s = 3 → e = HsEvent.lowerAck) := by
  cases h with
  | setData hreq hack =>
      simp [HsPhaseStep, HsPhase, hreq, hack]
  | raiseReq hreq hack =>
      simp [HsPhaseStep, HsPhase, hreq, hack]
  | capture hreq hack =>
      simp [HsPhaseStep, HsPhase, hreq, hack]
  | lowerReq hreq hack =>
      simp [HsPhaseStep, HsPhase, hreq, hack]
  | lowerAck hreq hack =>
      simp [HsPhaseStep, HsPhase, hreq, hack]

/-- For a fixed source state and event, the enabled step target is unique. -/
theorem hs_step_deterministic {s s1 s2 : HsState} {e : HsEvent}
    (h1 : HsStep s e s1) (h2 : HsStep s e s2) : s1 = s2 := by
  cases h1 <;> cases h2 <;> rfl

/-- In-flight trace bundled-data stability: along any trace whose step sources
stay active (`req = true ∨ ack = true`), payload `data` is unchanged. -/
theorem hs_stable_trace_data {s s' : HsState} {es : List HsEvent}
    (h : HsActiveTrace s es s') : s'.data = s.data := by
  induction h with
  | nil s =>
      rfl
  | cons step active rest ih =>
      exact ih.trans (hs_step_payload_stable step active)

/-- Guard necessity counterexample: with only the `setData` guard removed,
`raiseReq → capture → setData true` reaches an `ack = true` state with
`rxData ≠ data`, violating capture safety. -/
theorem hs_weakened_setData_guard_breaks_capture_safety :
    HsWeakTrace hsInit
        [HsEvent.raiseReq, HsEvent.capture, HsEvent.setData true]
        { req := true, ack := true, data := true, rxData := false } ∧
      ({ req := true, ack := true, data := true, rxData := false } : HsState).ack = true ∧
      ({ req := true, ack := true, data := true, rxData := false } : HsState).rxData ≠
        ({ req := true, ack := true, data := true, rxData := false } : HsState).data := by
  unfold hsInit
  refine ⟨?_, rfl, ?_⟩
  · exact HsWeakTrace.cons
      (HsWeakStep.raiseReq (s := { req := false, ack := false, data := false, rxData := false }) rfl rfl)
      (HsWeakTrace.cons
        (HsWeakStep.capture (s := { req := true, ack := false, data := false, rxData := false }) rfl rfl)
        (HsWeakTrace.cons
          (HsWeakStep.setData (s := { req := true, ack := true, data := false, rxData := false }) (b := true))
          (HsWeakTrace.nil { req := true, ack := true, data := true, rxData := false })))
  · simp

/-- Non-empty concrete `ack = true` endpoint witness: `setData true → raiseReq →
capture` reaches `(true, true, true, true)`; the invariant's `ack = true`
antecedent is satisfied and its conclusion is the non-vacuous equality
`rxData = data = true`. -/
theorem hs_ack_endpoint_witness :
    HsTrace hsInit
        [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture]
        { req := true, ack := true, data := true, rxData := true } ∧
      HsInv { req := true, ack := true, data := true, rxData := true } ∧
      ({ req := true, ack := true, data := true, rxData := true } : HsState).ack = true ∧
      ({ req := true, ack := true, data := true, rxData := true } : HsState).rxData =
        ({ req := true, ack := true, data := true, rxData := true } : HsState).data := by
  unfold hsInit
  refine ⟨?_, ?_, rfl, rfl⟩
  · exact HsTrace.cons
      (HsStep.setData (s := { req := false, ack := false, data := false, rxData := false }) (b := true) rfl rfl)
      (HsTrace.cons
        (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := false }) rfl rfl)
        (HsTrace.cons
          (HsStep.capture (s := { req := true, ack := false, data := true, rxData := false }) rfl rfl)
          (HsTrace.nil { req := true, ack := true, data := true, rxData := true })))
  · intro _
    rfl

/-- Concrete complete 5-event four-phase transaction witness ending back at
quiescent `(false, false)` with delivered payload `true`. -/
theorem hs_complete_transaction_witness :
    ∃ s : HsState,
      HsTrace hsInit
        [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
          HsEvent.lowerReq, HsEvent.lowerAck] s ∧
        s.req = false ∧ s.ack = false ∧ s.data = true ∧ s.rxData = true := by
  unfold hsInit
  refine ⟨{ req := false, ack := false, data := true, rxData := true }, ?_, rfl, rfl, rfl, rfl⟩
  exact HsTrace.cons
    (HsStep.setData (s := { req := false, ack := false, data := false, rxData := false }) (b := true) rfl rfl)
    (HsTrace.cons
      (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := false }) rfl rfl)
      (HsTrace.cons
        (HsStep.capture (s := { req := true, ack := false, data := true, rxData := false }) rfl rfl)
        (HsTrace.cons
          (HsStep.lowerReq (s := { req := true, ack := true, data := true, rxData := true }) rfl rfl)
          (HsTrace.cons
            (HsStep.lowerAck (s := { req := false, ack := true, data := true, rxData := true }) rfl rfl)
            (HsTrace.nil { req := false, ack := false, data := true, rxData := true })))))

/-- Negative guard witness: while `req = true`, no `setData` step is enabled. -/
theorem hs_rejects_data_change_during_req (s : HsState) (b : Bool)
    (hreq : s.req = true) :
    ¬ ∃ s' : HsState, HsStep s (HsEvent.setData b) s' := by
  rintro ⟨s', hstep⟩
  cases hstep with
  | setData hreq' hack' =>
      rw [hreq'] at hreq
      cases hreq

/-- Exact reachability characterization: a state satisfies `HsInv` iff it is
reachable from `hsInit` by some finite list of events (exactly 12 of the 16
Boolean states; the 4 with `ack = true ∧ rxData ≠ data` are unreachable). -/
theorem hs_inv_iff_reachable (s : HsState) :
    HsInv s ↔ ∃ es : List HsEvent, HsTrace hsInit es s := by
  constructor
  · intro hs
    unfold hsInit
    rcases s with ⟨req, ack, data, rxData⟩
    cases req <;> cases ack <;> cases data <;> cases rxData <;>
      simp [HsInv] at hs
    -- 8 states with ack = false
    · -- (false,false,false,false)
      exact ⟨[], HsTrace.nil { req := false, ack := false, data := false, rxData := false }⟩
    · -- (false,false,false,true)
      refine ⟨[HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
        HsEvent.lowerReq, HsEvent.lowerAck, HsEvent.setData false], ?_⟩
      exact HsTrace.cons (HsStep.setData (s := { req := false, ack := false, data := false, rxData := false }) (b := true) rfl rfl)
        (HsTrace.cons (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := false }) rfl rfl)
          (HsTrace.cons (HsStep.capture (s := { req := true, ack := false, data := true, rxData := false }) rfl rfl)
            (HsTrace.cons (HsStep.lowerReq (s := { req := true, ack := true, data := true, rxData := true }) rfl rfl)
              (HsTrace.cons (HsStep.lowerAck (s := { req := false, ack := true, data := true, rxData := true }) rfl rfl)
                (HsTrace.cons (HsStep.setData (s := { req := false, ack := false, data := true, rxData := true }) (b := false) rfl rfl)
                  (HsTrace.nil { req := false, ack := false, data := false, rxData := true })))))) 
    · -- (false,false,true,false)
      refine ⟨[HsEvent.setData true], ?_⟩
      exact HsTrace.cons (HsStep.setData (s := { req := false, ack := false, data := false, rxData := false }) (b := true) rfl rfl)
        (HsTrace.nil { req := false, ack := false, data := true, rxData := false })
    · -- (false,false,true,true)
      refine ⟨[HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
        HsEvent.lowerReq, HsEvent.lowerAck], ?_⟩
      exact HsTrace.cons (HsStep.setData (s := { req := false, ack := false, data := false, rxData := false }) (b := true) rfl rfl)
        (HsTrace.cons (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := false }) rfl rfl)
          (HsTrace.cons (HsStep.capture (s := { req := true, ack := false, data := true, rxData := false }) rfl rfl)
            (HsTrace.cons (HsStep.lowerReq (s := { req := true, ack := true, data := true, rxData := true }) rfl rfl)
              (HsTrace.cons (HsStep.lowerAck (s := { req := false, ack := true, data := true, rxData := true }) rfl rfl)
                (HsTrace.nil { req := false, ack := false, data := true, rxData := true })))))
    · -- (false,true,false,false)
      refine ⟨[HsEvent.raiseReq, HsEvent.capture, HsEvent.lowerReq], ?_⟩
      exact HsTrace.cons (HsStep.raiseReq (s := { req := false, ack := false, data := false, rxData := false }) rfl rfl)
        (HsTrace.cons (HsStep.capture (s := { req := true, ack := false, data := false, rxData := false }) rfl rfl)
          (HsTrace.cons (HsStep.lowerReq (s := { req := true, ack := true, data := false, rxData := false }) rfl rfl)
            (HsTrace.nil { req := false, ack := true, data := false, rxData := false })))
    · -- (false,true,true,true)
      refine ⟨[HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture, HsEvent.lowerReq], ?_⟩
      exact HsTrace.cons (HsStep.setData (s := { req := false, ack := false, data := false, rxData := false }) (b := true) rfl rfl)
        (HsTrace.cons (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := false }) rfl rfl)
          (HsTrace.cons (HsStep.capture (s := { req := true, ack := false, data := true, rxData := false }) rfl rfl)
            (HsTrace.cons (HsStep.lowerReq (s := { req := true, ack := true, data := true, rxData := true }) rfl rfl)
              (HsTrace.nil { req := false, ack := true, data := true, rxData := true }))))
    · -- (true,false,false,false)
      refine ⟨[HsEvent.raiseReq], ?_⟩
      exact HsTrace.cons (HsStep.raiseReq (s := { req := false, ack := false, data := false, rxData := false }) rfl rfl)
        (HsTrace.nil { req := true, ack := false, data := false, rxData := false })
    · -- (true,false,false,true)
      refine ⟨[HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
        HsEvent.lowerReq, HsEvent.lowerAck, HsEvent.setData false, HsEvent.raiseReq], ?_⟩
      exact HsTrace.cons (HsStep.setData (s := { req := false, ack := false, data := false, rxData := false }) (b := true) rfl rfl)
        (HsTrace.cons (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := false }) rfl rfl)
          (HsTrace.cons (HsStep.capture (s := { req := true, ack := false, data := true, rxData := false }) rfl rfl)
            (HsTrace.cons (HsStep.lowerReq (s := { req := true, ack := true, data := true, rxData := true }) rfl rfl)
              (HsTrace.cons (HsStep.lowerAck (s := { req := false, ack := true, data := true, rxData := true }) rfl rfl)
                (HsTrace.cons (HsStep.setData (s := { req := false, ack := false, data := true, rxData := true }) (b := false) rfl rfl)
                  (HsTrace.cons (HsStep.raiseReq (s := { req := false, ack := false, data := false, rxData := true }) rfl rfl)
                    (HsTrace.nil { req := true, ack := false, data := false, rxData := true })))))))
    · -- (true,false,true,false)
      refine ⟨[HsEvent.setData true, HsEvent.raiseReq], ?_⟩
      exact HsTrace.cons (HsStep.setData (s := { req := false, ack := false, data := false, rxData := false }) (b := true) rfl rfl)
        (HsTrace.cons (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := false }) rfl rfl)
          (HsTrace.nil { req := true, ack := false, data := true, rxData := false }))
    · -- (true,false,true,true)
      refine ⟨[HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
        HsEvent.lowerReq, HsEvent.lowerAck, HsEvent.raiseReq], ?_⟩
      exact HsTrace.cons (HsStep.setData (s := { req := false, ack := false, data := false, rxData := false }) (b := true) rfl rfl)
        (HsTrace.cons (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := false }) rfl rfl)
          (HsTrace.cons (HsStep.capture (s := { req := true, ack := false, data := true, rxData := false }) rfl rfl)
            (HsTrace.cons (HsStep.lowerReq (s := { req := true, ack := true, data := true, rxData := true }) rfl rfl)
              (HsTrace.cons (HsStep.lowerAck (s := { req := false, ack := true, data := true, rxData := true }) rfl rfl)
                (HsTrace.cons (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := true }) rfl rfl)
                  (HsTrace.nil { req := true, ack := false, data := true, rxData := true }))))))
    -- 4 states with ack = true and rxData = data: (false,true,false,false) and
    -- (false,true,true,true) were handled in the interleaved cases above.
    · -- (true,true,false,false)
      refine ⟨[HsEvent.raiseReq, HsEvent.capture], ?_⟩
      exact HsTrace.cons (HsStep.raiseReq (s := { req := false, ack := false, data := false, rxData := false }) rfl rfl)
        (HsTrace.cons (HsStep.capture (s := { req := true, ack := false, data := false, rxData := false }) rfl rfl)
          (HsTrace.nil { req := true, ack := true, data := false, rxData := false }))
    · -- (true,true,true,true)
      refine ⟨[HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture], ?_⟩
      exact HsTrace.cons (HsStep.setData (s := { req := false, ack := false, data := false, rxData := false }) (b := true) rfl rfl)
        (HsTrace.cons (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := false }) rfl rfl)
          (HsTrace.cons (HsStep.capture (s := { req := true, ack := false, data := true, rxData := false }) rfl rfl)
            (HsTrace.nil { req := true, ack := true, data := true, rxData := true })))
  · rintro ⟨es, htrace⟩
    exact hs_trace_ack_captured htrace

/-- Concrete bad-state unreachability: `(true, true, true, false)` cannot be
reached from `hsInit`. -/
theorem hs_bad_state_unreachable :
    ¬ ∃ es : List HsEvent,
      HsTrace hsInit es
        { req := true, ack := true, data := true, rxData := false } := by
  rintro ⟨es, htrace⟩
  have hinv := hs_trace_ack_captured htrace
  simp [HsInv] at hinv

/-- Explicit empty-trace / quiescent edge witness. -/
theorem hs_empty_trace_witness :
    HsTrace hsInit [] hsInit ∧ hsInit.req = false ∧ hsInit.ack = false ∧ HsInv hsInit :=
  ⟨HsTrace.nil hsInit, rfl, rfl, hs_init_inv⟩

/-! ## Strengthened headline -/

/-- Strengthened safety-only finite-trace headline: arbitrary trace capture
safety, exact reachability characterization, phase/event-order characterization,
determinism, in-flight trace payload stability, trace append closure, weakened
`setData` guard counterexample, and non-empty `ack = true` endpoint witness. -/
theorem hs_event_trace_safety_and_guard_adequacy :
    (∀ {es : List HsEvent} {s' : HsState},
      HsTrace hsInit es s' → HsInv s') ∧
    (∀ s : HsState,
      HsInv s ↔ ∃ es : List HsEvent, HsTrace hsInit es s) ∧
    (∀ {s s' : HsState} {e : HsEvent}, HsStep s e s' →
      HsPhaseStep e (HsPhase s) (HsPhase s') ∧
      (HsPhase s = 0 →
        (∃ b : Bool, e = HsEvent.setData b) ∨ e = HsEvent.raiseReq) ∧
      (HsPhase s = 1 → e = HsEvent.capture) ∧
      (HsPhase s = 2 → e = HsEvent.lowerReq) ∧
      (HsPhase s = 3 → e = HsEvent.lowerAck)) ∧
    (∀ {s s1 s2 : HsState} {e : HsEvent},
      HsStep s e s1 → HsStep s e s2 → s1 = s2) ∧
    (∀ {s s' : HsState} {es : List HsEvent},
      HsActiveTrace s es s' → s'.data = s.data) ∧
    (∀ {s s' s'' : HsState} {es es' : List HsEvent},
      HsTrace s es s' → HsTrace s' es' s'' →
        HsTrace s (es ++ es') s'') ∧
    (HsWeakTrace hsInit
        [HsEvent.raiseReq, HsEvent.capture, HsEvent.setData true]
        { req := true, ack := true, data := true, rxData := false } ∧
      ({ req := true, ack := true, data := true, rxData := false } : HsState).ack = true ∧
      ({ req := true, ack := true, data := true, rxData := false } : HsState).rxData ≠
        ({ req := true, ack := true, data := true, rxData := false } : HsState).data) ∧
    (HsTrace hsInit
        [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture]
        { req := true, ack := true, data := true, rxData := true } ∧
      HsInv { req := true, ack := true, data := true, rxData := true } ∧
      ({ req := true, ack := true, data := true, rxData := true } : HsState).ack = true ∧
      ({ req := true, ack := true, data := true, rxData := true } : HsState).rxData =
        ({ req := true, ack := true, data := true, rxData := true } : HsState).data) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro es s' htrace
    exact hs_trace_ack_captured htrace
  · intro s
    exact hs_inv_iff_reachable s
  · intro s s' e hstep
    exact hs_step_phase hstep
  · intro s s1 s2 e h1 h2
    exact hs_step_deterministic h1 h2
  · intro s s' es htrace
    exact hs_stable_trace_data htrace
  · intro s s' s'' es es' h1 h2
    exact hs_trace_append h1 h2
  · exact hs_weakened_setData_guard_breaks_capture_safety
  · exact hs_ack_endpoint_witness

end SilicaMine.Protocol.AsyncHandshake

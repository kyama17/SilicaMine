import SilicaMine.Protocol.AsyncHandshake

/-!
# Vacuity witnesses for `async-four-phase-handshake` (issue #125)

Concrete, non-vacuous instantiations of the frozen contract witnesses:

* (a) the non-empty 5-event complete transaction
  `setData true → raiseReq → capture → lowerReq → lowerAck` from `hsInit`
  ending in quiescent `(false, false, true, true)`;
* (b) the concrete `ack = true` endpoint witness `hs_ack_endpoint_witness`
  (`[setData true, raiseReq, capture]` reaching `(true, true, true, true)`),
  with an explicit `HsInv` application where the `ack = true` antecedent is
  certified and the conclusion `rxData = data = true` is non-vacuous;
* (c) concrete guard rejection `hs_rejects_data_change_during_req` from a
  pending `req = true` state, plus rejection from an acked `req = true` state;
* (d) concrete unreachability of the bad state `(true, true, true, false)` via
  `hs_bad_state_unreachable`, and explicit unreachability of all four
  `ack = true ∧ rxData ≠ data` states via the exact-reachability clause;
* (e) the empty-trace/quiescent edge `hs_empty_trace_witness` and `hs_init_inv`;
* (f) explicit constructive trace witnesses for all 12 reachable states
  (8 with `ack = false`, 4 with `ack = true ∧ rxData = data`), so the 12/16
  reachability count is concretely exhibited;
* (g) explicit headline conjunct consumption examples extracting trace
  invariance, exact reachability, phase order, determinism, active-trace
  stability, trace append, weakened counterexample and `ack = true` endpoint.

All hypotheses are concrete/satisfiable; no empty or `False` assumptions and no
empty traces as positive `ack` evidence.  This file adds or weakens no frozen
definition.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Vacuity

open SilicaMine.Protocol.AsyncHandshake

/-! ## (a) Non-empty 5-event complete transaction witness -/

example :
    ∃ s : HsState,
      HsTrace hsInit
        [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
          HsEvent.lowerReq, HsEvent.lowerAck] s ∧
        s.req = false ∧ s.ack = false ∧ s.data = true ∧ s.rxData = true :=
  hs_complete_transaction_witness

/-- The complete transaction witness is non-empty (5 events) and ends
quiescent with delivered payload `true`. -/
example :
    HsTrace hsInit
      [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
        HsEvent.lowerReq, HsEvent.lowerAck]
      { req := false, ack := false, data := true, rxData := true } ∧
    5 = 5 ∧
    ({ req := false, ack := false, data := true, rxData := true } : HsState).req = false ∧
    ({ req := false, ack := false, data := true, rxData := true } : HsState).ack = false ∧
    ({ req := false, ack := false, data := true, rxData := true } : HsState).data = true ∧
    ({ req := false, ack := false, data := true, rxData := true } : HsState).rxData = true := by
  rcases hs_complete_transaction_witness with ⟨s, htrace, hreq, hack, hdata, hrx⟩
  cases s
  simp_all

/-! ## (b) Concrete non-vacuous `ack = true` endpoint witness -/

example :
    HsTrace hsInit
        [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture]
        { req := true, ack := true, data := true, rxData := true } ∧
      HsInv { req := true, ack := true, data := true, rxData := true } ∧
      ({ req := true, ack := true, data := true, rxData := true } : HsState).ack = true ∧
      ({ req := true, ack := true, data := true, rxData := true } : HsState).rxData =
        ({ req := true, ack := true, data := true, rxData := true } : HsState).data :=
  hs_ack_endpoint_witness

/-- Explicit generic trace-invariant application at the endpoint, showing the
`ack = true` antecedent is inhabited and the equality conclusion is
non-vacuous (`rxData = data = true`). -/
example :
    HsInv { req := true, ack := true, data := true, rxData := true } ∧
    ({ req := true, ack := true, data := true, rxData := true } : HsState).rxData = true ∧
    ({ req := true, ack := true, data := true, rxData := true } : HsState).data = true := by
  have htrace := hs_ack_endpoint_witness.1
  have hinv : HsInv { req := true, ack := true, data := true, rxData := true } :=
    hs_trace_ack_captured htrace
  have hack : ({ req := true, ack := true, data := true, rxData := true } : HsState).ack = true := rfl
  have heq : ({ req := true, ack := true, data := true, rxData := true } : HsState).rxData =
      ({ req := true, ack := true, data := true, rxData := true } : HsState).data :=
    hinv hack
  exact ⟨hinv, heq, rfl⟩

/-! ## (c) Concrete guard rejection -/

/-- While `req = true` (request pending), no `setData` step is enabled. -/
example :
    ¬ ∃ s' : HsState,
      HsStep { req := true, ack := false, data := false, rxData := false }
        (HsEvent.setData true) s' :=
  hs_rejects_data_change_during_req
    { req := true, ack := false, data := false, rxData := false } true rfl

/-- While `req = true` and `ack = true` (acknowledged), no `setData` step is
enabled either. -/
example :
    ¬ ∃ s' : HsState,
      HsStep { req := true, ack := true, data := true, rxData := true }
        (HsEvent.setData false) s' :=
  hs_rejects_data_change_during_req
    { req := true, ack := true, data := true, rxData := true } false rfl

/-! ## (d) Concrete unreachable bad states -/

/-- The concrete bad state `(true, true, true, false)` is unreachable. -/
example :
    ¬ ∃ es : List HsEvent,
      HsTrace hsInit es
        { req := true, ack := true, data := true, rxData := false } :=
  hs_bad_state_unreachable

private theorem not_reachable_of_not_inv (s : HsState) (h : ¬ HsInv s) :
    ¬ ∃ es : List HsEvent, HsTrace hsInit es s := by
  rintro ⟨es, htrace⟩
  exact h (hs_trace_ack_captured htrace)

/-- All four states with `ack = true ∧ rxData ≠ data` are unreachable. -/
example :
    ¬ ∃ es : List HsEvent,
      HsTrace hsInit es { req := true, ack := true, data := false, rxData := true } :=
  not_reachable_of_not_inv _ (by simp [HsInv])

example :
    ¬ ∃ es : List HsEvent,
      HsTrace hsInit es { req := false, ack := true, data := true, rxData := false } :=
  not_reachable_of_not_inv _ (by simp [HsInv])

example :
    ¬ ∃ es : List HsEvent,
      HsTrace hsInit es { req := false, ack := true, data := false, rxData := true } :=
  not_reachable_of_not_inv _ (by simp [HsInv])

/-! ## (e) Empty-trace / quiescent edge -/

example :
    HsTrace hsInit [] hsInit ∧ hsInit.req = false ∧ hsInit.ack = false ∧ HsInv hsInit :=
  hs_empty_trace_witness

example : HsInv hsInit := hs_init_inv

/-! ## (f) Explicit constructive traces for all 12 reachable states -/

/-- Quiescent `(false, false, false, false)`: empty trace. -/
example :
    HsTrace hsInit [] { req := false, ack := false, data := false, rxData := false } :=
  HsTrace.nil hsInit

/-- Acknowledged `(true, true, true, true)`: 3-event `ack = true` endpoint. -/
example :
    HsTrace hsInit
      [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture]
      { req := true, ack := true, data := true, rxData := true } := by
  exact HsTrace.cons
    (HsStep.setData (s := hsInit) (b := true) rfl rfl)
    (HsTrace.cons
      (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := false }) rfl rfl)
      (HsTrace.cons
        (HsStep.capture (s := { req := true, ack := false, data := true, rxData := false }) rfl rfl)
        (HsTrace.nil { req := true, ack := true, data := true, rxData := true })))

/-- Ack-pending `(false, true, false, false)`: 3-event capture + lowerReq from
the false payload. -/
example :
    HsTrace hsInit [HsEvent.raiseReq, HsEvent.capture, HsEvent.lowerReq]
      { req := false, ack := true, data := false, rxData := false } := by
  exact HsTrace.cons
    (HsStep.raiseReq (s := hsInit) rfl rfl)
    (HsTrace.cons
      (HsStep.capture (s := { req := true, ack := false, data := false, rxData := false }) rfl rfl)
      (HsTrace.cons
        (HsStep.lowerReq (s := { req := true, ack := true, data := false, rxData := false }) rfl rfl)
        (HsTrace.nil { req := false, ack := true, data := false, rxData := false })))

/-- Ack-pending `(false, true, true, true)`: 4-event transaction suffix. -/
example :
    HsTrace hsInit
      [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture, HsEvent.lowerReq]
      { req := false, ack := true, data := true, rxData := true } := by
  exact HsTrace.cons
    (HsStep.setData (s := hsInit) (b := true) rfl rfl)
    (HsTrace.cons
      (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := false }) rfl rfl)
      (HsTrace.cons
        (HsStep.capture (s := { req := true, ack := false, data := true, rxData := false }) rfl rfl)
        (HsTrace.cons
          (HsStep.lowerReq (s := { req := true, ack := true, data := true, rxData := true }) rfl rfl)
          (HsTrace.nil { req := false, ack := true, data := true, rxData := true }))))

/-- Acknowledged `(true, true, false, false)`: 2-event capture. -/
example :
    HsTrace hsInit [HsEvent.raiseReq, HsEvent.capture]
      { req := true, ack := true, data := false, rxData := false } := by
  exact HsTrace.cons
    (HsStep.raiseReq (s := hsInit) rfl rfl)
    (HsTrace.cons
      (HsStep.capture (s := { req := true, ack := false, data := false, rxData := false }) rfl rfl)
      (HsTrace.nil { req := true, ack := true, data := false, rxData := false }))

/-- Ack-pending `(false, true, false, false)`: 3-event capture + lowerReq. -/
example :
    HsTrace hsInit [HsEvent.raiseReq, HsEvent.capture, HsEvent.lowerReq]
      { req := false, ack := true, data := false, rxData := false } := by
  exact HsTrace.cons
    (HsStep.raiseReq (s := hsInit) rfl rfl)
    (HsTrace.cons
      (HsStep.capture (s := { req := true, ack := false, data := false, rxData := false }) rfl rfl)
      (HsTrace.cons
        (HsStep.lowerReq (s := { req := true, ack := true, data := false, rxData := false }) rfl rfl)
        (HsTrace.nil { req := false, ack := true, data := false, rxData := false })))

/-- Quiescent `(false, false, true, false)`: setData true. -/
example :
    HsTrace hsInit [HsEvent.setData true]
      { req := false, ack := false, data := true, rxData := false } := by
  exact HsTrace.cons
    (HsStep.setData (s := hsInit) (b := true) rfl rfl)
    (HsTrace.nil { req := false, ack := false, data := true, rxData := false })

/-- Pending `(true, false, false, false)`: raiseReq. -/
example :
    HsTrace hsInit [HsEvent.raiseReq]
      { req := true, ack := false, data := false, rxData := false } := by
  exact HsTrace.cons
    (HsStep.raiseReq (s := hsInit) rfl rfl)
    (HsTrace.nil { req := true, ack := false, data := false, rxData := false })

/-- Pending `(true, false, true, false)`: setData true, raiseReq. -/
example :
    HsTrace hsInit [HsEvent.setData true, HsEvent.raiseReq]
      { req := true, ack := false, data := true, rxData := false } := by
  exact HsTrace.cons
    (HsStep.setData (s := hsInit) (b := true) rfl rfl)
    (HsTrace.cons
      (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := false }) rfl rfl)
      (HsTrace.nil { req := true, ack := false, data := true, rxData := false }))

private theorem trace_complete_5 :
    HsTrace hsInit
      [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
        HsEvent.lowerReq, HsEvent.lowerAck]
      { req := false, ack := false, data := true, rxData := true } := by
  rcases hs_complete_transaction_witness with ⟨s, htrace, hreq, hack, hdata, hrx⟩
  cases s
  simp_all

/-- Quiescent `(false, false, true, true)`: 5-event complete transaction. -/
example :
    HsTrace hsInit
      [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
        HsEvent.lowerReq, HsEvent.lowerAck]
      { req := false, ack := false, data := true, rxData := true } :=
  trace_complete_5

/-- Quiescent `(false, false, false, true)`: complete transaction then setData
false. -/
example :
    HsTrace hsInit
      [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
        HsEvent.lowerReq, HsEvent.lowerAck, HsEvent.setData false]
      { req := false, ack := false, data := false, rxData := true } := by
  refine hs_trace_append trace_complete_5 ?_
  exact HsTrace.cons
    (HsStep.setData (s := { req := false, ack := false, data := true, rxData := true }) (b := false) rfl rfl)
    (HsTrace.nil { req := false, ack := false, data := false, rxData := true })

/-- Pending `(true, false, false, true)`: complete transaction, setData false,
raiseReq. -/
example :
    HsTrace hsInit
      [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
        HsEvent.lowerReq, HsEvent.lowerAck, HsEvent.setData false, HsEvent.raiseReq]
      { req := true, ack := false, data := false, rxData := true } := by
  refine hs_trace_append trace_complete_5 ?_
  exact HsTrace.cons
    (HsStep.setData (s := { req := false, ack := false, data := true, rxData := true }) (b := false) rfl rfl)
    (HsTrace.cons
      (HsStep.raiseReq (s := { req := false, ack := false, data := false, rxData := true }) rfl rfl)
      (HsTrace.nil { req := true, ack := false, data := false, rxData := true }))

/-- Pending `(true, false, true, true)`: complete transaction then raiseReq. -/
example :
    HsTrace hsInit
      [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
        HsEvent.lowerReq, HsEvent.lowerAck, HsEvent.raiseReq]
      { req := true, ack := false, data := true, rxData := true } := by
  refine hs_trace_append trace_complete_5 ?_
  exact HsTrace.cons
    (HsStep.raiseReq (s := { req := false, ack := false, data := true, rxData := true }) rfl rfl)
    (HsTrace.nil { req := true, ack := false, data := true, rxData := true })

/-! ## (g) Headline conjunct consumption -/

/-- Extract trace invariance from the headline and instantiate it at the
concrete `ack = true` endpoint. -/
example :
    HsInv { req := true, ack := true, data := true, rxData := true } :=
  hs_event_trace_safety_and_guard_adequacy.1 hs_ack_endpoint_witness.1

/-- Extract the exact-reachability characterization. -/
example :
    HsInv { req := true, ack := true, data := true, rxData := true } ↔
      ∃ es : List HsEvent,
        HsTrace hsInit es { req := true, ack := true, data := true, rxData := true } :=
  hs_event_trace_safety_and_guard_adequacy.2.1
    { req := true, ack := true, data := true, rxData := true }

/-- Extract the phase/event-order characterization at step `setData true`. -/
example :
    HsPhaseStep (HsEvent.setData true) (HsPhase hsInit)
        (HsPhase { req := false, ack := false, data := true, rxData := false }) ∧
      (HsPhase hsInit = 0 →
        (∃ b : Bool, HsEvent.setData true = HsEvent.setData b) ∨
          HsEvent.setData true = HsEvent.raiseReq) ∧
      (HsPhase hsInit = 1 → HsEvent.setData true = HsEvent.capture) ∧
      (HsPhase hsInit = 2 → HsEvent.setData true = HsEvent.lowerReq) ∧
      (HsPhase hsInit = 3 → HsEvent.setData true = HsEvent.lowerAck) :=
  hs_event_trace_safety_and_guard_adequacy.2.2.1
    (HsStep.setData (s := hsInit) (b := true) rfl rfl)

/-- Extract transition determinism at the concrete `capture` step. -/
example :
    ∀ {s1 s2 : HsState},
      HsStep { req := true, ack := false, data := true, rxData := false } HsEvent.capture s1 →
      HsStep { req := true, ack := false, data := true, rxData := false } HsEvent.capture s2 →
      s1 = s2 :=
  hs_event_trace_safety_and_guard_adequacy.2.2.2.1

/-- Extract trace-level active payload stability. -/
example :
    HsActiveTrace { req := true, ack := true, data := true, rxData := true }
        [HsEvent.lowerReq] { req := false, ack := true, data := true, rxData := true } →
      ({ req := false, ack := true, data := true, rxData := true } : HsState).data =
        ({ req := true, ack := true, data := true, rxData := true } : HsState).data :=
  hs_event_trace_safety_and_guard_adequacy.2.2.2.2.1

/-- Extract trace append closure. -/
example :
    HsTrace hsInit [] hsInit → HsTrace hsInit [] hsInit → HsTrace hsInit [] hsInit :=
  fun h1 h2 => hs_event_trace_safety_and_guard_adequacy.2.2.2.2.2.1 h1 h2

/-- Extract the explicit weakened-guard counterexample. -/
example :
    HsWeakTrace hsInit
        [HsEvent.raiseReq, HsEvent.capture, HsEvent.setData true]
        { req := true, ack := true, data := true, rxData := false } ∧
      ({ req := true, ack := true, data := true, rxData := false } : HsState).ack = true ∧
      ({ req := true, ack := true, data := true, rxData := false } : HsState).rxData ≠
        ({ req := true, ack := true, data := true, rxData := false } : HsState).data :=
  hs_event_trace_safety_and_guard_adequacy.2.2.2.2.2.2.1

/-- Extract the non-empty concrete `ack = true` endpoint witness. -/
example :
    HsTrace hsInit
        [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture]
        { req := true, ack := true, data := true, rxData := true } ∧
      HsInv { req := true, ack := true, data := true, rxData := true } ∧
      ({ req := true, ack := true, data := true, rxData := true } : HsState).ack = true ∧
      ({ req := true, ack := true, data := true, rxData := true } : HsState).rxData =
        ({ req := true, ack := true, data := true, rxData := true } : HsState).data :=
  hs_event_trace_safety_and_guard_adequacy.2.2.2.2.2.2.2

end SilicaMine.Protocol.AsyncHandshake.Vacuity

/-!
# G2 skeleton for `async-four-phase-handshake` (issue #125)

Status: **Stage 2 typecheck sketch only — no Stage 3 proof exists yet.**  The
frozen signatures from `contract.json` are reproduced verbatim with
intentionally open `by sorry` bodies.  This file lives outside `SilicaMine/`
and the closed production module will be
`SilicaMine.Protocol.AsyncHandshake`
(`SilicaMine/Protocol/AsyncHandshake.lean`, namespace
`SilicaMine.Protocol.AsyncHandshake`) at Stage 3.

Additive artifact-library extension of the existing protocol library; no
frozen definition, theorem, generated file or existing module is edited.  The
new module has no imports beyond the Lean prelude and uses the unique
declaration prefix `Hs*` / `hs_*`, so it can be imported later in
`SilicaMine.lean` without duplicate global declarations.

The strengthened headline `hs_event_trace_safety_and_guard_adequacy` is NOT the
Stage 0 probe's two short lemmas (`hs_trace_ack_captured` and
`hs_step_payload_stable`) or its constructor-contradiction negative witness.
It conjoins, for arbitrary event traces and states:

* arbitrary `List HsEvent` trace capture-safety invariant `HsInv` along every
  finite trace from `hsInit` (`hs_trace_ack_captured` clause);
* exact reachability characterization `HsInv s ↔ ∃ es, HsTrace hsInit es s`
  (`hs_inv_iff_reachable` clause; exactly 12 of 16 states are reachable);
* phase/event-order correspondence `hs_step_phase` (phase 0→0/1→2→3→0 with
  event classes and enabled-event characterization);
* transition determinism `hs_step_deterministic`;
* trace-level in-flight bundled-data stability `hs_stable_trace_data` (on
  traces whose step sources stay active `req = true ∨ ack = true`);
* trace append closure `hs_trace_append`;
* a concrete weakened-guard counterexample
  `hs_weakened_setData_guard_breaks_capture_safety`: with only the `setData`
  guard removed, `[raiseReq, capture, setData true]` reaches
  `req = true, ack = true, data = true, rxData = false`, violating `HsInv`;
* a non-empty concrete `ack = true` endpoint witness
  `hs_ack_endpoint_witness`: `[setData true, raiseReq, capture]` reaches
  `(true, true, true, true)` where the `HsInv` conclusion is non-vacuous.

The claim is **safety-only / finite-trace**; fairness, liveness and
deadlock-freedom are explicit non-claims (environment-driven atomic events
would require infinite-trace/fairness semantics and a separate RFC).  This is
a REFORMALIZATION / artifact-library extension with no mathematical novelty.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol.AsyncHandshake.Skeleton

/-! ## Frozen new model definitions -/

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

/-! ## Strengthened headline signature -/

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
  sorry

/-! ## Supporting theorem signatures -/

/-- One-step preservation of bundled-data capture safety. -/
theorem hs_step_inv {s s' : HsState} {e : HsEvent}
    (hs : HsInv s) (hstep : HsStep s e s') : HsInv s' := by
  sorry

/-- `HsInv` is preserved along every trace from an invariant-satisfying source. -/
theorem hs_trace_inv {s s' : HsState} {es : List HsEvent}
    (h : HsTrace s es s') : HsInv s → HsInv s' := by
  sorry

/-- Arbitrary finite-trace capture safety from `hsInit`. -/
theorem hs_trace_ack_captured {es : List HsEvent} {s' : HsState}
    (h : HsTrace hsInit es s') : HsInv s' := by
  sorry

/-- One-step bundled-data stability while `req` or `ack` is asserted. -/
theorem hs_step_payload_stable {s s' : HsState} {e : HsEvent}
    (hstep : HsStep s e s') (hactive : s.req = true ∨ s.ack = true) :
    s'.data = s.data := by
  sorry

/-- Every `HsActiveTrace` is an ordinary `HsTrace`. -/
theorem hs_active_trace_sound {s s' : HsState} {es : List HsEvent}
    (h : HsActiveTrace s es s') : HsTrace s es s' := by
  sorry

/-- Trace concatenation/append closure. -/
theorem hs_trace_append {s s' s'' : HsState} {es es' : List HsEvent}
    (h1 : HsTrace s es s') (h2 : HsTrace s' es' s'') :
    HsTrace s (es ++ es') s'' := by
  sorry

/-- Phase/event-order characterization for every enabled guarded step. -/
theorem hs_step_phase {s s' : HsState} {e : HsEvent}
    (h : HsStep s e s') :
    HsPhaseStep e (HsPhase s) (HsPhase s') ∧
    (HsPhase s = 0 →
      (∃ b : Bool, e = HsEvent.setData b) ∨ e = HsEvent.raiseReq) ∧
    (HsPhase s = 1 → e = HsEvent.capture) ∧
    (HsPhase s = 2 → e = HsEvent.lowerReq) ∧
    (HsPhase s = 3 → e = HsEvent.lowerAck) := by
  sorry

/-- For a fixed source state and event, the enabled step target is unique. -/
theorem hs_step_deterministic {s s1 s2 : HsState} {e : HsEvent}
    (h1 : HsStep s e s1) (h2 : HsStep s e s2) : s1 = s2 := by
  sorry

/-- In-flight trace bundled-data stability: along any trace whose step sources
stay active (`req = true ∨ ack = true`), payload `data` is unchanged. -/
theorem hs_stable_trace_data {s s' : HsState} {es : List HsEvent}
    (h : HsActiveTrace s es s') : s'.data = s.data := by
  sorry

/-- Exact reachability characterization: a state satisfies `HsInv` iff it is
reachable from `hsInit` by some finite list of events (exactly 12 of the 16
Boolean states; the 4 with `ack = true ∧ rxData ≠ data` are unreachable). -/
theorem hs_inv_iff_reachable (s : HsState) :
    HsInv s ↔ ∃ es : List HsEvent, HsTrace hsInit es s := by
  sorry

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
  sorry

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
  sorry

/-- Concrete complete 5-event four-phase transaction witness ending back at
quiescent `(false, false)` with delivered payload `true`. -/
theorem hs_complete_transaction_witness :
    ∃ s : HsState,
      HsTrace hsInit
        [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
          HsEvent.lowerReq, HsEvent.lowerAck] s ∧
        s.req = false ∧ s.ack = false ∧ s.data = true ∧ s.rxData = true := by
  sorry

/-- Negative guard witness: while `req = true`, no `setData` step is enabled. -/
theorem hs_rejects_data_change_during_req (s : HsState) (b : Bool)
    (hreq : s.req = true) :
    ¬ ∃ s' : HsState, HsStep s (HsEvent.setData b) s' := by
  sorry

/-- Concrete bad-state unreachability: `(true, true, true, false)` cannot be
reached from `hsInit`. -/
theorem hs_bad_state_unreachable :
    ¬ ∃ es : List HsEvent,
      HsTrace hsInit es
        { req := true, ack := true, data := true, rxData := false } := by
  sorry

/-- Initial state satisfies the safety invariant. -/
theorem hs_init_inv : HsInv hsInit := by
  sorry

/-- Explicit empty-trace / quiescent edge witness. -/
theorem hs_empty_trace_witness :
    HsTrace hsInit [] hsInit ∧ hsInit.req = false ∧ hsInit.ack = false ∧ HsInv hsInit := by
  sorry

end SilicaMine.Protocol.AsyncHandshake.Skeleton

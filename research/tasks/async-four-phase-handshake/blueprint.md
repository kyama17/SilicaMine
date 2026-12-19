# Blueprint — `async-four-phase-handshake` (issue #125)

## Public claim / headline

Additively extend the frozen SilicaMine protocol library with a Boolean
clock-free atomic-event asynchronous four-phase bundled-data
request/acknowledge event-trace model in a new pure-prelude module only
(`SilicaMine/Protocol/AsyncHandshake.lean`, module/namespace
`SilicaMine.Protocol.AsyncHandshake`, unique `Hs*`/`hs_*` prefix).  State has
four Booleans: `req`, `ack` handshake wires, bundled sender payload `data`,
and receiver captured copy `rxData`.  Events are `setData b`, `raiseReq`,
`capture`, `lowerReq`, `lowerAck`, with definite guards; traces are finite
lists of arbitrarily interleaved events.  **Scope is safety-only and
finite-trace**: fairness, liveness, progress, termination and
deadlock-freedom are explicit non-claims (environment-driven atomic events
cannot guarantee completion without infinite-trace/fairness semantics, which
would need a separate RFC/Gate 1).  This is a **REFORMALIZATION /
artifact-library extension** with no mathematical novelty claim.

The strengthened headline `hs_event_trace_safety_and_guard_adequacy` freezes a
conjunction of:

1. arbitrary `List HsEvent` trace capture-safety invariant `HsInv` from
   `hsInit`: `HsTrace hsInit es s' → HsInv s'`;
2. exact reachability characterization:
   `HsInv s ↔ ∃ es, HsTrace hsInit es s` (exactly 12 of 16 Boolean states are
   reachable; the 4 with `ack = true ∧ rxData ≠ data` are unreachable);
3. phase/event-order characterization `hs_step_phase` with `HsPhase` and
   `HsPhaseStep` (quiescent phase 0, request-pending phase 1, acknowledged
   phase 2, ack-pending-lowering phase 3; `setData` 0→0, `raiseReq` 0→1,
   `capture` 1→2, `lowerReq` 2→3, `lowerAck` 3→0, and each source phase
   determines its enabled event class);
4. transition determinism: same source and event implies unique target state;
5. trace-level in-flight payload stability on `HsActiveTrace` (traces whose
   step sources satisfy `req = true ∨ ack = true`): `s'.data = s.data`;
6. trace append closure: `HsTrace s es s' → HsTrace s' es' s'' →
   HsTrace s (es ++ es') s''`;
7. explicit `setData` guard necessity counterexample: under the frozen
   weakened relation `HsWeakStep`/`HsWeakTrace` (identical to `HsStep`/`HsTrace`
   except the `setData` constructor carries no `req = false ∧ ack = false`
   guard), `[raiseReq, capture, setData true]` from `hsInit` reaches
   `{ req := true, ack := true, data := true, rxData := false }` with
   `ack = true` and `rxData ≠ data`;
8. non-empty concrete `ack = true` endpoint witness:
   `[setData true, raiseReq, capture]` from `hsInit` reaches
   `{ req := true, ack := true, data := true, rxData := true }`, with `HsInv`
   instantiated where the `ack = true` antecedent is true and the equality
   conclusion is the non-vacuous `rxData = data = true`.

```lean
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
        ({ req := true, ack := true, data := true, rxData := true } : HsState).data)
```

The headline is **not** the Stage 0 probe's short lemmas alone:
`hs_trace_ack_captured` is a 5-constructor one-step invariant + `List`
induction, `hs_step_payload_stable` is a 5-case `rfl`/`simp` leaf,
`hs_rejects_data_change_during_req` is a constructor guard contradiction, and
the probe's complete-transaction witness ends with `ack = false`, making the
`HsInv` conclusion vacuous.  All of those are retained only as supporting
lemmas/corollaries; the headline adds exact reachability, phase/event-order,
determinism, active-trace stability, trace append, the explicit weakened-guard
counterexample, and the non-vacuous `ack = true` endpoint witness.

## New definitions (new module only, frozen at G1)

```lean
structure HsState where
  req : Bool
  ack : Bool
  data : Bool
  rxData : Bool
  deriving Repr, DecidableEq

inductive HsEvent where
  | setData (b : Bool)
  | raiseReq
  | capture
  | lowerReq
  | lowerAck
  deriving Repr, DecidableEq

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

inductive HsTrace : HsState → List HsEvent → HsState → Prop
  | nil (s : HsState) : HsTrace s [] s
  | cons {s s' s'' : HsState} {e : HsEvent} {es : List HsEvent} :
      HsStep s e s' → HsTrace s' es s'' → HsTrace s (e :: es) s''

def hsInit : HsState :=
  { req := false, ack := false, data := false, rxData := false }

def HsInv (s : HsState) : Prop :=
  s.ack = true → s.rxData = s.data

def HsPhase (s : HsState) : Nat :=
  if s.req = true then
    (if s.ack = true then 2 else 1)
  else
    (if s.ack = true then 3 else 0)

def HsPhaseStep (e : HsEvent) (p q : Nat) : Prop :=
  match e with
  | HsEvent.setData _ => p = 0 ∧ q = 0
  | HsEvent.raiseReq => p = 0 ∧ q = 1
  | HsEvent.capture => p = 1 ∧ q = 2
  | HsEvent.lowerReq => p = 2 ∧ q = 3
  | HsEvent.lowerAck => p = 3 ∧ q = 0

inductive HsActiveTrace : HsState → List HsEvent → HsState → Prop
  | nil (s : HsState) : HsActiveTrace s [] s
  | cons {s s' s'' : HsState} {e : HsEvent} {es : List HsEvent} :
      HsStep s e s' → (s.req = true ∨ s.ack = true) →
      HsActiveTrace s' es s'' → HsActiveTrace s (e :: es) s''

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

inductive HsWeakTrace : HsState → List HsEvent → HsState → Prop
  | nil (s : HsState) : HsWeakTrace s [] s
  | cons {s s' s'' : HsState} {e : HsEvent} {es : List HsEvent} :
      HsWeakStep s e s' → HsWeakTrace s' es s'' → HsWeakTrace s (e :: es) s''
```

`HsWeakStep` is explicitly frozen as identical to `HsStep` except that the
`setData` constructor has no `req = false ∧ ack = false` guard.  No other
guard, target, or event changes.

## Supporting theorem signatures (frozen; G2 skeleton exit 0)

```lean
theorem hs_step_inv {s s' : HsState} {e : HsEvent}
    (hs : HsInv s) (hstep : HsStep s e s') : HsInv s'

theorem hs_trace_inv {s s' : HsState} {es : List HsEvent}
    (h : HsTrace s es s') : HsInv s → HsInv s'

theorem hs_trace_ack_captured {es : List HsEvent} {s' : HsState}
    (h : HsTrace hsInit es s') : HsInv s'

theorem hs_step_payload_stable {s s' : HsState} {e : HsEvent}
    (hstep : HsStep s e s') (hactive : s.req = true ∨ s.ack = true) :
    s'.data = s.data

theorem hs_active_trace_sound {s s' : HsState} {es : List HsEvent}
    (h : HsActiveTrace s es s') : HsTrace s es s'

theorem hs_trace_append {s s' s'' : HsState} {es es' : List HsEvent}
    (h1 : HsTrace s es s') (h2 : HsTrace s' es' s'') :
    HsTrace s (es ++ es') s''

theorem hs_step_phase {s s' : HsState} {e : HsEvent}
    (h : HsStep s e s') :
    HsPhaseStep e (HsPhase s) (HsPhase s') ∧
    (HsPhase s = 0 →
      (∃ b : Bool, e = HsEvent.setData b) ∨ e = HsEvent.raiseReq) ∧
    (HsPhase s = 1 → e = HsEvent.capture) ∧
    (HsPhase s = 2 → e = HsEvent.lowerReq) ∧
    (HsPhase s = 3 → e = HsEvent.lowerAck)

theorem hs_step_deterministic {s s1 s2 : HsState} {e : HsEvent}
    (h1 : HsStep s e s1) (h2 : HsStep s e s2) : s1 = s2

theorem hs_stable_trace_data {s s' : HsState} {es : List HsEvent}
    (h : HsActiveTrace s es s') : s'.data = s.data

theorem hs_inv_iff_reachable (s : HsState) :
    HsInv s ↔ ∃ es : List HsEvent, HsTrace hsInit es s

theorem hs_weakened_setData_guard_breaks_capture_safety :
    HsWeakTrace hsInit
        [HsEvent.raiseReq, HsEvent.capture, HsEvent.setData true]
        { req := true, ack := true, data := true, rxData := false } ∧
      ({ req := true, ack := true, data := true, rxData := false } : HsState).ack = true ∧
      ({ req := true, ack := true, data := true, rxData := false } : HsState).rxData ≠
        ({ req := true, ack := true, data := true, rxData := false } : HsState).data

theorem hs_ack_endpoint_witness :
    HsTrace hsInit
        [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture]
        { req := true, ack := true, data := true, rxData := true } ∧
      HsInv { req := true, ack := true, data := true, rxData := true } ∧
      ({ req := true, ack := true, data := true, rxData := true } : HsState).ack = true ∧
      ({ req := true, ack := true, data := true, rxData := true } : HsState).rxData =
        ({ req := true, ack := true, data := true, rxData := true } : HsState).data

theorem hs_complete_transaction_witness :
    ∃ s : HsState,
      HsTrace hsInit
        [HsEvent.setData true, HsEvent.raiseReq, HsEvent.capture,
          HsEvent.lowerReq, HsEvent.lowerAck] s ∧
        s.req = false ∧ s.ack = false ∧ s.data = true ∧ s.rxData = true

theorem hs_rejects_data_change_during_req (s : HsState) (b : Bool)
    (hreq : s.req = true) :
    ¬ ∃ s' : HsState, HsStep s (HsEvent.setData b) s'

theorem hs_bad_state_unreachable :
    ¬ ∃ es : List HsEvent,
      HsTrace hsInit es
        { req := true, ack := true, data := true, rxData := false }

theorem hs_init_inv : HsInv hsInit

theorem hs_empty_trace_witness :
    HsTrace hsInit [] hsInit ∧ hsInit.req = false ∧ hsInit.ack = false ∧ HsInv hsInit
```

Proof status at Stage 2: all 18 theorem statements typecheck in
`sketches/Skeleton.lean` (exit 0, 18 expected `sorry` warnings,
`set_option autoImplicit false`, Lean prelude only).  All 18 closed proofs were
independently checked in scratch outside the repo
(`/tmp/opencode/AsyncHandshakeFeasibility.lean`, exit 0, zero `sorry`, no
Mathlib import; `#print axioms` for the headline reports only `[propext]`).
Stage 3 will place the closed module under
`SilicaMine/Protocol/AsyncHandshake.lean`.

## Why the strengthened headline is non-trivial and not a probe wrapper

1. **Exact reachability is substantive state-space content.** The invariant
   `HsInv` looks one-directional (`ack = true → rxData = data`), but the
   converse requires constructing finite traces to all 12 invariant states
   (8 with `ack = false`, including both pending and idle states with arbitrary
   `data`/`rxData`, and 4 with `ack = true ∧ rxData = data`) and refuting
   reachability of the 4 bad states.  This is genuinely larger than the probe's
   one-way trace invariant and yields a precise 12/16 classification.
2. **Phase/event-order and determinism tie the raw guard relation to the
   four-phase protocol.** `hs_step_phase` proves every enabled transition
   realizes exactly one phase increment (`0→1→2→3→0`) except quiescent
   `setData` (`0→0`), and that each source phase permits only its designated
   event class (`0`: setData/raiseReq, `1`: capture, `2`: lowerReq, `3`:
   lowerAck).  `hs_step_deterministic` proves event + source determines the
   target uniquely.  The probe had neither.
3. **In-flight trace payload stability is trace-level, not a one-step leaf.**
   `hs_step_payload_stable` alone is a 5-case leaf; the headline upgrades it to
   `hs_stable_trace_data` over `HsActiveTrace`, where every step source remains
   in-flight (`req = true ∨ ack = true`), proving the bundled payload cannot
   change anywhere along an active transaction trace.
4. **Guard necessity is demonstrated by an explicit counterexample relation,
   not only a constructor contradiction.** We freeze `HsWeakStep`/`HsWeakTrace`
   with only the `setData` guard removed and prove a concrete bad trace
   `[raiseReq, capture, setData true]` reaches `ack = true ∧ rxData ≠ data`.
   This shows why the `req = false ∧ ack = false` guard is load-bearing for
   capture safety rather than merely relying on constructor exhaustion.
5. **Non-vacuous concrete witnesses.** The probe's 5-event transaction ends
   with `ack = false`, so its `HsInv` conclusion is vacuous.  The contract
   additionally freezes `hs_ack_endpoint_witness`: `[setData true, raiseReq,
   capture]` reaches `(true, true, true, true)` where `ack = true` and
   `rxData = data = true`, making the safety invariant's conclusion
   non-vacuous, alongside the 5-event quiescent complete-transaction witness,
   empty-trace/quiescent edge, guard rejection, unreachable bad state, and
   explicit 12-state constructive reachability in vacuity.
6. **Finite-state exactness supports independent crosscheck/sabotage.** All 16
   states and 5 event constructors (6 concrete actions counting both `setData`
   values) are Boolean, so a stdlib-only Python reimplementation can enumerate
   the exact transition relation, BFS the 12 reachable states, check arbitrary
   small interleavings, and detect deliberately sabotaged guards/assignments/
   phases/witnesses.  `decide`/`native_decide` are still forbidden for headline
   closure; the Lean proof uses structural induction/case analysis.

## Lemma DAG (leaf first)

```
  L0  frozen substrate / boundary anchors (new module imports Lean prelude
      only; Core/Circuit, Protocol/CdcFifo, Protocol/CdcLatency,
      Spec/PrimFifoAsyncModel, Spec/CdcFifoAsync, Protocol/ValidReady,
      Protocol/SkidBuffer + append-only SilicaMine.lean /
      scripts/check_axioms.lean are read-only SHA-256 anchors)
       |
  L1  new definitions: HsState / HsEvent / HsStep / HsTrace / hsInit /
      HsInv / HsPhase / HsPhaseStep / HsActiveTrace / HsWeakStep / HsWeakTrace
       |
      +--------------------------+-------------------------------+
      |                          |                               |
  L2  one-step guard leaves    L3  trace algebra / active      L4  phase/determinism
      hs_step_inv                  hs_trace_inv                    hs_step_phase
      hs_step_payload_stable       hs_trace_ack_captured           hs_step_deterministic
      hs_rejects_data_change_...   hs_active_trace_sound
                                   hs_trace_append
                                   hs_stable_trace_data
       |                          |                               |
      +--------------------------+-------------------------------+
                                 |
  L5  concrete witnesses / weakened counterexample:
      hs_empty_trace_witness / hs_init_inv
      hs_complete_transaction_witness (5-event quiescent)
      hs_ack_endpoint_witness (ack=true (true,true,true,true))
      hs_weakened_setData_guard_breaks_capture_safety (HsWeakTrace bad state)
                                 |
  L6  exact reachability:
      hs_trace_from_inv (constructive 12-state trace helpers)
      hs_inv_iff_reachable
      hs_bad_state_unreachable (concrete bad-state corollary)
                                 |
  L7  HEADLINE: hs_event_trace_safety_and_guard_adequacy
      (trace invariant + exact reachability + phase/event-order +
       determinism + active-trace payload stability + trace append +
       weakened guard counterexample + non-empty ack=true witness)
                                 |
      F   falsifier decision node (F1 duplicate / F2 wrapper collapse /
          F3 frozen edit / F4 audit / F5 overclaim / F6 weakening /
          F7 liveness scope creep)
                                 |
  L8  Stage 3 implementation + audit: vacuity (12 reachable states + ack=true
      endpoint + guard/bad/empty witnesses) / 9 implementer mutants +
      >=1 reviewer independent mutant / stdlib crosscheck with sabotage /
      axioms / G5 append-only integration
```

### L1 — Definitions

Frozen in `contract.json#frozen_definitions`; exact Lean bodies are in the
Skeleton above.  All declarations live in the new namespace
`SilicaMine.Protocol.AsyncHandshake`; the new module has no imports beyond the
Lean prelude.  Guards: `setData`/`raiseReq` enabled only quiescent
(`req = false ∧ ack = false`); `capture` only request-pending
(`req = true ∧ ack = false`), setting `ack := true, rxData := s.data`;
`lowerReq` only acknowledged (`req = true ∧ ack = true`), setting
`req := false`; `lowerAck` only ack-pending lowering (`req = false ∧ ack = true`),
setting `ack := false`.  `hsInit = (false,false,false,false)`.

### L2 — One-step guard leaves

- `hs_step_inv`: 5-constructor case split on `HsStep`; only `capture` sets
  `ack := true` and simultaneously `rxData := s.data`, and only `setData`
  changes `data` (enabled only when `ack = false`), so preservation holds.
- `hs_step_payload_stable`: 5-constructor case split; an active source
  (`req = true ∨ ack = true`) contradicts the quiescent guards of `setData`, so
  `data` is unchanged.
- `hs_rejects_data_change_during_req`: constructor guard contradiction from
  `s.req = true` and `setData`'s `s.req = false` premise (no `decide`).

### L3 — Trace algebra and active-trace stability

- `hs_trace_inv`: structural induction on `HsTrace` using `hs_step_inv`.
- `hs_trace_ack_captured`: specialize `hs_trace_inv` to `hsInit`, whose
  `ack = false` trivially satisfies `HsInv` (supporting probe corollary).
- `hs_active_trace_sound`: structural induction replacing `HsActiveTrace`
  constructors with `HsTrace` ones.
- `hs_trace_append`: structural induction on the first trace; `nil` is `h2`,
  `cons` prepends the step and uses the IH with `List.cons_append`.
- `hs_stable_trace_data`: structural induction on `HsActiveTrace`; each cons
  step has an active source, so `hs_step_payload_stable` gives
  `s'.data = s.data`, then transitivity through the rest.

### L4 — Phase/determinism

- `hs_step_phase`: 5-constructor case split.  `HsPhase` assigns 0..3 to the
  four `(req, ack)` pairs; guards pin source phases and targets pin target
  phases; additionally case split on the source phase to show the allowed
  event class (phase 0: `setData b` or `raiseReq`; phase 1: `capture`; phase 2:
  `lowerReq`; phase 3: `lowerAck`), using guard contradictions for impossible
  event clauses.
- `hs_step_deterministic`: cases on both `HsStep` derivations with the same
  event; each event constructor has a single target update, so `rfl`.

### L5 — Concrete witnesses and weakened guard counterexample

- `hs_empty_trace_witness` / `hs_init_inv`: `HsTrace.nil hsInit`, fields
  reflexively, `ack = false` antecedent trivial.
- `hs_complete_transaction_witness`: 5 chained `HsTrace.cons` constructors
  `[setData true, raiseReq, capture, lowerReq, lowerAck]` from `hsInit` to
  `{false,false,true,true}` with all field equalities by `rfl`.
- `hs_ack_endpoint_witness`: 3 chained `HsTrace.cons` constructors
  `[setData true, raiseReq, capture]` to `{true,true,true,true}`, `HsInv` by
  unfolding (`rxData = data = true`), plus explicit `ack = true` and equality
  fields; non-vacuous endpoint.
- `hs_weakened_setData_guard_breaks_capture_safety`: 3 chained
  `HsWeakTrace.cons` constructors: `raiseReq` (quiescent guard) →
  `capture` (`req = true, ack = false` guard) → `setData true` (no guard) gives
  `{true,true,true,false}` with `ack = true`, `data = true`, `rxData = false`,
  so `rxData ≠ data`.  `HsWeakStep` differs from `HsStep` only by removing
  the `setData` guard.

### L6 — Exact reachability

- `hs_bad_state_unreachable`: from any trace from `hsInit`, use
  `hs_trace_ack_captured` to obtain `HsInv`, then instantiate with `ack = true`
  to contradict `rxData ≠ data` on `{true,true,true,false}`.
- `hs_inv_iff_reachable`: backward direction is `hs_trace_ack_captured`.
  Forward direction constructs explicit traces for every `HsInv` state:
  - idle `(false,false,data,rxData)`: if `rxData = false`, `[setData data]`;
    if `rxData = true`, complete a transaction to `{false,false,true,true}` via
    `[setData true, raiseReq, capture, lowerReq, lowerAck]` (or prefix helper)
    then `setData data` to set final `data`, keeping `rxData = true`.
  - pending `(true,false,data,rxData)`: idle trace then `raiseReq`.
  - acknowledged `(true,true,data,data)`: idle trace to `(false,false,data,data)`
    (specifically `[setData data]` when `data = false`; complete transaction
    when `data = true`), then `raiseReq`, `capture`.
  - ack-pending `(false,true,data,data)`: same then append `lowerReq`.
  Uses `hs_trace_append` and explicit `HsTrace.cons`/`HsTrace.nil` only, no
  `decide`/`native_decide`.  (Scratch feasibility closed this with explicit
  helper trace terms.)

### L7 — Headline

Conjunction of all eight clauses in `contract.json#formal.statement`; proof
assembles the L2–L6 results.  Signature frozen verbatim; no clause weakened or
omitted.  All clauses are closed propositions (no free parameters); concrete
states in witnesses are explicit structure literals.

### L8 — Stage 3 implementation, audit, crosscheck, axioms, G5

- **Build/purity**: `lake build SilicaMine.Protocol.AsyncHandshake` exit 0;
  zero `sorry`/`admit`/custom axiom/`native_decide`/`bv_decide`; only new
  module plus append-only `SilicaMine.lean` import line and
  `scripts/check_axioms.lean` `#print axioms` block at G5.
- **Vacuity**: `audit/vacuity.lean` per contract `acceptance.vacuity_witness`,
  including explicit constructive trace witnesses for all 12 reachable states,
  explicit unreachability of all 4 bad states, concrete `ack = true` endpoint,
  5-event transaction, guard rejection, empty/quiescent edge, and headline
  conjunct instantiations; no empty/`False` assumptions; no frozen edits.
- **Mutants**: 9 implementer mutants, each must fail `lake env lean` (killed):
  1. `mutant_setData_guard_removed` (setData guard removed/weakened so in-flight
     data change allowed; killed by weakened counterexample/capture safety/
     reachability/phase);
  2. `mutant_setData_guard_weakened_ack_only` (requires only `req = false`,
     omits `ack = false`; allows phase-3 setData; killed by capture safety and
     `hs_step_phase`);
  3. `mutant_capture_assignment_inverted` (`rxData := !s.data`; killed by
     `hs_ack_endpoint_witness` and capture safety);
  4. `mutant_capture_ack_guard_missing` (capture enabled in phase 2; killed by
     `hs_step_phase`);
  5. `mutant_lowerReq_lowerAck_guard_swap` (swapped/incorrect lowering guards;
     killed by `hs_step_phase`/determinism);
  6. `mutant_phase_order_swapped` (`HsPhase`/phase order incorrect; killed by
     `hs_step_phase`);
  7. `mutant_determinism_two_targets` (two capture/lowering targets for same
     source+event; killed by `hs_step_deterministic`/capture safety);
  8. `mutant_reachability_bad_state_reachable` (mutation makes a bad
     `ack = true ∧ rxData ≠ data` state reachable; killed by
     `hs_inv_iff_reachable`/`hs_bad_state_unreachable`);
  9. `mutant_witness_endpoint_mutated` (witness endpoint/event sequence
     mutated; killed by `hs_ack_endpoint_witness`/`hs_complete_transaction_witness`).
  Stage 4 reviewer writes >=1 `indep_*.lean` from `contract.json` only
  (`--require-independent-mutants 1`), e.g. setData guard checking only
  `req = false` ignoring `ack = true`, capture assignment flip, missing capture
  `ack = false` guard, lowerReq/lowerAck guard swap, endpoint mutation; all
  killed.
- **Crosscheck**: `scripts/crosscheck/async-four-phase-handshake.py` stdlib
  only, no Lean import; enumerates all 16 states and 6 concrete events,
  re-implements `HsStep`, `HsTrace`, `HsInv`, `HsPhase`, `HsPhaseStep`,
  `HsActiveTrace`, `HsWeakStep`/`HsWeakTrace`, BFS/DFS checks reachable = 12 =
  invariant states, 4 bad states unreachable, determinism, guard rejection,
  phase/event correspondence, small-trace invariant preservation, trace append,
  active-trace stability, 5-event transaction, non-vacuous `ack = true`
  endpoint, empty trace, weakened counterexample; runs sabotage variants
  (guard removals/weakening, capture assignment inversion, missing capture ack
  guard, lower guard swap, phase order swap, nondeterminism, witness endpoint
  mutation, invariant weakening) that MUST fail and be detected; uses
  `_common.Checker`, final JSON `{"task_id": "async-four-phase-handshake",
  "checks": ..., "failures": [], "pass": true}`.
- **Axioms**: `#print axioms` for headline + key companions; whitelist
  `[propext, Classical.choice, Quot.sound]`; `bash scripts/verify.sh` exit 0 at
  G5; no external publication or artifact-v1.6/Zenodo/alphaXiv metadata
  changes.

## Verification and acceptance recap

- **G2**: `lake env lean research/tasks/async-four-phase-handshake/sketches/Skeleton.lean`
  exits 0 under `set_option autoImplicit false` with 18 expected `sorry`
  warnings only; contract lint PASS (`errors: []`); no frozen file edited at
  Stage 2.  Scratch closed feasibility
  `/tmp/opencode/AsyncHandshakeFeasibility.lean` (outside repo, not committed)
  exits 0 with zero `sorry`, no Mathlib import, headline axioms `[propext]`.
- **G3**: closed module `SilicaMine/Protocol/AsyncHandshake.lean` builds under
  `SilicaMine.Protocol.AsyncHandshake` with exact frozen signatures; no frozen
  edits; structural induction/case-analysis proof (no `decide`/`native_decide`
  headline closure).
- **G4**: `audit/vacuity.lean` passes; 9 implementer mutants + >=1 reviewer
  independent mutant all killed; stdlib crosscheck PASS with sabotage detection;
  axioms within whitelist.
- **G5**: `bash scripts/verify.sh` exit 0; append-only anchors at G5 only; no
  unrelated dirty files swept into commits; no external publication/metadata
  changes.

## Falsifier decision node

| Trigger | Decision |
| --- | --- |
| **F1** — live re-check finds existing Lean 4 mechanized four-phase bundled-data req/ack capture-safety/guard-adequacy artifact | **Abort as DUPLICATE** and retract novelty claim. |
| **F2** — contract/result collapses to probe 5-case one-step invariant, payload-stability leaf, constructor contradiction, or vacuous `ack = false` witness without exact 12-state reachability/phase-order/determinism/active stability/weakened guard counterexample/non-vacuous `ack = true` endpoint | **STOP and KILL**; do not freeze a weak wrapper. |
| **F3** — needs frozen edit, namespace collision, or out-of-scope analog timing/metastability/full async circuit/RTL/synthesis/liveness/fairness/SVA/Tangram claim | **Stop and escalate**; scope violation. |
| **F4** — missing/vacuous witnesses (no `ack = true` endpoint / no 12-state reachability / no weakened counterexample), mutant kill failure, crosscheck/sabotage failure, axiom outside whitelist | **Kill/fix**. |
| **F5** — overclaim or unapproved publication/metadata change | **Revise/kill**. |
| **F6** — cannot close frozen statement without weakening it | Report `STUCK`/KILL; never weaken. |
| **F7** — liveness/fairness re-evaluated as required | Out of scope; require separate RFC/Gate 1 with infinite-trace/fairness semantics. |
| None fires | Proceed to Stage 3 implementation/audit → G5. |

## X-step / non-claims

**Explicit non-claims** (also `contract.json#non_claims`): no mathematical
novelty (REFORMALIZATION / artifact-library extension); **safety-only /
finite-trace scope**, no fairness/liveness/deadlock-freedom/progress/
termination/completion; no analog delay lines, wire capacitance, metastability,
synchronizers, bundled-data timing margins, electrical timing, C-elements or
physical async circuit; no full async circuit/RTL/netlist/Yosys/synthesis/
hardware-description refinement; no SVA/SystemVerilog; no Tangram/handshake
circuit compiler correctness; payload is one Boolean bit (no multi-bit/arbitrary
width); no reset origin/initialization; no clock-domain crossing modeling; no
frozen-definition edit or Gate 1 RFC; no unrelated dirty main-tree files or
#112/#114/#123/#124/#126 files/worktrees touched; no external publication or
artifact-v1.6/Zenodo/alphaXiv metadata change without explicit user approval.

## Honest scope

One new additive pure-prelude Lean module
`SilicaMine/Protocol/AsyncHandshake.lean` defining a Boolean atomic-event
four-phase bundled-data request/acknowledge event-trace model and proving its
safety-only finite-trace API — arbitrary-trace capture safety, exact 12/16
state reachability, phase/event-order correspondence, determinism, in-flight
trace payload stability, trace append closure, explicit weakened-relation
`setData`-guard-necessity counterexample, and non-empty concrete 5-event and
`ack = true` endpoint witnesses — with a stdlib exact crosscheck,
implementer/independent mutants, 12-state vacuity witness and axiom audit.
**No mathematical novelty**; bounded negative prior-art evidence only; no
liveness/fairness claim; no external publication.

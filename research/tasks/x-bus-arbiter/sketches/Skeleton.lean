import SilicaMine.Spec.XStickyLatency

/-!
# G2 skeleton for `x-bus-arbiter` (issue #95, bus-arbitration boundary × X)

Status: **G2 typecheck sketch only — no G3 proof exists yet.** The frozen
signatures from `contract.json` are reproduced verbatim with intentionally
open `by sorry` bodies. This file lives outside `SilicaMine/` in
`research/tasks/x-bus-arbiter/sketches/` so an open proof never pollutes the
production build; the closed module will be
`SilicaMine.Spec.XBusArbiter` (Stage 3).

Frozen imports reused verbatim (never redefined): `XState`, `xStep`, `xDet`,
`xReset` from `SilicaMine.Spec.StatefulXDetector` (#53); `XStateW`,
`SkidInput4W`, `xStepW` from `StatefulXDetectorWidth` (#67); `xTopObs`,
`xFreeStreamSpec`, `xTopObs_reg_x_eq_one` from `XStickyLatency` (#73); and
`SeqCircuit` / `LatencyRefines` / `StreamSpec` from `SilicaMine.Core`.

The seed's warning is respected: this is NOT a one-step request-sampling
re-skin and NOT a CDC `resolve` rename.  The new module freezes a genuine bus
arbitration / backpressure finite-state machine with independent state
variables `reqLatch` (pending/sampled request register), `grant` (registered
in-flight grant vector over frozen `XStateW N`), `inFlight` (transaction
flight flag) and `ptr` (round-robin pointer).  The new transition that frozen
`xStep` does not have is tainting a known in-flight grant `.one` -> `.x` when
the granted requester withdraws or changes its request while stalled.  Once a
grant cell is `.x`, no known retire can clear it and it persists for every
input stream and cycle count.  An all-known bus witness stream (no `.x`
input) yields a headline sub-unity `LatencyRefines` obstruction against the
frozen transported X-free ideal.
-/

set_option autoImplicit false

namespace SilicaMine.Spec.Skeleton

open SilicaMine.Protocol
open SilicaMine.Core
open SilicaMine.Spec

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

/-! ## Frozen theorem signatures (bodies open at Stage 2) -/

-- L1: backpressure holds grant while reqLatch updates (state separation) -----

/-- Under backpressure (`ready = .zero`) with a stable granted request, an
in-flight transaction keeps its grant vector and `inFlight`, while `reqLatch`
independently takes the sampled input request (including changes to
non-granted requesters). -/
theorem bus_backpressure_holds_grant (N : Nat)
    (s : BusState N) (i : BusInput N)
    (hmode : s.inFlight = true) (hready : i.ready = .zero)
    (hstable : ∀ j, (s.grant j).reg = .one → i.req j = .one) :
    (busStep N s i).inFlight = true ∧
    (busStep N s i).grant = s.grant ∧
    (busStep N s i).reqLatch = i.req := by
  sorry

-- L2: stalled withdrawal taints known grant to .x (new transition leaf) ------

/-- A stalled (`ready != .one`) in-flight known `.one` grant whose requester
withdraws/changes (request not `.one`) is tainted from known `.one` to `.x`.
This known -> `.x` transition is absent from frozen absorbing `xStep`. -/
theorem bus_request_withdrawal_taints_inflight (N : Nat)
    (s : BusState N) (i : BusInput N) (j : Fin N)
    (hmode : s.inFlight = true) (hready : i.ready ≠ .one)
    (hgrant : (s.grant j).reg = .one) (hwithdraw : i.req j ≠ .one) :
    ((busStep N s i).grant j).reg = .x := by
  sorry

-- L3: seed first lemma — forall-input multi-cycle X persistence ---------------

/-- **Seed first lemma `bus_x_sticky_persistence`.**  Once grant component `j`
holds `.x` at any cycle of any run of the bus circuit, it still holds `.x`
for every input stream and every `k` cycles later.  Proved via the bus
state invariant (an x-grant is in flight and cannot retire; non-retiring
taint preserves x) over the phase/backpressure/request branches, not by
pointwise frozen `xStepW` re-application. -/
theorem bus_x_sticky_persistence (N : Nat) [NeZero N]
    (inp : Nat → BusInput N) (t k : Nat) (j : Fin N)
    (h : (((busCircuit N).eval inp t) j).reg = .x) :
    (((busCircuit N).eval inp (t + k)) j).reg = .x := by
  sorry

-- L4: unbounded persistence contrast -----------------------------------------

/-- For every bound `B` there is an input stream and a cycle beyond `B` at
which the grant cell is still `.x`. -/
theorem bus_x_unbounded_persistence (N : Nat) [NeZero N] (j : Fin N) (B : Nat) :
    ∃ (inp : Nat → BusInput N) (k : Nat), B < k ∧
      (((busCircuit N).eval inp (2 + k)) j).reg = .x := by
  sorry

-- L5: all-known witness stream persistence to evaluation cycle ----------------

/-- On the explicit all-known stream `busAbortStream j`, grant cell `j` is
`.x` at every evaluation cycle `2 + l` (tainted at cycle 2 by stalled
withdrawal, then persistent). -/
theorem busAbortStream_x_at_eval (N : Nat) [NeZero N] (j : Fin N) (l : Nat) :
    (((busCircuit N).eval (busAbortStream j) (2 + l)) j).reg = .x := by
  sorry

-- L6: ideal-spec companion and definitional-transport lemma -------------------

/-- The frozen transported X-free ideal observes a known bit (observation 0)
at component `j` at cycle 2 on the all-known witness stream. -/
theorem busAbortStream_spec_zero (N : Nat) (j : Fin N) :
    xTopObs j (busFreeStreamSpec j false (busAbortStream j) 2) = 0 := by
  sorry

/-- `busFreeStreamSpec` is the definitional transport of frozen
`xFreeStreamSpec` along `busToSkidInput` (never a redefinition). -/
theorem busFreeStreamSpec_apply (N : Nat) (j : Fin N) (d : Bool)
    (inp : Nat → BusInput N) (t : Nat) :
    busFreeStreamSpec j d inp t =
      xFreeStreamSpec j d (fun n => busToSkidInput (inp n)) t := by
  sorry

-- L7: N = 2 vacuity / non-vacuity witness ------------------------------------

/-- G4/F2 witness at `N = 2`: on `busAbortStream 0`, grant cell 0 is known
`.one` at cycle 1, then known `.one` -> `.x` at cycle 2; clean requester 1
stays known `.zero`; the state remains in flight with `reqLatch 0 = .zero`
(grant/request separation); the ideal observes 0 while circuit top
observations are 1 at cell 0 and 0 at cell 1. -/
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
  sorry

-- L8: headline latency obstruction --------------------------------------------

/-- **Bus-arbiter / backpressure blind spot.**  For every positive requester
count `N >= 1`, requester `j`, shift `l` and `ε < 1`, `LatencyRefines` fails
against the frozen transported X-free ideal: on the explicit all-known
withdrawal/backpressure witness stream the circuit observes 1 at `2 + l`
while the ideal observes 0 at cycle 2, so the gap is exactly 1 and `1 <= ε`
contradicts `hε`. -/
theorem busArbiter_blocks_latencyRefines (N : Nat) [NeZero N]
    (j : Fin N) (l : Nat) {ε : ℝ} (hε : ε < 1) :
    ¬ LatencyRefines (xTopObs j) ε l (busCircuit N)
      (busFreeStreamSpec j false) := by
  sorry

end SilicaMine.Spec.Skeleton

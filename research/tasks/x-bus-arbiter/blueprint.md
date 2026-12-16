# Blueprint — `x-bus-arbiter` (issue #95, bus-arbitration / backpressure boundary × X)

New module (Stage 3): `SilicaMine/Spec/XBusArbiter.lean`, importing
`SilicaMine.Spec.XStickyLatency` (frozen #73), which transitively supplies
`XState`, `xStep`, `xDet`, `xReset`, `XStateW`, `SkidInput4W`, `xStepW`,
`FourState`, `SkidInput4`, `xTopObs`, `xFreeStreamSpec`,
`xTopObs_reg_x_eq_one`, `SeqCircuit`, `LatencyRefines`, `StreamSpec` and the
frozen value layer. Nothing frozen is edited, redefined or restated. The
seed's warning is respected: this is NOT a one-step request-sampling re-skin
and NOT a CDC FIFO `resolve` rename; the model has a genuine bus FSM with
independent `reqLatch`, `grant`, `inFlight` and `ptr` state and a new
known → `.x` stalled-withdrawal taint transition. The CDC FIFO backup
candidate B1 is not mixed in.

The G2 skeleton (`sketches/Skeleton.lean`, namespace
`SilicaMine.Spec.Skeleton`) typechecks with `set_option autoImplicit false`
(exit 0, `sorry` warnings only; 2026-12-16). The Stage 3 module uses namespace
`SilicaMine.Spec`. A Stage 2 feasibility probe in `/tmp/opencode/BusProbe.lean`
(not committed) closed all nine frozen statements with exit 0, using an
internal `stickyInv` invariant and scan lemmas described below.

## Public claim

A bus-arbitration / backpressure state machine over frozen `XStateW N`
separates a pending-request register `reqLatch` from the registered in-flight
grant vector `grant` (plus `inFlight` and round-robin pointer `ptr`); under
backpressure it holds the grant while `reqLatch` updates independently; a
stalled in-flight known `.one` grant whose requester withdraws/changes is
tainted known `.one` → `.x` (a new transition absent from frozen absorbing
`xStep`); a grant containing `.x` can never retire safely and every grant
cell `.x` persists for every input stream and every later cycle (`∀ inp t k`);
and against the frozen transported X-free ideal the explicit all-known
withdrawal/backpressure witness stream blocks every sub-unity `LatencyRefines`
claim with observation gap exactly 1.

## Lemma DAG (leaf-first)

```
L0  defs (new module only, importing XStickyLatency)
      structure BusInput N := { req : Fin N → FourState, ready : FourState }
      structure BusState N := { reqLatch : Fin N → FourState,
                                grant : XStateW N, inFlight : Bool, ptr : Nat }
      def zeroGrantX N := fun _ => { reg := .zero, underRst := false, muxX := false }
      def scanReq N req p k : Option (Fin N)         -- cyclic scan, first req ≠ .zero
        (if h : p % N < N then
           if req ⟨p % N, h⟩ = .zero then scanReq N req (p + 1) k
           else some ⟨p % N, h⟩
         else none)
      def busFindGrant N p req := scanReq N req p N
      def busNextPtr N p sel := match sel with
        | some j => (j.val + 1) % N | none => p % N
      def latchGrant N sel req := fun k => match sel with
        | none => known zero
        | some j => if k = j then
            { reg := if req j = .one then .one else .x,
              underRst := false, muxX := false } else known zero
      def grantUnknownB g := decide (∃ k : Fin N, (g k).reg = .x ∨ (g k).reg = .z)
      def taintGrant g req := fun j => match (g j).reg with
        | .x => g j
        | .one => if req j = .one then g j
                  else { reg := .x, underRst := false, muxX := false }
        | .zero => g j
        | .z => g j
      def busInit N := reqLatch all zero, grant zeroGrantX N,
                       inFlight false, ptr 0
      def busStep N s i :=
        if s.inFlight then
          if i.ready = .one ∧ grantUnknownB s.grant = false then
            retire: reqLatch := i.req, grant := zeroGrantX N,
                    inFlight := false, ptr := s.ptr
          else
            stay flight: reqLatch := i.req, grant := taintGrant s.grant i.req,
                         inFlight := true, ptr := s.ptr
        else
          let sel := busFindGrant N s.ptr i.req
          idle latch: reqLatch := i.req, grant := latchGrant N sel i.req,
                      inFlight := sel.isSome,
                      ptr := match sel with
                            | some _ => busNextPtr N s.ptr sel | none => s.ptr
      def busCircuit N : SeqCircuit (BusState N) (BusInput N) (XStateW N)
        init := busInit N ; next := fun s i => busStep N s i ; out s := s.grant
      def busToSkidInput i := fun j =>
        { inValid := i.req j, inData := i.req j, outReady := i.ready }
      def busFreeStreamSpec j d :=
        fun inp t => xFreeStreamSpec j d (fun n => busToSkidInput (inp n)) t
      def busAbortStream j := cycle 0 j .one/ready .one; cycle 1 all req .zero
        ready .zero; cycles >= 2 j .one/ready .one (all-known, no input .x)
      (frozen reused verbatim: FourState / XState / xStep / xDet / XStateW /
       SkidInput4W / xStepW / xTopObs / xFreeStreamSpec /
       xTopObs_reg_x_eq_one / SeqCircuit / LatencyRefines / StreamSpec)
    |
internal scan lemmas (needed for witness computation, not contract theorems)
      scanReq_eq_none : scanReq N req p k = none ↔
        ∀ m < k, req ⟨(p + m) % N, _⟩ = .zero
      scanReq_some_spec : scanReq N req p k = some j → req j ≠ .zero ∧
        ∃ m < k, j.val = (p + m) % N
      busFindGrant_abort : busFindGrant N 0 (fun k =>
        if k = j then .one else .zero) = some j
    |
L1  bus_backpressure_holds_grant                         (state separation)
      inFlight = true → ready = .zero →
      (∀ j, (s.grant j).reg = .one → i.req j = .one) →
      next inFlight = true ∧ next grant = s.grant ∧ next reqLatch = i.req
      proof: retire condition false since ready ≠ .one; non-retire branch is
      taintGrant; funext j and cases on (s.grant j).reg; `.one` stable by
      hstable, other constructors held. reqLatch := i.req directly.
    |
L2  bus_request_withdrawal_taints_inflight              (new transition leaf)
      inFlight = true → ready ≠ .one → (s.grant j).reg = .one →
      i.req j ≠ .one → next grant j reg = .x
      proof: retire false by ready ≠ .one; unfold taintGrant at j with
      hgrant=.one and hwithdraw; if_neg → x. Shows known→.x generation
      absent from frozen absorbing xStep.
    |
internal invariant / persistence lemmas
      stickyInv s := ∀ j, (s.grant j).reg = .x → s.inFlight = true
      stickyInv_init : holds for busInit (grant all known zero)
      stickyInv_step : preserved across idle branch (latchGrant x only when
        sel=some => inFlight=true; none => zero) and in-flight branch
        (retire clears to zero and sets inFlight false; non-retire sets
        inFlight true)
      stickyInv_step_x : stickyInv s → (s.grant j).reg = .x →
        next grant j reg = .x  (x witness makes grantUnknownB=true, so
        retire condition false; taintGrant preserves .x)
      busCircuit_inv via SeqCircuit.invariant_holds
      busCircuit_step_x : eval x at t -> eval x at t+1
    |
L3  bus_x_sticky_persistence                            (seed first lemma)
      ∀ inp t k j, eval inp t j reg = .x → eval inp (t+k) j reg = .x
      proof: induction k using busCircuit_step_x; NOT pointwise frozen
      xStepW re-application: the invariant is over the new bus phase/retire
      branches and taintGrant hold/taint semantics.
    |
L4  bus_x_unbounded_persistence
      ∀ B, ∃ inp k, B < k ∧ eval inp (2+k) j reg = .x
      proof: corollary of L5 with inp := busAbortStream j, k := B+1.
    |
L5  busAbortStream_x_at_eval
      ∀ l, eval (busAbortStream j) (2+l) j reg = .x
      proof: step 0 idle latches known .one grant j via busFindGrant_abort
      and latchGrant; step 1 inFlight true, ready=.zero => retire false;
      taintGrant with grant j=.one, req j=.zero => x at cycle 2; then L3
      at t=2, k=l.
    |
L6a busAbortStream_spec_zero
      xTopObs j (busFreeStreamSpec j false (busAbortStream j) 2) = 0
      proof: unfold busFreeStreamSpec / xFreeStreamSpec / xTopObs / xDet /
      busToSkidInput / busAbortStream; cycle 2 request j is known .one =>
      ideal reg known .one, underRst false, muxX false => xDet cst => 0.
    |
L6b busFreeStreamSpec_apply
      busFreeStreamSpec j d inp t = xFreeStreamSpec j d
        (fun n => busToSkidInput (inp n)) t
      proof: rfl (definitional transport; never a redefinition).
    |
L7  bus_x_nonvacuous                                   (G4/F2 witness, N=2)
      ∃ inp : Nat → BusInput 2,
        eval inp 1 0 reg = .one ∧ eval inp 2 0 reg = .x ∧
        eval inp 2 1 reg = .zero ∧ run inp 2 inFlight = true ∧
        run inp 2 reqLatch 0 = .zero ∧
        xTopObs 0 (busFreeStreamSpec 0 false inp 2) = 0 ∧
        xTopObs 0 (eval inp 2) = 1 ∧ xTopObs 1 (eval inp 2) = 0
      proof: witness busAbortStream 0; L5 at l=0 for x, direct step-0/step-1
      evaluation for .one/.zero/inFlight/reqLatch, L6b+L6a for spec,
      frozen xTopObs_reg_x_eq_one for target 1; clean neighbour full state
      `{ reg := .zero, underRst := false, muxX := false }` from latchGrant
      and taintGrant gives xTopObs = 0.
    |
L8  busArbiter_blocks_latencyRefines                        (headline)
      ∀ N≥1 j l ε<1, ¬ LatencyRefines (xTopObs j) ε l
        (busCircuit N) (busFreeStreamSpec j false)
      proof: bound at (busAbortStream j, t=2): circuit obs at 2+l is 1
      (frozen xTopObs_reg_x_eq_one + L5), ideal obs at 2 is 0 (L6a);
      gap 1 ≤ ε contradicts hε by norm_num + linarith.
```

Frozen lemmas consumed (grep-verified in source): `xTopObs` /
`xFreeStreamSpec` / `xTopObs_reg_x_eq_one` (XStickyLatency:54,60,102),
`XState` / `xStep` / `xDet` (StatefulXDetector:28,52,76), `XStateW` /
`SkidInput4W` / `xStepW` (StatefulXDetectorWidth:28-32), `SeqCircuit.eval` /
`run` / `invariant_holds` (Core/Circuit:12-34), `LatencyRefines` /
`StreamSpec` (Core/LatencyRefinement:44,52), `FourState` / `SkidInput4`
(XFreeRefinement:24,157). Frozen `xStep` is `.x`-absorbing and never generates
`.x` from known input, so it is NOT used for withdrawal taint; it is only
referenced as substrate/contrast. Any Stage 3 attempt to route withdrawal
taint through frozen `xStep` triggers F1.

## Decision nodes (falsifier-tied)

- **After L2/L3 (G3 mid-check):** do all three standalone F1 contents survive:
  backpressure separation (`bus_backpressure_holds_grant`), withdrawal taint
  (`bus_request_withdrawal_taints_inflight`), and forall-input multi-cycle
  persistence (`bus_x_sticky_persistence` via `stickyInv`, not pointwise
  `xStepW`)? If the model collapses to one-step request sampling / pointwise
  frozen re-application, or fewer than two survive → F1 kill/escalate.
- **After L7:** faithfulness/vacuity self-check at N=2 — target grant 0 known
  `.one` at cycle 1 → `.x` at cycle 2 via all-known withdrawal/backpressure,
  clean requester 1 `.zero`, inFlight true, reqLatch 0 `.zero`, ideal 0,
  circuit top 1/0; missing witness → F2 stop.
- **After L8:** headline witness must be the all-known `busAbortStream j`
  (no input `.x`); gap 1 at t=2; no CDC FIFO `resolve` mixing, no #85/#87/#89/
  #90 re-skin, no resolution-after-window or fairness claim. Else escalate
  (F3) or abort on live-found duplicate.
- **Any point:** if a step needs an off-limits edit, a redefinition of
  `xTopObs`/`xFreeStreamSpec`, a new pin/cost API, a non-definitional weakening
  of `busFreeStreamSpec`, or full Verilog X / physical timing semantics →
  F3 stop and escalate.

## G3 plan

1. Create `SilicaMine/Spec/XBusArbiter.lean` with L0–L8 in DAG order;
   close each lemma before moving up (leaf-first; `lake build
   SilicaMine.Spec.XBusArbiter` per layer; module-level builds only, never
   full `lake build`; sequential rebuild only if memory pressure requires).
2. Zero `sorry`/`admit`/custom axiom; escalation after 3 stalled retries on
   one lemma (`STUCK: <file> <lemma> <error>`).
3. Wire anchors: one import line at EOF of `SilicaMine.lean`, one
   `#print axioms` block at EOF of `scripts/check_axioms.lean` (append
   sequentially after any other task anchor). No frozen file edited.

## G4 plan

1. `audit/vacuity.lean`: instantiate N=2 via `bus_x_nonvacuous` /
   `busAbortStream 0` showing cycle-1 known `.one` grant -> cycle-2 known→`.x`
   withdrawal taint, clean requester 1 `.zero`, inFlight true, reqLatch zero,
   ideal observation 0, top observations 1/0; also instantiate
   `bus_request_withdrawal_taints_inflight`, `bus_backpressure_holds_grant`
   on a non-vacuous state, and multi-cycle persistence at 2+l beyond bound B.
2. Mutants (4 targets in contract.json): no withdrawal taint, backpressure
   overwrite/no hold, retire ignores unknown grant (clears `.x`), frozen
   reqLatch — each must FAIL `lake env lean`; plus ≥1 reviewer `indep_*.lean`
   mutant authored from the contract only.
3. `scripts/crosscheck/x-bus-arbiter.py`: exact-arithmetic (fractions)
   Python standard-library re-implementation of FourState / XState / bus FSM
   and trajectory checks at N=2 and N=3 over all-known/adversarial streams,
   unbounded persistence checkpoints, observation gap 1 for ε=1/2,9/10;
   sabotage variants corresponding to all four mutants must fail; ends with
   `Checker.finish()` emitting JSON report.
4. Axiom audit vs `[propext, Classical.choice, Quot.sound]`; independent
   faithfulness review (bus FSM genuine, known→`.x` withdrawal taint not
   absorbing `xStep` re-skin, backpressure hold/reqLatch separation,
   warn: no CDC FIFO/#73/#85/#87/#89/#90 re-skin, no full Verilog X/fairness/
   resolution-after-window/physics claims).

## G5 plan

Merge to main; `bash scripts/verify.sh` exit 0; record module SHA-256 in
`research/logs/proof_log.jsonl`; refresh indexes/dashboard via controller
(this Stage 2 task builds no index, touches no ledger, and does not touch the
other process's uncommitted `docs/paper_radar.md`, `research/seeds.jsonl`,
`research/logs/auto_refill.jsonl`). Keep corpus counts 972/1629/90 intact.

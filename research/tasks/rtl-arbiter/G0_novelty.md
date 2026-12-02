# G0 novelty check: `rtl-arbiter` — RTL link for the 4-requester round-robin arbiter

- **Task id**: `rtl-arbiter` (issue #38)
- **Date**: 2026-12-02
- **Source**: issue #38, Stage-1 survey comment
  (`https://github.com/kyama17/SilicaMine/issues/38#issuecomment-7334154812`)
- **Artifacts**: `rtl/rr_arbiter.sv`, `SilicaMine/Protocol/RoundRobinArbiter.lean`,
  `SilicaMine/Spec/Rtl.lean`, `SilicaMine/Spec/RtlSkid.lean`,
  `SilicaMine/Spec/RtlSyncFifo.lean`, `scripts/rtl_cosim.py`,
  `rtl/tb/tb_rr_arbiter.sv`

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION** (engineering / artifact): an RTL-to-abstract link, not a new mathematical theorem |
| Duplicate? | **No direct external hit.** The local registry says `SIMILAR_EXISTS` because the abstract `proto_rr_arbiter` and the existing RTL links are registered targets; it is not `ALREADY_MINED` or `IN_PROGRESS`. |
| Proceed to Stage 3? | **Yes**, hand transcription at `N_REQ = 4` (Lean `N = 3`), with the scope below |
| Claim | The RTL transition of `rtl/rr_arbiter.sv` is kernel-equal to `arbiterStep 3`, plus four RTL-level corollaries |
| Why it is a contribution | The **link** from a loop-unrolled, pointer-carrying, registered-output SV block to the independently proved `arbiterCircuit 3`; the abstract theorems already exist |

The value is the **certainty of the link**, not the size of a new theorem.
`N_REQ = 4` is the only instance claimed.  The generated Yosys route is out of
scope (section 7).

## 2. Query log

Local registry:

```
python3 scripts/mine_map.py check "rr_arbiter RTL link round-robin arbiter" --external
Verdict: SIMILAR_EXISTS (exit 12)
Related / reusable targets:
  proto_rr_arbiter (N-Port Round-Robin Arbiter) @ main
  spec_rtl_skid, spec_yosys_skid, spec_yosys_skid_param, spec_yosys_fifo_param,
  spec_fifo_depth_harness, spec_rtl_sync_fifo, spec_rtl_template
```

This is the expected local overlap: the abstract model and the RTL-link
template are inputs, not the claimed result.  No task named `rtl-arbiter`
exists.

Live sources (2026-12-02):

| Query | Result |
| --- | --- |
| OpenAlex `RTL to Lean translation verification` | Rtl2lean `10.48550/arxiv.2607.16855`, CircuitProver `10.48550/arxiv.2607.27259`, QiMeng-TheoremV `10.48550/arxiv.2611.36857` |
| OpenAlex `round-robin arbiter formal verification` | Ben Hafaiedh+ 2018 `10.1504/IJCCBS.2018.096193`, Li+ 2011 `10.1109/ICCD.2011.6081383`, Ben Slimane+ 2017 `10.1109/MDAT.2017.2713352`, NoC starvation 2021 `10.1007/978-981-16-6940-8_9` |
| OpenAlex `Lutsig CompCert Verilog` / `CIRCT formal semantics` | Lutsig `10.1145/3437992.3439916`, K-CIRCT `10.1145/3849806` |
| OpenAlex `arbiter RTL refinement theorem prover` | no RTL→independent abstract-model link; hits are model checking, abstract interpretation and Coq hardware semantics |
| GitHub code search `rr_arbiter language:Lean` | **0** results |
| GitHub code search `round_robin arbiter language:Lean` | **1** result: `Verilean/sparkle` `Sparkle/Verification/ArbiterProps.lean` (2-client pure FSM, no RTL) |

Reproduced local experiments:

```
# Yosys 0.33: the checked-in RTL does not parse
read_verilog -sv rtl/rr_arbiter.sv
rtl/rr_arbiter.sv:29: ERROR: syntax error, unexpected TOK_INT   # int'(ptr_q)

# Value-equivalent /tmp copy: (int'(ptr_q) + m) -> (ptr_q + m)
proc; opt_clean; write_json
73 cells total, 28 outside the accepted emitter set:
  $mod 4, $shiftx 4, $shift 7, $neg 7, $or 3, $logic_and 3

# Icarus co-simulation (testbench, N_REQ = 4 and N_REQ = 2)
python3 scripts/rtl_cosim.py --case rr_arbiter
22/22 checks PASS

# Lean feasibility probe (outside the repo, no production module)
lake env lean /tmp/opencode/rr_contract_probe.lean
# one_step, trace, inv and the four corollaries all elaborate;
# headline axioms [propext, Quot.sound]
```

The probe is summarised in the Stage-3 proof hints of `blueprint.md` as the
starting point.  It is not a proof of the SV↔Lean correspondence; it is a proof that the
frozen definitions below are sufficient.

## 3. Prior art and the gap

| Work | What it establishes | Why it does not close the gap |
| --- | --- | --- |
| **Rtl2lean** (2026, `10.48550/arxiv.2607.16855`) | SystemVerilog → Lean execution model, hierarchical theorem generation, lemma reuse | Theorems are about the generated model.  No abstraction map into an independently proved abstract arbiter and no property transfer. |
| **CircuitProver** (2026, `10.48550/arxiv.2607.27259`) | Agentic Lean 4 circuit proofs with a reusable library | Circuit-level correctness.  No RTL→`arbiterCircuit 3` refinement link. |
| **Sparkle** `ArbiterProps.lean` (GitHub, 2026) | 2-client round-robin FSM; mutual exclusion, no spurious grant, progress, starvation freedom, alternation | A **pure 2-client state machine**, not RTL; no 4-requester unrolled scan, no registered grant vector, no link to `Protocol.RoundRobinArbiter`. |
| **Lutsig** (CPP 2021, `10.1145/3437992.3439916`) | Coq formal semantics / compiler for Verilog | Semantics infrastructure.  No arbiter instance and no transfer to an abstract arbiter. |
| **K-CIRCT** (FAC 2026, `10.1145/3849806`) | Layered, composable executable semantics for CIRCT dialects | IR-level semantics.  No RTL arbiter link. |
| **Ben Hafaiedh+ 2018** (`10.1504/IJCCBS.2018.096193`) | Timed-automata model and model checking of a pre-emptive round-robin arbiter | High-level model; not RTL and not an ITP refinement link. |
| **Ben Slimane+ 2017** (`10.1109/MDAT.2017.2713352`) | Formal design/verification of SoC arbitration (TDMA / RR) | Model checking and design methodology. |
| **Li+ 2011** (`10.1109/ICCD.2011.6081383`) | Enhanced STE symbolic execution of an RR arbiter | Bounded / symbolic simulation; no kernel-checked link. |
| **Fairisle** (Coq, 2005) | Design-side round-robin specification | Not an RTL→abstract-model link. |
| **ProEm** (GitHub, 2026) | Lean abstract `fair` plus SymbiYosys PDR on the RTL | The abstract model and the RTL are separate; no kernel-checked equality between them. |
| **Commercial formal** (JasperGold / VC Formal / Questa FPV, GB2546603A) | Assertion and model checking of arbiters | No ITP transfer; bounded or property-specific. |
| **Local** `Protocol.RoundRobinArbiter` | 21 Lean declarations (19 content theorems + 2 `[simp]` definition projections) at `∀ N` | This is the frozen abstract target, not the RTL link. |
| **Local** `Spec.RtlSkid`, `Spec.RtlSyncFifo`, Yosys links | Three existing RTL-link instances | The arbiter is the third block shape: loop expansion + rotating pointer + registered output. |

**Gap**: no kernel-checked abstraction map from the registered 4-requester RTL
transition system to an independently proved round-robin arbiter, and no
transfer of the arbiter's four headline interface properties to the RTL
trajectory.  The abstract theorems are not new; the link and the RTL-level
statements are.

## 4. Frozen claim and scope

The full signatures are in `contract.json`.  The frozen module is
`SilicaMine/Spec/RtlArbiter.lean` (created at Stage 3):

```lean
structure RtlArbiterState where
  ptr : Fin 4
  grant : Fin 4 → Bool

def rtlArbiterStep (s : RtlArbiterState) (i : ArbInput) : RtlArbiterState
def rtlArbiterOut (s : RtlArbiterState) : ArbOutput
def rtlArbiterAbs (s : RtlArbiterState) : ArbState
def rtlArbiterInv (s : RtlArbiterState) : Prop
```

`RtlArbiterState` is 2 pointer bits + 4 grant bits = **64 states**;
`ArbInput.req` is 4 bits = **16 inputs**.  `rtlArbiterStep` is the unrolled
`always_comb` written as a pure function followed by the nonblocking register
update; `rtlArbiterOut` is the Moore output `grant`; `rtlArbiterAbs` maps into
`Protocol.ArbState` at Lean `N = 3`; `rtlArbiterInv` is the grant-shape
predicate.

### 4.1 Headline (no invariant hypothesis)

```lean
theorem rtlArbiter_one_step (s : RtlArbiterState) (i : ArbInput) :
    rtlArbiterAbs (rtlArbiterStep s i) = arbStep 3 (rtlArbiterAbs s) i
```

The equality is **total on all 64 states and all 16 inputs**.  This is not a
guess: the RTL overwrites both `ptr` and `grant` from the old `ptr` and `req`,
and the abstract `arbStep` does the same.  The Stage-1 probe compiled this
statement without an `inv` hypothesis; the Stage-2 probe re-compiled it with the
exact contract names.  If a counterexample is found at Stage 3, the fallback is
the `inv`-relative form

```lean
theorem rtlArbiter_one_step (s : RtlArbiterState) (i : ArbInput)
    (h : rtlArbiterInv s) : ...
```

but that fallback is **not** the contract and must be justified by exhibiting
the reachable counterexample, not by convenience.

### 4.2 Trace, output and invariant transfer

```lean
theorem rtlArbiterAbs_init :
    rtlArbiterAbs rtlArbiterInit = (arbiterCircuit 3).init

theorem rtlArbiter_trace (inp : Nat → ArbInput) (t : Nat) :
    rtlArbiterAbs (rtlArbiterRun inp t) = (arbiterCircuit 3).run inp t

theorem rtlArbiter_out_eq (s : RtlArbiterState) :
    rtlArbiterOut s = arbOut (rtlArbiterAbs s)

theorem rtlArbiter_output (inp : Nat → ArbInput) (t : Nat) :
    rtlArbiterOut (rtlArbiterRun inp t) = (arbiterCircuit 3).eval inp t

theorem rtlArbiterInv_init : rtlArbiterInv rtlArbiterInit
theorem rtlArbiterInv_step (s : RtlArbiterState) (i : ArbInput) :
    rtlArbiterInv (rtlArbiterStep s i)
theorem rtlArbiterInv_holds (inp : Nat → ArbInput) (t : Nat) :
    rtlArbiterInv (rtlArbiterRun inp t)
theorem rtlArbiterInv_iff_grantShape (s : RtlArbiterState) :
    rtlArbiterInv s ↔ GrantShape (rtlArbiterAbs s)
theorem rtlArbiter_inv (inp : Nat → ArbInput) (t : Nat) :
    rtlArbiterInv (rtlArbiterRun inp t)
```

`rtlArbiterInv` is

```lean
s.grant = (fun _ => false) ∨
  ∃ j : Fin 4, s.grant = fun k => decide (k = j)
```

i.e. "all-zero or exactly one-hot".  It holds on **20/64** states
(4 pointers × 5 grant words), includes the init state, and is preserved by
every step.  The other 44 states have at least two grant bits and are genuinely
unreachable.  The invariant is **not** used by the one-step/trace proofs; it is
the `Rtl.inv` field and the bridge to the abstract `GrantShape`.

### 4.3 Exactly four RTL corollaries

Only these four abstract headline theorems are transported.  The RTL names are
new statements over `rtlArbiterRun` / `rtlArbiterOut`:

```lean
theorem rtlArbiter_onehot0 (inp : Nat → ArbInput) (t : Nat) (i j : Fin 4)
    (hi : (rtlArbiterOut (rtlArbiterRun inp t)).grant i.val = true)
    (hj : (rtlArbiterOut (rtlArbiterRun inp t)).grant j.val = true) :
    i = j

theorem rtlArbiter_grant_implies_req (inp : Nat → ArbInput) (t : Nat) (i : Fin 4)
    (h : (rtlArbiterOut (rtlArbiterRun inp (t + 1))).grant i.val = true) :
    (inp t).req i.val = true

theorem rtlArbiter_work_conserving (inp : Nat → ArbInput) (t : Nat)
    (h : ∃ i : Fin 4, (inp t).req i.val = true) :
    ∃ j : Fin 4, (rtlArbiterOut (rtlArbiterRun inp (t + 1))).grant j.val = true

theorem rtlArbiter_starvation_free (inp : Nat → ArbInput) (i : Fin 4)
    (hreq : ∀ t, (inp t).req i.val = true) :
    ∃ t, t ≤ 5 ∧ (rtlArbiterOut (rtlArbiterRun inp t)).grant i.val = true
```

The bound `5` is `N + 2` at `N = 3`.  **No other abstract declaration is
claimed.**  In particular, `scanFrom_*`, `findGrant_*`, `arbRun_ptr`,
`ptrRunFrom_*`, `arbEval_succ_grant`, `grantShape_init/step/holds`,
`mod_add_mod_left`, `step_mod_eq`, `eventual_grant_from`,
`arbiterCircuit_next/out` are **not** counted as RTL corollaries.  Some are
proof dependencies; none is a claim.

## 5. Are the four genuinely RTL statements?

They are genuinely **RTL-level statements** in the sense that each quantifies
over `rtlArbiterRun` and the RTL output `rtlArbiterOut`, uses `Fin 4` (the 2-bit
index space), and is not stated over `arbiterCircuit 3`.  They are not new
mathematics: each is a transport corollary of the corresponding abstract
theorem through `rtlArbiter_output`/`rtlArbiter_trace`.

What each adds beyond a bare restatement:

| Corollary | What the RTL statement adds |
| --- | --- |
| `rtlArbiter_onehot0` | The 4-bit registered output is at most one-hot at every cycle.  This is an output-shape statement on the RTL state, not a property of the abstract `mkGrant` API. |
| `rtlArbiter_grant_implies_req` | A grant observed at cycle `t+1` implies the request was asserted at cycle `t`: the **registered-output timing** is part of the statement, not hidden in the abstract `eval` indexing. |
| `rtlArbiter_work_conserving` | A pending request at `t` produces a grant at `t+1`; the one-cycle register delay is explicit and the witness is a `Fin 4`. |
| `rtlArbiter_starvation_free` | A continuously asserted `Fin 4` requester is granted within 5 RTL cycles, on the RTL pointer trajectory. |

The honest summary is: **new statements, old mathematics**.  The paper must say
this; the four are the interface the link exposes, not four new theorems about
round-robin arbitration.

## 6. Falsifier and kill criterion

**Falsifier** (what would show the claim is not new / not true):

1. A state/input pair in the 64×16 table where the one-step equality fails, or
   an RTL transition that only matches under an invariant (then the headline is
   wrong as stated).
2. The four corollaries cannot be stated without changing a frozen definition
   (`Protocol.RoundRobinArbiter`, `Spec.Rtl`, `Core.Circuit`,
   `Protocol.ValidReady`, or `rtl/rr_arbiter.sv`).
3. A prior work already has a kernel-checked RTL→abstract round-robin arbiter
   link; then the contribution collapses to a re-instance and the task is
   re-scoped or killed.
4. The invariant is vacuous (it excludes the init state or every reachable
   state); then the `Rtl` packaging is fake.

**Kill criterion**:

- one-step fails on any of the 64×16 pairs and no faithful `inv` repairs it;
- `rtlArbiterInv` has fewer than the known reachable states (init, all
  one-hot-grant states, all-zero grants) or is not preserved;
- the four corollaries reduce to `rfl` with no RTL-level content (they do not:
  all use `rtlArbiter_trace`/`rtlArbiter_output`);
- a direct prior-art hit is found.

The Stage-1 falsifier about the generated route already fired: the checked-in
RTL does not parse in Yosys 0.33, and the patched JSON has 28/73 cells outside
the accepted set.  That is why the generated route is **out of scope**, not a
reason to kill the hand-transcription task.

## 7. Non-claims

- **`N_REQ = 4` only** (Lean `N = 3`); no `∀ N`, no `N_REQ = 2` Lean model.
  The testbench's `N_REQ = 2` instance is evidence only.
- **Generated route out of scope**: the checked-in `rtl/rr_arbiter.sv` does not
  parse in Yosys 0.33 (`int'(ptr_q)`); a value-equivalent patch yields 73
  cells, 28 outside the accepted emitter set (`$mod` 4, `$shiftx` 4, `$shift`
  7, `$neg` 7, `$or` 3, `$logic_and` 3).  No generated-model or emitter claim.
- **The 21 abstract declarations are re-instantiations** of
  `arbiterCircuit 3`.  Only the four headline corollaries in section 4.3 are
  claimed; the other 17 declarations are not.
- **No synthesis or timing claim**: no area, no delay, no clock period, no
  `LatencyRefines`.
- **The manual transcription is the trusted base.**  Icarus co-simulation
  (`22/22` checks) is evidence against transcription errors, not a proof of the
  SystemVerilog ↔ Lean correspondence.
- **No reset sequence**: `rtlArbiterInit` is the post-reset state; the
  asynchronous `rst_n` timing is outside the model.  The step is the
  reset-deasserted `always_ff` body.
- No X/Z, no delays, no hierarchy, no multi-clock semantics.
- No claim that the abstract `Protocol.RoundRobinArbiter` theorems are new.
- No `decide` claim: the 64×16 table is finite and `decide`-able (1024 cases),
  but the headline is proved symbolically; `decide` is not the method and the
  generated route is not used.

## 8. Confirmations and corrections to the Stage-1 comment

Confirmed exactly:

- Yosys 0.33 rejects `rtl/rr_arbiter.sv:29` with `unexpected TOK_INT`.
- The patched `/tmp` copy gives 73 cells and the same 28 outside the accepted
  set (`$mod` 4, `$shiftx` 4, `$shift` 7, `$neg` 7, `$or` 3, `$logic_and` 3).
- `RtlArbiterState` is 6 bits / 64 states; `req` is 16 inputs; the table is 1024
  cases.
- The one-step equality is total (no `inv`), and the invariant has 20/64 states
  including init.
- Co-simulation `rr_arbiter` passes 22/22 at `N_REQ = 4` plus the `N_REQ = 2`
  testbench checks.

Corrections / tightenings:

1. **"21 theorems" is 21 declarations**: 19 content theorems plus two
   definitional `[simp]` projections (`arbiterCircuit_next`,
   `arbiterCircuit_out`).  The paper should say "21 declarations (19 theorems)"
   or "19 theorems + 2 definitional projections".
2. Stage 1 listed `grantShape_holds` / `arbEval_succ_grant` / `arbRun_ptr` as
   transferable.  This contract claims **only the four headline corollaries**;
   those three are proof dependencies, not claimed RTL outputs.  This is a
   deliberate narrowing, not a loss: it keeps the claim to four named
   statements.
3. The Stage-1 probe used `RtlArbState` / `rtlArbStep` / `rtlArbAbs`; the
   contract freezes the issue's names `RtlArbiterState` / `rtlArbiterStep` /
   `rtlArbiterAbs` / `rtlArbiterOut` / `rtlArbiterInv`.  The Stage-2 probe with
   the frozen names compiles.
4. New prior-art item: Sparkle `Sparkle/Verification/ArbiterProps.lean` is a
   2-client pure FSM with safety/liveness/fairness proofs.  It is closer than
   the generic Sparkle entry in Stage 1, but it is neither RTL nor a link, so
   the verdict is unchanged.

## 9. Budget and next gate

- `max_rounds`: 10 Lean/compile retries per lemma cluster.
- `max_wall_min`: 240 minutes for Stage 3.
- G0 exit: this file + `contract.json` + `blueprint.md` + a ledger row.
- G1/G2: freeze the module signatures, typecheck
  `research/tasks/rtl-arbiter/sketches/Skeleton.lean`.
- G3: prove the headline, trace, output, invariant transfer, and the four
  corollaries; `lake build` and `bash scripts/verify.sh`.
- G4: vacuity (concrete states, including `ptr = 3` and all-zero `req`), three
  mutants, independent cross-check, axiom whitelist.

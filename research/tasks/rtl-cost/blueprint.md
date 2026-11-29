# Blueprint: `rtl-cost` — cost-indexed property transfer over the AXI4-Lite write channel

- **Task id**: `rtl-cost` (issue [#9](https://github.com/kyama17/SilicaMine/issues/9))
- **Contract**: [`contract.json`](contract.json), novelty record: [`G0_novelty.md`](G0_novelty.md)
- **Skeleton**: [`sketches/Skeleton.lean`](sketches/Skeleton.lean) (typechecks; two API lemmas already proved)
- **Frozen model**: `SilicaMine/Protocol/Axi4Lite.lean`
  (`sha256 f748d626…`), `SilicaMine/Core/Circuit.lean`, `SilicaMine/Core/LatencyRefinement.lean`
- **Deliverables**: `SilicaMine/Core/CostRefinement.lean`,
  `SilicaMine/Spec/RtlCost.lean`, `audit/{vacuity.lean,mutants/*.lean}`

## 1. What is being proved, in one paragraph

The AXI4-Lite slave commits a write when the address and the data beat are both
available and no B response is outstanding; the B response is registered.  So a
write whose W beat trails the AW beat by `c` cycles costs `1 + c` cycles, not a
constant of the design.  We prove that exact cost (`axi_write_cost_eq`), hence a
sharp WCET for a bounded skew (`axi_write_wcet`, `2` cycles for `c ≤ 1`), and we
prove that **no constant shift `l`** can state this contract against the
cycle-local request specification (`axi_write_no_const_latency`).  The deadline
relation `CostRefines` (`∃ k ≤ D`) can state it, and we prove the instance.  The
pair (impossible in `LatencyRefines`, provable in `CostRefines`) is the claim;
the constants themselves are arithmetic.

## 2. Lemma DAG

```
                      (frozen) Circuit, LatencyRefinement, Axi4Lite
                                        │
                 ┌──────────────────────┴───────────────────────┐
                 │                                              │
   CostRefinement.lean                                   RtlCost.lean
   ├─ def CostRefines                                        ├─ def bObs
   ├─ costRefines_mono                                       ├─ def axiWriteSpec
   └─ costRefines_of_latencyRefines                          ├─ def awFirstStream
                 │                                           │
                 │                              ┌────────────┴───────────┐
                 │                              │                        │
                 │                    axi_write_cost_eq (u, c)   (phase lemmas L1–L4)
                 │                              │
                 │        ┌─────────────────────┼──────────────────────┐
                 │        │                     │                      │
                 │  axi_write_wcet   axi_write_cost_two_attained  axi_write_costRefines
                 │        │                     │                      │
                 │        └──────────┬──────────┘                      │
                 │                   │                                 │
                 └──────────► axi_write_no_const_latency ◄─────────────┘
                                     (headline, contract theorem)
```

Everything below the two API lemmas is a case analysis on the AXI state machine;
nothing depends on new mathematics.

## 3. Proof sketches

### 3.1 Phase lemmas for `awFirstStream a d u c`

`awFirstStream a d u c t` offers `aw.valid = decide (t = u)`,
`w.valid = decide (t = u + c)`, `bready = true`, no reads; data/strobes fixed.
Write `rs := (axi4LiteSlaveCircuit AddrW DataW).run (awFirstStream a d u c)`.
Recall `run 0 = init` and `run (t+1) = axiStep (run t) (inp t)`, and
`eval inp j = out (run j)` with `out.b.valid = bvalid`.

- **L1 (idle prefix)** `j ≤ u → (rs j).awpend = false ∧ (rs j).wpend = false ∧
  (rs j).bvalid = false`.
  Induction on `j`; for `j < u` no beat is valid (`decide (j = u)` is false), so
  `fire` is false and `writeCommit` is false; `bvalidNext` keeps `false`.
  `init` gives the base case (`AxiSlaveState.init`).
- **L2 (captured address)** `u < j → j ≤ u + c → (rs j).awpend = true ∧
  (rs j).wpend = false ∧ (rs j).bvalid = false`.
  Base `j = u+1`: at cycle `u` the AW handshake fires (`awready = !awpend && !bvalid`
  by L1) and, when `c ≥ 1`, the W beat is absent so `writeAvailable` is false and
  `awpendNext = true`.  (When `c = 0` the range is empty: the write commits at
  `u` itself.)
  Step: `awready = !awpend && !bvalid = false` (no second accept), `w.valid` false
  so `writeAvailable = false`, hence `bvalid` and the pending flags are unchanged.
- **L3 (commit)** `writeCommit (rs (u+c)) (inp (u+c)) = true`:
  `awpend = true` (L2 or `c = 0` with `fire` at `u`), `w.valid = true` at
  `u + c`, `wready = !wpend && !bvalid = true`, `bvalid = false`; then
  `axiStep_commit_bvalid` gives `(rs (u+c+1)).bvalid = true`.
- **L4 (drain)** `u + c + 1 < j → (rs j).bvalid = false`:
  at cycle `u+c+1` (`bready = true`, no commit because the pending flags were
  cleared) `bvalidNext = false`; afterwards no beat is ever valid again, so no
  commit occurs and `bvalidNext = bvalid && !bready = false`.

### 3.2 `axi_write_cost_eq`

Assemble L1–L4 into `∀ j, (rs j).bvalid = true ↔ j = u + c + 1`, then rewrite
`SeqCircuit.eval` and `AxiSlaveState.out`.  Arithmetic (`u + c + 1` vs `u + (c+1)`)
by `omega`.  This is the only theorem with real proof mass (≈ 150–200 lines); the
rest are corollaries.

### 3.3 `axi_write_wcet`

Instantiate `c := S`: the response is at `u + S + 1`, so `k := S + 1` with
`k ≤ S + 1` and `bObs = 1`.  (`u + (S+1) = u + S + 1` by `omega`.)

### 3.4 `axi_write_cost_two_attained`

Two instances of `axi_write_cost_eq` at `u = 0, c = 1`: `j = 2` gives `true`,
`j = 1` gives `false`.  Sharpeness: `D = 1` is not a bound for skew 1.

### 3.5 `axi_write_costRefines`

Given `c ≤ S` and `inp = awFirstStream 0 0 t c`, `axi_write_cost_eq` puts the
response at `t + c + 1`; take `k := c + 1 ≤ S + 1`, `bObs = 1 = goal`.

### 3.6 `axi_write_no_const_latency` (headline)

Fix `l`, `ε < 1`, and suppose `LatencyRefines bObs ε l C axiWriteSpec`.
Apply it to `inp := awFirstStream 0 0 3 l` and `t := 4`:

- `bObs (C.eval inp (4 + l)) = 1` because `axi_write_cost_eq` at `u = 3, c = l`
  places the response at `3 + l + 1 = 4 + l` (`omega`);
- `bObs (axiWriteSpec inp 4) = 0` because `(inp 4).aw.valid = decide (4 = 3) = false`,
  so the specification's B-valid bit — `AW.valid && W.valid` in the same cycle —
  is `false`.

Hence `|1 - 0| = 1 ≤ ε`, contradicting `ε < 1`.  The same stream breaks every
`l`: the response moves with the skew, the specification's cycle 4 does not.

### 3.7 API lemmas (already proved in the skeleton)

- `costRefines_mono`: `k ≤ D ≤ D'`.
- `costRefines_of_latencyRefines`: `LatencyRefines obs 0 l C F` gives
  `|obs (C.eval inp (t+l)) - obs (F inp t)| ≤ 0`, so the difference is `0`
  (`abs_eq_zero`), take `k := l`.

## 4. Design decisions

1. **`SeqCircuit` is not extended with a cost field.**  A cost field would
   change the frozen structure and every `SeqCircuit` value in the repository.
   `CostRefines` is an external relation over the existing circuit; this keeps
   the G1 hash freeze meaningful.
2. **The relation is event + deadline indexed, not shift indexed.**
   `costRefines_of_latencyRefines` shows the old form embeds at `D = l`, so the
   new relation is a genuine weakening; §3.6 shows the weakening is necessary.
3. **Exact, not `ε`-banded.**  The AXI cost is exactly `1 + c`, so the frozen
   version uses equality; an `ε` variant is a mechanical generalisation and is
   not claimed.
4. **The cost is derived from the transition, not from the specification.**
   `axi_write_cost_eq` starts at the AW issue and must prove that `awpend`
   survives `c` cycles — this is why it is not `axi_slave_b_liveness`
   (`Axi4Lite.lean:466`), which starts from `writeAvailable`.

## 5. RTL backing (trusted transcription, stated in the paper)

| RTL (`rtl/axi4_lite_slave.sv`) | Lean (`SilicaMine/Protocol/Axi4Lite.lean`) |
| --- | --- |
| `s_awready = ~awpend_q & ~bvalid_q` (l. 86) | `AxiSlaveState.awready` (l. 118) |
| `s_wready = ~wpend_q & ~bvalid_q` (l. 87) | `AxiSlaveState.wready` (l. 122) |
| `write_commit = write_avail & ~bvalid_q` (l. 95) | `AxiSlaveState.writeCommit` (l. 143) |
| `bvalid_q <= 1` on commit (l. 126) | `AxiSlaveState.bvalidNext` (l. 173) |
| `bvalid_q <= 0` when `bvalid_q & s_bready` (l. 128) | same (`bvalid && !bready`) |

`docs/rtl_correspondence.md` holds the manual table; `scripts/rtl_cosim.py` is
evidence against transcription errors, not a proof.  **No cost is extracted from
SystemVerilog** — the cost formula is proved about `axiStep`.

## 6. Milestones (inside `stage:3-mining`)

| M | Content | Exit |
| --- | --- | --- |
| M0 (G1) | Contract lint; freeze hashes; skeleton re-check | `contract.json` accepted, no `True/False/sorry/admit` in the target statement |
| M1 (G2) | `Core/CostRefinement.lean` with `CostRefines`, `costRefines_mono`, `costRefines_of_latencyRefines` | `lake build SilicaMine` 0 |
| M2 (G3) | `Spec/RtlCost.lean`: defs + L1–L4 + `axi_write_cost_eq` | `lake build SilicaMine.Spec.RtlCost` 0 |
| M3 (G3) | Companions: `axi_write_wcet`, `axi_write_cost_two_attained`, `axi_write_costRefines`, headline `axi_write_no_const_latency` | 0 `sorry`, axioms within whitelist |
| M4 (G4) | `audit/vacuity.lean` (5 obligations) + 3 mutants killed | 3/3 mutants fail, vacuity passes |
| M5 (G5) | wire into `SilicaMine.lean`, `scripts/check_axioms.lean`, `bash scripts/verify.sh`, registry/index, PR | `verify.sh` 0, PR opened, stage 4 |

## 7. Risks and mitigations

| Risk | Mitigation |
| --- | --- |
| Record-projection case analysis on an 11-field state is verbose | Follow the existing style: `simp [axiStep, AxiSlaveState.awpendNext, AxiSlaveState.bvalidNext, fire, …]` with `by_cases` on `decide` facts; the file already has working examples (`axiStep_inv`, `axi_slave_b_liveness`) |
| `c = 0` makes the "captured address" phase empty and merges AW/W | State L2 with `u < j` and `j ≤ u + c` (empty for `c = 0`), and prove L3 by cases on `c = 0`; the `#eval` table in `G0_novelty.md` already covers `c = 0` |
| `decide (t = u)` does not reduce in the general proof | Split with `by_cases h : t = u`; `simp [h]` on the stream projections |
| Off-by-one in `eval` vs `run` | `eval inp j = out (run j)`; commit at cycle `u+c` ⇒ `bvalid` at `run (u+c+1)` ⇒ `eval (u+c+1)`. Already validated numerically for `c = 0,1,3` |
| The witness stream might accidentally be illegal under the frozen model | It is a plain `Nat → AxiSlaveInput`; no well-formedness predicate exists in the model (K4) |
| Temptation to add `ε` or stutter accumulation | Out of contract; record as successor work |

## 8. Audit plan (G4)

`audit/vacuity.lean` must discharge the five obligations listed in
`contract.json` (`acceptance.vacuity_obligations`): the stream family is
inhabited, `bObs` and `axiWriteSpec` are non-constant, `CostRefines` is not
satisfied by every `D`, and the impossibility's `ε < 1` is satisfiable with an
existing witness.

`audit/mutants/`:

1. `mutant_cost_one.lean` — `axi_write_cost_eq` with `j = u + 1`; killed at
   `u=3, c=1` (response at 5, not 4).
2. `mutant_const_shift_one.lean` — `LatencyRefines bObs 0 1 …`; killed at
   `t = 4` on AW@3/W@4 (implementation 1, specification 0).
3. `mutant_wcet_one.lean` — `axi_write_wcet` with bound `1`; killed at
   `u=0, c=1` (response at 2).

All must **fail** `lake env lean`; the mutant script records the failure.

## 9. Successor if the claim is judged too thin at review

A **variable-latency RTL block whose cost function is derived from the
transition**, e.g. a leading-zero normalizer whose cycle count is `clz(x)`, would
close the "RTL→cost extraction" gap honestly: the cost would not be the abstract
step count and `LatencyRefines` would fail for a data-dependent reason.  That
needs new RTL, a testbench and a fresh pilot — a separate issue, not a Stage-3
step of #9.

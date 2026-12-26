# Paper 3 --- Unbounded-Cycle Handshake and Bus Protocols in Lean 4

Self-contained IEEEtran conference paper (target: FMCAD / CAV tool track) on the
SilicaMine Lean 4 library of parameterized, unbounded-cycle handshake and bus
blocks.

## Summary

The paper presents thirteen Lean 4 modules that together own **249 theorems among
431 declarations**:

- a polymorphic `SeqCircuit` model (`run`, `eval`, `invariant_holds`) and the
  valid/ready contract (`fire`, `StableUnderBackpressure`, `ResetInactive`);
- a two-entry registered skid buffer with zero-bubble streaming, data integrity,
  bounded occupancy, and output stability;
- an arbitrary-depth synchronous FIFO with a queue-as-list state and an exact
  trace equality;
- a two-clock FIFO with Gray-coded pointers: injective Gray code, one-bit
  pointer steps, conservative metastable sampling, arbitrary-interleaving
  occupancy bounds, and schedule-independent data integrity;
- a bounded-gap end-to-end latency layer for that FIFO: a delay bound
  `depth * P - 1` under a reader tick in every `P` steps, sharpness witnesses at
  `(1,2)` and `(2,3)`, the `P = 2` refinement `delay <= 1`, the impossibility of
  a depth-only bound without the gap, and accepted-write depth sizing;
- an `(N+1)`-way round-robin arbiter with one-hot grants, work conservation, and
  starvation freedom within `N+2` cycles;
- a single-outstanding AXI4-Lite register-file slave with safety, stability,
  no-spurious-response, one-cycle liveness, and write-then-read theorems;
- a TileLink-UL (uncached lightweight, Channels A/D) register-file slave with
  opcode/source/size matching, masked writes, D-channel stability, no spurious
  D, one-cycle liveness, and put-then-get;
- an ONFI 6.0 NAND timing profile, datasheet-parameterised in controller
  cycles: poll quantisation, open-loop timer, timeout safety and retry bounds
  for page read, page program and block erase;
- an arbitrary-`N` open-drain multi-master wired-AND arbitration model: a
  length-`t` lexicographic-prefix characterization of active survivors, a
  nonempty-survivor theorem for `0 < N`, non-destructive wire correspondence,
  prefix-minimal survivor matching the wire bit, unique/eventual unique
  survivor companions, and two concrete `N = 2` witnesses;
- an asynchronous four-phase bundled-data handshake model: finite interleaved
  event traces, arbitrary-trace capture safety, exact 12-of-16 state
  reachability, phase/event and determinism laws, active-trace payload
  stability, trace append closure, a weakened-`setData`-guard counterexample,
  and a non-vacuous `ack = true` endpoint witness;
- a parametric transaction-level AXI4-Lite single-slave crossbar safety and
  routing model over the frozen `findGrant`: arbitrary-`k`-cycle owner
  lock/non-preemption, completed-owner response origin, non-preemptive response
  routing, frozen-grant idle specification with meaningful `ownerReq`,
  no-request idle behavior, one-hot/zero response routing, invariant
  preservation, and an explicit `N = 2` non-preemption witness;
- its arbitrary-`N` transaction-level liveness companion (`Axi4LiteCrossbarLiveness`):
  the explicit fair-slave environment assumption `XbarFairSlave` (every busy
  state has a later cycle with `slaveResp` true, with no fixed bound) and
  persistent-request predicate `XbarPersistentReq inp i t0` (requests from
  arbitrary start time `t0` onward), a two-phase proof of eventual
  busy-transaction response (`xbar_busy_eventually_response`, by direct
  induction over successive busy cycles via `xbarStep`/`xbar_busy_aux`) and
  persistent-master eventual service for arbitrary `N > 0`, in-range `i`, and
  arbitrary `t0` (`xbar_persistent_eventually_served`) via cyclic rank
  `(i + N - ptr) % N` and frozen `findGrant`/`scanFrom`, with the frozen
  owner-identification lemma `xbar_resp_is_completed_owner` used in busy
  first-response completion (it assumes `resp = true`), `N = 2` fair/unfair
  witness theorems, and the `N = 0` vacuous-edge caveat; no fixed cycle bound
  is claimed.

All statements are quantified over payload types, widths, arbiter counts or
trace lengths as appropriate. The whole artifact has 2220 declarations (1365
theorems over 105 modules); this paper owns 249 theorems over 13 modules
(94 registry targets in the corpus). `verify.sh` exits 0 and the sources
contain no `sorry`, no `admit`, and no custom axioms.

The machine-checked RTL links for the skid buffer and the synchronous FIFO, the
generated Yosys-JSON model, and the exact AXI4-Lite write cost with its WCET and
no-constant-shift results belong to the companion paper `rtl-link` and are not
counted here.  The four-state refinement and its X-optimism witness belong to
the companion paper `xfree-semantics`.

The G4 audit for the TileLink-UL task compiles a vacuity witness (1.97 s) and
kills 3/3 mutants: `mutant_drop_backpressure` (1.79 s),
`mutant_get_returns_ack` (1.82 s), `mutant_partial_write_mask` (1.88 s).  The
CDC-FIFO task compiles its witness (6.22 s) and kills
`mutant_gray_step_flips_bit_zero` (6.36 s), `mutant_no_depth_guard` (6.26 s),
and `mutant_sample_is_old` (6.12 s).  The CDC-latency task compiles its witness
(109.9 s) and kills 5/5 mutants: `mutant_no_gap` (92.5 s),
`mutant_bound_minus_one` (96.3 s), `mutant_sharp_at_P2` (103.0 s), and the two
reviewer-authored `indep_room_le` (106.0 s) and `indep_gap_window_doubled`
(110.4 s); its cross-check passes 114 checks.  The NAND-timing task compiles its
witness (3.99 s) and kills 3/3 mutants: `mutant_poll_no_quantisation` (4.03 s),
`mutant_retry_off_by_one` (3.87 s) and `mutant_timeout_never_fires` (4.13 s).
The open-drain task compiles its witness (1.47 s), kills 9/9 mutants (5
implementer + 4 reviewer) and passes a 394-check cross-check; the async
four-phase task compiles its witness (2.50 s), kills 12/12 mutants (9 + 3) and
passes a 73-check cross-check; the crossbar task compiles its witness (1.68 s),
kills 16/16 mutants (13 + 3) and passes a 96,633-check cross-check; the
crossbar-liveness task compiles its witness (1.99 s), kills 9/9 mutants (5 + 4)
and passes a 9,812-check cross-check.  Together the eight task audits kill
60/60 mutants (16 reviewer-authored).

## Section-to-module table

| Section | Module | Theorems | Declarations |
| --- | --- | ---: | ---: |
| II (model) | `Core/Circuit.lean` (shared, not counted here) | -- | -- |
| III (valid/ready, skid) | `Protocol/ValidReady.lean` | 1 | 4 |
| III (valid/ready, skid) | `Protocol/SkidBuffer.lean` | 11 | 26 |
| IV (FIFO) | `Protocol/SyncFifo.lean` | 12 | 27 |
| V (arbiter) | `Protocol/RoundRobinArbiter.lean` | 21 | 33 |
| VI (AXI4-Lite) | `Protocol/Axi4Lite.lean` | 22 | 60 |
| VII (TileLink-UL) | `Protocol/TileLinkUL.lean` | 24 | 54 |
| VIII (CDC FIFO) | `Protocol/CdcFifo.lean` | 39 | 50 |
| VIII (CDC latency) | `Protocol/CdcLatency.lean` | 28 | 33 |
| IX (ONFI timing) | `Spec/OnfiTiming.lean` | 22 | 41 |
| X (open-drain arbiter) | `Protocol/I2cArbitration.lean` | 23 | 33 |
| X (async handshake) | `Protocol/AsyncHandshake.lean` | 18 | 29 |
| X (AXI4-Lite crossbar) | `Protocol/Axi4LiteCrossbar.lean` | 12 | 21 |
| X (crossbar liveness) | `Protocol/Axi4LiteCrossbarLiveness.lean` | 16 | 20 |
| **Total** | **13 modules** | **249** | **431** |

Reference RTL: `rtl/skid_buffer.sv`, `rtl/sync_fifo.sv`, `rtl/rr_arbiter.sv`,
`rtl/axi4_lite_slave.sv`, `rtl/tilelink_ul_slave.sv`, `rtl/cdc_fifo.sv`.
`docs/rtl_correspondence.md` contains signal/state/transition tables for the
skid buffer and the AXI4-Lite slave (and an unrelated adder); the other blocks
have a reference RTL file but no correspondence table.  The four additive
protocol modules have no reference RTL and make no RTL-equivalence claim.  No
theorem in this paper states that a SystemVerilog module implements the Lean
model; the machine-checked links are in paper 7.

## Consistency check

Run from the repository root:

```bash
python3 papers/check_papers.py protocol-library
```

The checker verifies that every `\cite` key exists in `references.bib`, every
`\ref` has a `\label`, environments are balanced, the source is ASCII-only, no
placeholder markers remain, every `\lean{...}` identifier exists in
`research/memory/lemma_index.json`, and the claimed counts (249 theorems,
13 modules) match the index.

## Build

TeX Live is not installed in the artifact environment, so the PDF is built in CI
or on a workstation with a full TeX distribution.

```bash
cd papers/protocol-library
make                # latexmk: pdflatex + bibtex + reruns
make quick          # one pdflatex pass (syntax check)
make clean          # remove auxiliary files
make distclean      # remove auxiliary files and main.pdf
```

The paper needs only standard packages: `IEEEtran`, `amsmath`, `amssymb`,
`amsthm`, `booktabs`, `array`, `url`, `xcolor`, `listings`.  No shell escape,
TikZ, or external figure is required.

## Scope / non-claims

- The protocol mathematics is textbook.  The contribution is a reusable,
  width- and time-generic Lean 4 library, not new protocol theory.
- The AXI4-Lite model is a single-outstanding register-file slave: no IDs, no
  bursts, no interleaving, no exclusive access, no address decoding.  It always
  responds `OKAY`; `strb` is a per-bit mask, not byte strobes.
- The TileLink model is uncached lightweight with Channels A and D only: no
  coherence, no Channels B/C/E, no denial (`ddenied` is always false), and the
  `size` field is echoed but not interpreted.
- The circuit model is Moore-style, so no output may depend combinationally on
  an input in the same cycle.  A design whose `ready` depends on `valid` would
  need a wrapper.
- The FIFO state is a list, not a circular buffer, so the proofs say nothing
  about pointer wrap or the specific `sync_fifo.sv` encoding; paper 7 carries
  that link.
- The RTL correspondence is manual and not machine-checked here.  Paper 7
  develops the machine-checked links, the generated Yosys model and the cost
  layer.
- The ONFI profile is a set of bounds in controller cycles, not an RTL
  implementation: the datasheet-to-cycle conversion, the analogue array,
  multi-plane operation, cache program, SCA and the ECC retry policy are out of
  scope.
- The four additive protocol modules are narrow and non-analog: the open-drain
  model is Boolean wired-AND (no rise/fall delay, X/Z, clock stretching,
  START/STOP/address/ACK framing, staggered starts, liveness/fairness or full
  I2C/CAN compliance; all masters start active at bit 0, equal-prefix masters
  co-survive, and `N = 0` is a vacuous edge); the async four-phase model has a
  one-bit payload and finite traces only (no liveness, fairness, progress,
  deadlock-freedom, metastability, timing margins or RTL); the crossbar safety
  model is a transaction-level single-slave safety-routing slice over frozen
  `findGrant` (no full AXI4 bursts/IDs/outstanding ordering, address/data
  channels, multi-slave, response data/error, liveness/fairness/backpressure,
  physical timing or RTL/netlist, and `0 < N` is essential while `N = 0` is a
  vacuous edge); and its liveness companion adds only premise-based eventual
  response/service under the explicit `XbarFairSlave` assumption, with no fixed
  cycle bound, no physical slave fairness guarantee, and the same protocol,
  multi-slave, scheduler, RTL/Yosys and four-state non-claims (`0 < N`
  essential, `N = 0` vacuous edge).
- The adversarial audit covers eight of the thirteen modules (TileLink-UL, CDC
  FIFO, CDC latency, NAND timing, open-drain arbitration, async handshake,
  AXI4-Lite crossbar, crossbar liveness) and 60 mutants (16 reviewer-authored);
  the vacuity witness
  is a file of concrete instantiations, not a per-theorem non-vacuity proof.
- Counts and timings are read from `research/memory/lemma_index.json` and
  `research/logs/proof_log.jsonl`; the full build was not re-run in the
  environment where the manuscript was prepared.

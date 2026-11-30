# Paper 3 --- Unbounded-Cycle Handshake and Bus Protocols in Lean 4

Self-contained IEEEtran conference paper (target: FMCAD / CAV tool track) on the
SilicaMine Lean 4 library of parameterized, unbounded-cycle handshake and bus
blocks.

## Summary

The paper presents sixteen Lean 4 modules that together own **285 theorems among
501 declarations**:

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
- an ONFI 6.0 timing contract for NAND controllers: polling quantisation,
  open-loop timers, timeouts, read/program/erase worst-case bounds and program
  retry bounds, all parametric in the datasheet times;
- an RTL refinement link for the skid buffer: one-step simulation, trace
  equivalence, and the transfer of stability, data integrity, occupancy and
  one-cycle latency, with the SystemVerilog transcription kept as a trusted
  base;
- an `(N+1)`-way round-robin arbiter with one-hot grants, work conservation, and
  starvation freedom within `N+2` cycles;
- a single-outstanding AXI4-Lite register-file slave with safety, stability,
  no-spurious-response, one-cycle liveness, and write-then-read theorems;
- a TileLink-UL (uncached lightweight, Channels A/D) register-file slave with
  opcode/source/size matching, masked writes, D-channel stability, no spurious
  D, one-cycle liveness, and put-then-get;
- a four-state (`0`/`1`/`X`/`Z`) refinement of the skid link: LRM one-bit
  tables with X-masking, an unconditional expression homomorphism into a
  masking-aware `Option Bool` semantics, a scoped X-free predicate over sampled
  controls and `valid = 1` registers, the trace theorem
  `rtlSkid_xfree_trace`, and an X-optimism necessity witness where the two
  collapses `X -> 0` and `X -> 1` disagree;
- a deadline-indexed cost relation `CostRefines` (event predicate plus a bound
  `exists k <= D`) with monotonicity and an embedding of the constant-shift
  relation, and, on the RTL-corresponded AXI4-Lite slave, the exact write cost
  `1 + skew`, a sharp WCET, and the impossibility of any constant-shift
  refinement against the cycle-local write specification.

All statements are quantified over payload types or bit widths and over every
cycle. The whole artifact has 951 declarations (581 theorems, 43 modules); this
paper owns sixteen modules. `verify.sh` exits 0 and the sources contain no `sorry`,
no `admit`, and no custom axioms.

The four-state task compiles its vacuity witness and kills 5/5 mutants: the
three task mutants (`mutant_alpha_x_false`, `mutant_abs4_ignores_data`,
`mutant_init4_valid_x`) and two reviewer-authored mutants
(`indep_alpha_no_z`, `indep_xfree_inputs_only`).  There is no cross-check
script for this task: the content is semantics, not arithmetic.

The G4 audit for the TileLink-UL task compiles a vacuity witness (1.97 s) and
kills 3/3 mutants: `mutant_drop_backpressure` (1.79 s),
`mutant_get_returns_ack` (1.82 s), `mutant_partial_write_mask` (1.88 s).  The
CDC-FIFO task compiles its witness (6.22 s) and kills
`mutant_gray_step_flips_bit_zero` (6.36 s), `mutant_no_depth_guard` (6.26 s),
and `mutant_sample_is_old` (6.12 s).  The ONFI-timing task compiles its witness
(3.99 s) and kills `mutant_poll_no_quantisation` (4.03 s),
`mutant_retry_off_by_one` (3.87 s), and `mutant_timeout_never_fires` (4.13 s).
The RTL-link task compiles its witness (1.92 s) and kills
`mutant_in_ready_polarity` (1.92 s), `mutant_out_data_from_skid` (1.75 s), and
`mutant_keep_skid` (1.91 s).  The CDC-latency task compiles its witness
(109.9 s) and kills 5/5 mutants: `mutant_no_gap` (92.5 s),
`mutant_bound_minus_one` (96.3 s), `mutant_sharp_at_P2` (103.0 s), and the two
reviewer-authored `indep_room_le` (106.0 s) and `indep_gap_window_doubled`
(110.4 s); its cross-check passes 114 checks.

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
| X (RTL link) | `Spec/RtlSkid.lean` | 15 | 25 |
| X (4-state link) | `Spec/XFreeRefinement.lean` | 9 | 37 |
| X (RTL FIFO link) | `Spec/RtlSyncFifo.lean` | 37 | 53 |
| X (Yosys link) | `Spec/YosysSkid.lean` | 14 | 20 |
| X (RTL template) | `Spec/Rtl.lean` | 3 | 6 |
| XI (cost relation) | `Core/CostRefinement.lean` | 2 | 3 |
| XII (write cost) | `Spec/RtlCost.lean` | 25 | 29 |
| **Total** | **16 modules** | **285** | **501** |

Reference RTL: `rtl/skid_buffer.sv`, `rtl/sync_fifo.sv`, `rtl/rr_arbiter.sv`,
`rtl/axi4_lite_slave.sv`, `rtl/tilelink_ul_slave.sv`, `rtl/cdc_fifo.sv`.  The
correspondence is manual except for the skid buffer, which has a machine-checked
one-step refinement link (`Spec/RtlSkid.lean`).  `docs/rtl_correspondence.md` contains
signal/state/transition tables for the skid buffer and the AXI4-Lite slave (and
an unrelated adder); the other blocks have a reference RTL file but no
correspondence table.

## Consistency check

Run from the repository root:

```bash
python3 papers/check_papers.py protocol-library
```

The checker verifies that every `\cite` key exists in `references.bib`, every
`\ref` has a `\label`, environments are balanced, the source is ASCII-only, no
placeholder markers remain, every `\lean{...}` identifier exists in
`research/memory/lemma_index.json`, and the claimed counts (285 theorems,
16 modules) match the index.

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
  about pointer wrap or the specific `sync_fifo.sv` encoding.
- Except for the skid buffer (`Spec/RtlSkid.lean`), the RTL correspondence is
  manual and not machine-checked.  No theorem in the paper states that a
  SystemVerilog module implements the Lean model, apart from the skid-buffer
  link.
- The adversarial audit covers nine of the sixteen modules (TileLink-UL, CDC
  FIFO, CDC latency, ONFI timing, the three RTL links, the four-state refinement
  and write cost) and thirty-seven mutants; the vacuity witness is a file of
  concrete instantiations, not a per-theorem non-vacuity proof.
- Counts and timings are read from `research/memory/lemma_index.json` and
  `research/logs/proof_log.jsonl`; the full build was not re-run in the
  environment where the manuscript was prepared.

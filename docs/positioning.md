# Positioning: where the RTL link is usable, and what it does not promise

This note answers the question a reviewer, a colleague or a customer asks first:
*"can this replace my verification flow?"* The short answer is no, and the useful
answer is narrower: it is a way to carry **properties and cycle costs from a
small RTL block into an abstract protocol model**, with a trusted base that is
stated explicitly. This page is the source of truth for that claim; papers and
issues should be read through it.

## What is actually proved

| Claim | Scope | Where |
| --- | --- | --- |
| One-step and trace equality between an RTL model and an abstract model | one clock, two-state, reset deasserted; skid buffer and synchronous FIFO, any `N`, any `α` | `Spec/RtlSkid`, `Spec/RtlSyncFifo` |
| The same equality for a **generated** model | `rtl/skid_buffer.sv`, `DATA_W = 1`, six Yosys cell types | `Spec/YosysSkid`, `scripts/yosys_to_lean.py` |
| Property transfer (invariant, stability, data integrity, occupancy) | the abstract theorems instantiated at the link | `Spec/RtlSkid`, `Spec/RtlSyncFifo` |
| Exact cycle cost and sharp WCET | AXI4-Lite write path, one outstanding write, pointwise observation | `Spec/RtlCost` |
| A negative result: no constant-latency refinement | same write path | `Spec/RtlCost` |
| Four-state to two-state refinement | a one-bit subset, own shallow semantics | `Spec/XFreeRefinement` |
| CDC delay under a bounded reader gap | frozen `CdcFifo` model | `Protocol/CdcLatency` |

## What is *not* proved

- **The SystemVerilog text.** For the skid buffer and the FIFO the model is a
  **manual transcription**. Co-simulation (`scripts/rtl_cosim.py`, 6/6 cases) and
  the Python cross-checks are evidence against transcription errors, not a
  proof. The generated link removes that gap for **one** module at
  `DATA_W = 1`, at the price of trusting Yosys, its front end, the JSON
  serialisation and the emitter.
- **Hierarchy.** No link composes two modules; `Rtl` has no composition law.
- **Synthesis.** The Yosys path is elaboration (`proc; opt_clean`) at RTL level,
  not technology-mapped synthesis, and nothing is said about timing closure,
  glitches, metastability or physical effects.
- **Concurrency and X/Z inside the link.** CDC and four-state are separate
  model lines (`Protocol/CdcLatency`, `Spec/XFreeRefinement`); they are not
  integrated into the RTL-link template.
- **Scale.** Every link is a shallow, clocked, discrete transition system. The
  largest automated instance is a 32-cell netlist; the largest hand-written one
  is the FIFO with an arbitrary depth parameter.

## Where it is usable today

1. **Must-not-fail leaf IP with a stable interface**: FIFOs, skid buffers,
   arbiters, register-file slaves. The value is the *transfer*: the block's
   abstract theorems (no loss, bounded occupancy, stability, starvation
   freedom) hold of the linked model, for all cycles and parameters, without
   re-proving them per implementation.
2. **Cycle-cost contracts**: "this write completes in exactly `1 + c` cycles,
   and no constant-latency refinement can describe it" is the kind of statement
   that a bounded model checker cannot state and a simulation cannot exhaust.
   Useful wherever a WCET-like number must be *justified*, not measured.
3. **A trusted, inspectable artifact**: the whole chain is Lean 4 + Mathlib +
   Yosys, with `#print axioms`, a `sorry` scan and an adversarial audit
   (vacuity + mutants, including reviewer-authored ones). That matters more than
   raw scale for certification-style workflows.

## What has to improve before wider use

| Gap | Concrete next step | Status |
| --- | --- | --- |
| Manual transcription (largest gap) | a width-parametric translator (`DATA_W = 8` needs `bv_decide` and a trust axiom, or a symbolic proof) | #23 shipped 1-bit; F1 is the lift |
| Hierarchy | a two-level top and a composition law (`absTop = abs₁ ∘ abs₂`) | not started (V1-a) |
| CDC / 4-state inside the link | integrate `CdcLatency`/`XFreeRefinement` into the template | separate lines |
| Proof engineering cost | reuse of invariants and lemma memory; template with `inv` | `Rtl` template shipped |
| Throughput and stall composition | reduced to a single FIFO of the summed capacity; not a separate theorem | closed as #26 |

## How to judge a claim about this artifact

- "Verified against the RTL" is only acceptable with the trusted base named
  (manual transcription, or Yosys). `scripts/claim_guard.py` enforces this in
  papers and PRs.
- "No sorry" is acceptable only next to the audit (`verify.sh`, `#print axioms`).
- Simulation agreement is evidence about transcription, not a proof of the RTL.
- Theorem counts come from `research/memory/lemma_index.json`; per-paper counts
  are checked by `papers/check_papers.py`.

## Relation to formal property verification

Commercial formal tools prove unbounded properties of control logic, and they
are the right tool for many blocks. The gap this artifact fills is different:
carrying *the abstract model's* theorems and *cycle costs* across the link, in a
kernel-checked logic, with the trusted base written down. It is not a faster
model checker.

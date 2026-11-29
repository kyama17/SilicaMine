# G0 novelty check: `rtl-skid-link` — RTL refinement link for the skid buffer

- **Task id**: `rtl-skid-link` (issue #10)
- **Date**: 2026-11-29
- **Source**: `docs/rtl_link_plan.md`, issue #10 (RTL link pilot)
- **Artifacts**: `SilicaMine/Spec/RtlSkid.lean`, `SilicaMine/Protocol/SkidBuffer.lean`,
  `rtl/skid_buffer.sv`, `scripts/rtl_cosim.py`

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION** (engineering/artifact): a refinement link, not a new theorem |
| Duplicate? | **No direct hit** — local check `CLEAR_TO_MINE`; no Lean 4 RTL-to-independent-abstract-model property transfer for this block |
| Proceed to Stage 3? | **Yes**, with the TCB and scope below |
| Claim | `rtlSkid_trace`: for every input stream and cycle, the abstraction of the RTL trajectory equals the abstract `SkidBuffer` trajectory; stability, data integrity, occupancy and 1-cycle latency transfer |
| Why it is a contribution | The *link* and its property-transfer template; the abstract theorems themselves already exist in `Protocol.SkidBuffer` |

## 2. Query log

```
python3 scripts/mine_map.py check "RTL to Lean refinement one-step simulation hardware" --external
Verdict: CLEAR_TO_MINE (exit 0)
```

Live sources (2026-11-29), full log in `docs/survey_timing_verification.md` and
`docs/rtl_link_plan.md`:

| Source | Query | Result |
| --- | --- | --- |
| arXiv | RTL to Lean / hardware verification | Rtl2lean (2607.16855), CircuitProver (2607.27259), ARCH HDL (2607.23715) |
| GitHub | Lean 4 HDL | Sparkle (`Verilean/sparkle`) — Lean 4 HDL, Verilog generation, SV parser |
| OpenAlex/Crossref | one-step simulation hardware refinement | Kami (PACMPL 2017), Kôika (PLDI 2020), K-CIRCT (2026) |
| Local | `rtl/skid_buffer.sv`, `docs/rtl_correspondence.md` | manual correspondence table; co-sim is simulation evidence |

## 3. Prior art and the gap

| Work | What it establishes | Why it does not close the gap |
| --- | --- | --- |
| **Rtl2lean** (arXiv 2607.16855) | RTL → Lean translation, hierarchical theorem generation | Proves properties of the RTL/IR itself; no independently proved abstract model and no property transfer |
| **CircuitProver** (arXiv 2607.27259) | Parametric circuit proofs with lemma reuse | Circuit-level correctness; no refinement link to `Protocol.SkidBuffer` |
| **Sparkle** (`Verilean/sparkle`) | Lean 4 HDL, proof-carrying design, Verilog generation, SV parser | Design-side HDL; a potential front-end, not a link to a pre-existing abstract protocol model |
| **Kami** (PACMPL 2017), **Kôika** (PLDI 2020) | Coq hardware refinement | Coq, rule-based HDL; not Lean 4 and not this block |
| **K-CIRCT** (2026) | Formal semantics for CIRCT/MLIR dialects | IR-level semantics; no skid-buffer property transfer |
| `docs/rtl_correspondence.md` | Manual signal/state/transition table | No theorem |
| `scripts/rtl_cosim.py` | Icarus co-simulation (6/6 cases) | Testing, not a proof; detects transcription errors only |

**Gap**: an RTL-to-Lean **refinement link to an independently proved abstract
model**, with the transfer of *quantitative* properties (latency) rather than
only functional equivalence.  Rtl2lean/Sparkle could provide the front-end; the
link and the property transfer are the missing piece.

## 4. Frozen claim and scope

`SilicaMine/Spec/RtlSkid.lean`:

- `rtlSkid_one_step`: `rtlSkidAbs (rtlSkidStep s i) = skidStep (rtlSkidAbs s) i`
  for **all** RTL states (including the unreachable `2'b01`, matched by the RTL
  `default` branch);
- `rtlSkid_trace`: the abstraction of the RTL trajectory equals
  `(skidCircuit α).run inp t` for every `t`;
- transferred properties: `rtlSkid_inv`, `rtlSkid_output`,
  `rtlSkid_output_stable`, `rtlSkid_data_integrity`,
  `rtlSkid_bounded_occupancy`;
- latency: `skid_latency_one` (abstract) and `rtlSkid_latency_one` (RTL) —
  an empty buffer presents an accepted beat at `t + 1`.

**TCB (must be stated in the paper)**: the theorem relates the **Lean model of
the RTL** to the abstract model.  The SystemVerilog source is transcribed by
hand into `rtlSkidStep`; `scripts/rtl_cosim.py` is evidence against transcription
errors, not a proof of `SV ↔ model`.  A future Rtl2lean/Sparkle front-end can
shrink this TCB.

## 5. Explicit non-claims

- Not a Verilog semantics: one clock, 2-state, no X/Z, no delays, no hierarchy.
- Not a synthesis correctness result: the RTL is a reference implementation.
- Not a claim that `Protocol.SkidBuffer` is new; it is the frozen abstract target.
- The property transfer is for this block only; the template is the reusable part.

## 6. Kill criterion

Stop if (a) the link requires changing the frozen abstract `SkidBuffer`
definitions, (b) the one-step theorem only holds on reachable states (it must
hold on all states, or the abstraction must be restricted explicitly), or
(c) Rtl2lean/Sparkle already provide the same transfer for this block (then
re-scope to the front-end integration).

# G0 novelty check: C12 — latency/throughput-indexed refinement

- **Task id (proposed)**: `latency-refinement`
- **Date**: 2026-11-28
- **Source candidate**: `docs/survey_next_themes.md` C12
- **Original candidate claim**: extend `ApproxRefines ε` to a three-index
  `(ε, latency, period)` refinement, with error additive, latency additive, and
  throughput `min`.

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION** (refinement-calculus extension), with one `verified-novel-candidate` sub-claim |
| Duplicate? | **No** — local check `CLEAR_TO_MINE`; latency-insensitive design is formalized qualitatively, but no ε-indexed latency relation found |
| Recommended form | **A section in `papers/approx-refinement/`**, not a standalone short paper (see §6) |
| Proceed to G1? | **Yes, with the two-index `(ε, latency)` core in §5** |

## 2. Query log

Local registry:

```
python3 scripts/mine_map.py check "latency indexed refinement throughput hardware" --external
Verdict: CLEAR_TO_MINE (exit 0)
```

Live sources (2026-11-28):

| Source | Queries | Result |
| --- | --- | --- |
| arXiv API | `"latency-insensitive" AND "verification"`, `"timed refinement" AND "hardware"`, `"throughput" AND "refinement" AND "hardware"`, `"pipeline" AND "latency" AND "formal verification"`, `"retiming" AND "formal verification"` | No direct hit; the LID literature is outside arXiv search coverage |
| Web search | latency-insensitive design formal verification; refinement latency hardware theorem prover | Carloni et al. LID; Boucaron et al. formal LID scheduling; 2023 stall-invariant verification; 2007 NuSMV refinement of LID interface circuits; Carloni 2015 retrospective |
| Existing surveys | `docs/survey_itp_hardware.md`, `docs/survey_llm_fv_and_approx.md` | No latency-indexed quantitative refinement entry |

## 3. Prior art

| Work | Identification | What it establishes | Why it does not close the gap |
| --- | --- | --- | --- |
| Correct-by-construction latency-insensitive design | Carloni, McMillan, Saldanha, Sangiovanni-Vincentelli (ICCAD 1999; Best of ICCAD) | Relay stations make a synchronous design functionally insensitive to wire latency; equivalence is *functional*, with a latency/throughput analysis | No numeric error index ε; the refinement is behavioural equivalence, not an approximate relation |
| Formal methods for scheduling of LID | Boucaron, de Simone, Millo (EURASIP JES 2007) | Formal models of relay stations/shells, throughput equalisation, marked-graph throughput | Qualitative/throughput analysis; no quantitative output error composed with latency |
| Formal verification of the stall invariant for LID RTL | MEMOCODE 2023 | Bounded latency equivalence checking of stall invariants under finite buffering | A verification method for stalls, not a refinement calculus with ε and additive latency |
| LID interface circuits validated by refinement | MEMOCODE 2007 | NuSMV checks that RTL relay stations/shells refine abstract LID specifications | Functional refinement of control, not a quantitative data-path error |
| Retiming | Leiserson–Saxe (1983) | Register retiming preserves functional behaviour; latency changes | Functional equivalence only; no error budget |
| SilicaMine `ApproxRefines` | this artifact | Error-indexed refinement, composition rules | No notion of latency or time alignment |

## 4. Technical corrections

1. **Moore circuits cannot be latency-0 combinational specifications.**  A
   `SeqCircuit` observes its state, so a registered implementation has at least
   one cycle of latency.  The relation must compare `C.eval inp (t + l)` with a
   *stream specification* `F inp t`, not with a combinational `SeqCircuit` at
   `t`.
2. **Throughput is not a third independent index in this model.**  The
   `SeqCircuit` model accepts one input per cycle by construction; a fully
   pipelined design has initiation interval 1.  Backpressure and stall-induced
   throughput loss are already covered by the valid/ready theorems in
   `SilicaMine/Protocol/`, and re-formalizing LID throughput (marked graphs,
   cycle means) would be a separate, large project.  The honest scope is
   `(ε, latency)` plus a discussion of the throughput assumption.
3. **LID is functional, not approximate.**  The closest prior art preserves
   equivalence under latency; it does not compose a numeric error with a delay.

## 5. Re-scoped claim

> Define `LatencyRefines ε l C F`: the observed output of circuit `C` at cycle
> `t + l` is within `ε` of the stream specification `F` at cycle `t`.  Prove
> (i) zero/one-stage base cases, (ii) additive transitivity in both `ε` and
> `l`, (iii) a register-insertion theorem, and (iv) a `k`-stage pipeline of
> 1-Lipschitz stages with per-stage error `e_i` has latency `k` and error at
> most `Σ e_i`.  State explicitly that throughput is treated as the
> fully-pipelined assumption (one beat per cycle) and that stall/throughput
> loss is the protocol library's domain.

This is a reformalization of standard pipeline reasoning with a new
machine-checked error/latency composition; it is not a new theory of
latency-insensitive design.

## 6. Why a section rather than a standalone paper

The core relation is a shift of `ApproxRefines`, and the pipeline theorems are
inductions with a Lipschitz hypothesis.  On its own this is a 3–4 page note
with no evaluation and no new algorithmic content.  As a section of
`papers/approx-refinement/` it closes a real gap in the calculus (the paper
currently has no notion of time alignment), reuses the existing serial rule,
and makes the systolic/feedback composition story complete.  A standalone
paper would need a formal throughput model (marked graphs, relay stations) and
an evaluation, which is C12' rather than C12.

## 7. G1 contract skeleton

- Module: `SilicaMine/Core/LatencyRefinement.lean`
- Definitions: `LatencyRefines`, `mapCircuit`, `pipe`.
- Contract theorem: `pipe_approx_error`:
  a `k`-stage pipeline of `L`-Lipschitz stages with per-stage errors `e_i`
  has latency `k` and error at most `Σ L^i e_i` (or `Σ e_i` for `L = 1`).
- Supporting: `latencyRefines_trans`, `mapCircuit_latency`,
  `pipe_eval`, `latencyRefines_mono`.
- Acceptance: vacuity at `k = 3`, 3 mutants (drop the latency shift, claim
  error independent of the number of stages, reverse the Lipschitz
  composition), axiom whitelist `{propext, Classical.choice, Quot.sound}`.
- Budget: 8 rounds / 45 minutes.

### Kill criteria

- If the `k`-stage pipeline theorem needs a hypothesis that makes it vacuous
  for realistic stages (e.g. all stages exact), stop and keep only the
  transitivity/register lemmas.
- If the relation is already in a standard Lean library under a different name
  (unlikely; `ApproxRefines` is ours), cite it and drop the definition.
- If the section would push paper 2 beyond its page budget by more than one
  page, keep the transitivity + register-insertion lemmas and move the
  pipeline induction to the artifact.

## 8. Novelty labels

| Claim | Label |
| --- | --- |
| Latency-insensitive functional refinement | `reformalization` (LID literature) |
| Retiming preserves function | `reformalization` (Leiserson–Saxe) |
| `ε`-indexed latency refinement and additive composition | `verified-novel-candidate` (no formal prior art found) |
| `k`-stage approximate pipeline error/latency | `verified-novel-candidate` |
| Throughput as a third formal index | not attempted (C12') |

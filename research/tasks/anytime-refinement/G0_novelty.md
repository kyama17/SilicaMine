# G0 novelty check: `anytime-refinement` — deadline-indexed refinement with a certified early exit

- **Task id**: `anytime-refinement`
- **Date**: 2026-11-29
- **Source**: `docs/survey_timing_verification.md` follow-up, candidate #2 in the
  discussion of deadlines vs. error budgets
- **Goal**: make latency *data dependent* in an approximate refinement, with a
  machine-checked certificate that an early exit still meets the deadline's
  error budget.

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION**, with a `verified-novel-candidate` sub-claim (the a posteriori early-exit certificate composed with a deadline index) |
| Duplicate? | **No direct hit** — local check `SIMILAR_EXISTS` (the two neighbouring modules); no machine-checked anytime/deadline refinement found |
| Proceed to G1? | **Yes**, scoped as below |
| Main risk | Reviewers may read it as "ApproxRefines + LatencyRefines"; the paper must lead with the *data-dependent stopping* and the *residual certificate*, which neither existing relation has |

## 2. Query log

```
python3 scripts/mine_map.py check "anytime algorithm early exit deadline error latency refinement verification" --external
Verdict: SIMILAR_EXISTS (exit 12)
Related: core_approx_refinement, core_latency_refinement
```

Live sources (2026-11-29):

| Source | Query | Result |
| --- | --- | --- |
| OpenAlex | anytime refinement approximate computing deadline | anytime neural networks (Wan et al., arXiv 2020), approximate-computing surveys; no formal deadline/error refinement |
| arXiv | `"anytime algorithm" AND verification` | LTL learning, neural-network preimage; no anytime refinement calculus |
| arXiv | `"early exit" AND verification AND error` | one LLM-inference paper; no verification of early-exit error/deadline |
| arXiv | `"contraction" AND "fixed point" AND Lean` | no formal contraction/anytime cost model; Mathlib has the Banach fixed-point theorem as an ingredient |
| Survey | `docs/survey_timing_verification.md` | verified WCET (Coq/Isabelle/Lean), CoqDRAM, LID, verified network calculus (Mabille 2013) — all *fixed* latency or *fixed* error, not data-dependent |

## 3. Prior art and the gap

| Work | What it establishes | Why it does not close the gap |
| --- | --- | --- |
| SilicaMine `Core.ApproxRefinement` | `ApproxRefines ε C F`: observation error ≤ ε | Fixed error, no time |
| SilicaMine `Core.LatencyRefinement` | `LatencyRefines obs ε l C F`: error ≤ ε after a **fixed** latency `l` | Latency is an index, not a data-dependent stopping time |
| Approximate-computing surveys (Mittal, CSUR 2016, `10.1145/2893356`; Dalloo et al., IEEE Access 2024) | Taxonomy of approximate hardware/software | No deadline contract, no proof |
| Anytime neural networks (Wan, Hoffmann, Lu, Maire, arXiv `2008.06635`) | Nested architectures with anytime accuracy | Empirical; no error certificate for a stopping rule |
| Anytime algorithms (Zilberstein 1996, AI literature) | Performance profiles of interruptible algorithms | No machine-checked error/deadline contract |
| Verified WCET / cost analysis (Maroneze 2014; Haslbeck 2022; CrossCheck 2026) | Bounds for a *given* program | The program's control flow is the object; here the stopping decision is the refinement parameter |
| Verified network calculus (Mabille et al. 2013) | Arrival/service curves and worst-case delay | Fixed worst-case service, not an error/accuracy trade-off |
| Latency-insensitive design (Carloni et al., CAV 1999; 2021 model checking) | Correctness under variable latency | Functional correctness; no numeric error budget |

**Gap**: a refinement relation whose latency and error are both functions of
the *input and the stopping decision*, plus a soundness theorem for the
residual stopping rule and a deadline theorem.  The individual ingredients
(contractions, triangle inequalities, Lipschitz composition) are classical; the
machine-checked combination with a data-dependent stop appears open.

## 4. Frozen claim

`SilicaMine/Approx/AnytimeRefinement.lean`, contract theorem
`earlyExit_deadline`:

> For a contraction `f` with modulus `α`, a fixed point `x*`, a residual
> threshold `thr ≤ (1 - α) δ`, and any fuel `k` whose cost `c (k + 1)` fits the
> deadline `D`: the early-exit loop (a) uses at most `k + 1` steps, hence costs
> at most `D`, and (b) returns a value within `max (α^{k+1} |x - x*|) δ ≤ ε D`
> of the fixed point — whatever its data-dependent stopping time.

Supporting results: `DeadlineRefines` with monotonicity, specification
weakening and horizontal composition (`deadlineRefines_seq`); `iterate_error`
(geometric bound); `residual_error` (a posteriori certificate);
`runResidual_snd_le` (fuel bound); `runResidual_error` (uniform error bound for
any stopping time); and the concrete affine instance (`affine_contraction`,
`affine_fixedPoint`).

## 5. What makes this different from C12

`LatencyRefines ε l C F` fixes `l` *before* the run.  Here the loop decides when
to stop using a *computable residual*, so the latency is a function of the
input and of the numerical trajectory, and the error guarantee is conditional
on the residual test.  The a posteriori certificate `(1 - α) δ` is exactly the
missing link: it converts an observable step size into a bound on the
unobservable distance to the fixed point.  That link does not exist in either
neighbouring module.

## 6. Explicit non-claims

- The iteration is over `ℝ`; floating-point rounding and its interaction with
  the residual test are not modelled (a natural follow-up).
- The cost model is a uniform per-step cost `c`; memory hierarchies, bus
  contention and pipelining are out of scope.
- Deadlines are deterministic, not probabilistic; no deadline-miss probability.
- No neural-network instance is verified; the affine instance is the
  non-vacuity witness.

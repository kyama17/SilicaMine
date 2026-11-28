# G0 novelty check: C01 — saturated reduction trees

- **Task id (proposed)**: `sat-tree`
- **Date**: 2026-11-28
- **Source candidate**: `docs/survey_next_themes.md` C01
- **Original candidate claim**: "For a saturated addition tree of depth d, the
  error is bounded by the per-level rounding terms plus the accumulated
  saturation penalty, for all d and N."

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION** (engineering/library contribution), with one `verified-novel-candidate` sub-claim |
| Duplicate? | **No** — local check is `CLEAR_TO_MINE`; no formal saturated-tree theorem found |
| Proceed to G1? | **Yes, with the sharper claim in §5** |
| Original framing ("additive penalty bound is new") | **Rejected as too weak**: the additive bound is the triangle inequality; the useful result is the optimality/separation of final versus distributed saturation |

## 2. Query log

Local registry:

```
python3 scripts/mine_map.py check "saturated reduction tree accumulation error" --external
Verdict: CLEAR_TO_MINE (exit 0)
```

Live sources (2026-11-28):

| Source | Queries | Result |
| --- | --- | --- |
| arXiv API | `"saturating" AND "adder"`, `"saturated accumulation"`, `"block floating point" AND "accumulation" AND "error"`, `"reduction tree" AND "rounding error"`, `"saturating arithmetic" AND (verification OR formal)` | No formal saturated-tree work; one FP reduction-tree statistics paper |
| Crossref | DOI `10.1007/978-3-031-98682-6_12` (P40) | Verified authors, title, CAV 2025 |
| Web search | saturated accumulator / distributed saturation / adder tree | FPT 2005 saturated-accumulation pipelining; ICCAD 2022 saturating BNN accumulator; low-bit-accumulator error study |
| GitHub | not separately searched | the local registry and arXiv cover the Lean 4 space |

## 3. Prior art

| Work | Identification | What it establishes | Why it does not close the gap |
| --- | --- | --- | --- |
| Pipelining Saturated Accumulation | Papadantonakis, Kapre, Chan, DeHon, FPT 2005 | Saturated addition is **not associative**; the paper reformulates saturated accumulation as composition of functions and computes it with a parallel-prefix tree | The prefix tree computes the *same chain function*; it does not analyze a balanced tree of value-level `satAdd`s, and it states no error bound against the exact sum |
| Squeezing Accumulators in BNNs | Azamat, Park, Lee, ICCAD 2022 | Evaluates a saturating accumulator as a robustness/area trade-off | Empirical; no formal error theorem |
| Towards Cheaper Inference with Lower Bit-Width Accumulators | 2024 preprint | Overflow / underflow / swamping event taxonomy for low-bit accumulators | Empirical event analysis; no tree or saturation-placement theorem |
| Automatic Verification of Floating-Point Accumulation Networks (P40) | Zhang, Aiken, CAV 2025 | Automatic, computer-verified error bounds (tight to the nearest bit) for floating-point accumulation networks | No saturation; the accumulator is an FP operation, not a clamp |
| A Second-Moment Theory for Floating-Point Reduction Trees | Sao et al., arXiv 2607.18758 | Exact MSE recurrence for binary reduction trees under unbiased rounding | Statistical, no saturation, no Lean |
| On Automating Proofs of Multiplier Adder Trees (P48) | Manjrekar, ACL2 2025 | RTL books for multiplier adder trees | Functional/equivalence checking, not a quantitative saturation error |
| SilicaMine `SaturatingAccum` | this artifact | Chain-level saturating accumulator error, tightness, stochastic rounding | A chain, not a tree; no comparison with a final clamp |

Engineering folklore (e.g. saturation-arithmetic primers) already says
"saturate once at the end"; it is not a formal theorem and it does not quantify
the distributed case.

## 4. Technical correction

Saturated addition is commutative but **not associative**.  The FPT 2005 paper
does not make a balanced tree of value-level `satAdd`s equal to a chain; it
composes the *functions* that a saturated adder induces, so a prefix tree can
compute the chain's function.  A balanced tree of `satAdd M` is a different
object, and its result depends on the tree shape and the data.

Concretely, with `M = 5`:

- leaves `10, -20, 10`, shape `node(node(10,-20),10)`;
- the left node saturates to `-5`, the root computes `sat( -5 + 10 ) = 5`;
- the exact sum is `0`, and `satClamp 5 0 = 0`.

So distributed saturation can be strictly worse than a single final clamp even
when the exact sum is representable.

## 5. Re-scoped claim

> For every finite binary tree of saturating additions at bound `M`, the error
> against the same-shaped exact-addition tree is at most the sum of the local
> clamp penalties, and this bound is attained by the all-ones tree.  Moreover,
> a single final clamp is optimal among all saturation placements: for every
> tree and every exact sum `s`, `|satTree - s| ≥ |satClamp M s - s|`, with
> strict inequality for an explicit tree even when `s ∈ [-M,M]`.

This is a reformalization of a known engineering principle with a new
machine-checked optimality/separation theorem.  It is not a new arithmetic
result; the contribution is the exact accounting and the formal comparison of
saturation placements.

## 6. Residual gap

1. A verified **error decomposition** for arbitrary tree shapes, with a
   tightness family.
2. A verified **optimality theorem for final clamping**: any distributed
   saturation is at least as far from the exact sum as `clamp M (exact)`.
3. A **strict separation** showing that final clamping can be strictly better
   even when the exact sum is in range.
4. Optional: a uniform corollary in terms of the number of saturating nodes and
   a partial-sum bound, for budget calculations.

## 7. G0 decision

- **Do not** present the additive penalty bound as the main result; it is the
  triangle inequality.
- **Proceed to G1** with the re-scoped claim in §5, under the working title
  *"Saturate once: a verified optimality theorem for distributed saturation"*.
- Target: a section in paper 1, or a DAC/ICCAD short note if the optimality and
  separation are joined by a quantitative evaluation of tree shapes.

### Proposed G1 contract skeleton

- Module: `SilicaMine/Approx/SatTree.lean`
- Definitions: `SatTree` (leaf/node), `evalSat`, `evalExact`, `penalty`,
  `fullTree` (all-ones depth-`d` tree).
- Contract theorem: `final_clamp_optimal`:
  `0 ≤ M → |evalSat M t - evalExact t| ≥ |satClamp M (evalExact t) - evalExact t|`.
- Supporting: `evalSat_mem`, `satTree_error_le_penalty`,
  `penalty_tight_fullTree`, `distributed_strictly_worse`.
- Acceptance: vacuity at the 3-leaf witness, 3 mutants (drop the clamp bound,
  claim equality with final clamp, reverse the optimality inequality), axiom
  whitelist `{propext, Classical.choice, Quot.sound}`.
- Budget: 8 rounds / 45 minutes.

### Kill criteria

- If `final_clamp_optimal` is already in a standard library under a different
  name (it is a projection fact), cite it and keep only the tree accounting and
  the witness.
- If the tightness family requires a shape that is not hardware-realizable
  (the all-ones tree is realizable), keep it; if not, drop the tightness claim.
- If the evaluation shows no practical difference between tree shapes on
  realistic blocks, do not write a standalone paper; use it as a section.

## 8. Novelty labels

| Claim | Label |
| --- | --- |
| Saturated addition is not associative | `reformalization` (FPT 2005) |
| Additive penalty bound for a tree | `reformalization` (triangle inequality) |
| Final-clamp optimality over all trees | `verified-novel-candidate` (folklore, no formal statement found) |
| Strict separation when the exact sum is in range | `verified-novel-candidate` |

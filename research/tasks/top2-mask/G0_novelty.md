# G0 novelty check: `top2-mask` — 2:4 mask optimality under squared error

- **Task id**: `top2-mask` (issue [#4](https://github.com/kyama17/SilicaMine/issues/4))
- **Date**: 2026-11-29
- **Source**: issue [#4](https://github.com/kyama17/SilicaMine/issues/4)
  "[theme] 2:4 スパース mask の最適性（二乗誤差・タイ方策）"
- **Stage-1 survey**: [issue comment](https://github.com/kyama17/SilicaMine/issues/4#issuecomment-7249249768)
- **Probe**: `research/tasks/top2-mask/sketches/Skeleton.lean` — all nine
  statements below typecheck with `set_option autoImplicit false`, axioms
  `[propext, Classical.choice, Quot.sound]`, 26 s wall.

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION + artifact**: the mathematics is folklore (OBS with identity Hessian); no ITP formalisation of N:M mask optimality was found |
| Duplicate? | **No** (§3): OBS is analytic and unformalised, FloatLib has no sparsity at all |
| Mathematical novelty | **None claimed** |
| Artifact novelty | (i) machine-checked optimality of the 2:4 mask **with ties allowed**, (ii) the tie-correct separator characterisation, (iii) the quantisation non-commutation counterexample, in a library whose siblings (`MXFP8`, `UniformQuant`) are the same "rounding × combinatorics" shape |
| Proceed to G1/Stage 3? | **Yes**, with the non-claims in §7 |
| Kill criterion | **Not triggered** (§8) |

The decisive question for this G0 was whether an N:M mask optimality theorem
already exists in Lean, Coq or Isabelle, and whether the issue's claim survives
its own tie policy.  It does: the inequality is unconditionally true for **any**
magnitudes, ties included; only the *uniqueness* of the argmin fails, and the
contract never claims it.

## 2. Query log

```
python3 scripts/mine_map.py check "2:4 sparse mask optimality squared error top-2 magnitude pruning" --external
Verdict: CLEAR_TO_MINE (exit 0)

cd /tmp/opencode/FloatLib && git log --oneline -1
7835e85 small updates to the readme!
grep -rniE "spars|topk|top_k|prun|n:m|nm_mask|mask" --include=*.lean . | grep -viE "BitVec|mask_bit"
# -> only bit-mask identifiers: fracMaskNat, signMaskNat, fractionMask, expMask
find . -name '*.lean' | wc -l
2158
```

Live sources queried on 2026-11-29:

| Source | Query | Result |
| --- | --- | --- |
| arXiv API | `abs:"2:4" AND abs:sparsity AND abs:proximal` | 2 hits, only `2501.18015` relevant |
| arXiv API | `abs:"2:4" AND abs:sparsity AND abs:optimal` | 8 hits, none states or proves mask optimality |
| arXiv API | `abs:"N:M" AND abs:sparsity` | 8 hits (TSENOR, NM-SpMM, STEP, MaxQ, …) — algorithm/engineering |
| arXiv API | `abs:"magnitude pruning" AND abs:optimal` | **0 hits** |
| arXiv `id_list` | `2501.18015, 2405.20935, 2505.23949, 2301.00774, 2610.28947, 2609.19352, 2212.02781` | all exist; titles/dates confirmed (§3) |
| OpenAlex | `search=optimal brain surgeon pruning` | OBS 1993 NIPS (no DOI, 1590 cites); OBS ICNN 1993 DOI `10.1109/icnn.1993.298572` (923 cites) |
| Crossref | `Second order derivatives for network pruning Optimal Brain Surgeon` | same ICNN 1993 record; no formal-verification relative |
| GitHub code search | `top2_mask_optimal language:Lean` | **0** |
| GitHub code search | `"2:4" sparsity optimal mask language:Lean` | **0** (Stage 1 also measured 0) |
| GitHub code search | `top-k mask optimality language:Isabelle` | **0** |
| GitHub code search | `magnitude pruning optimal language:Coq` | 2, both false positives: `agsb/nones` `tokeebs/ngrp.v` is a Gutenberg word-frequency corpus (`the 53097 / of 30966 / …`), mis-tagged as Coq |
| FloatLib clone (commit `7835e85`) | sparsity / pruning / N:M / top-k | **0** genuine hits; `mask` only as bit-field extraction |
| Local registry | `top2-mask`, `2:4` | absent |

Rate limit note: GitHub code search returned HTTP 403 on the last two queries
(`"structured sparsity" language:Lean`, `top2 language:Lean`); the remaining
counts are from Stage 1 plus the four queries above, and none of the retrieved
Lean files mention N:M masks.  The FloatLib clone is the authoritative negative
for the closest library.

## 3. Prior art and the gap

| Work | Venue / year | What it gives | Why the gap remains |
| --- | --- | --- | --- |
| Hassibi & Stork, **OBS** | NIPS 1993 (no DOI; ICNN 1993 version `10.1109/icnn.1993.298572`) | saliency `w_q² / (2 [H⁻¹]_qq)`; with `H = I` removal cost is `w_q²`, so dropping the smallest magnitudes is optimal | analytic, continuous, no ties discussed, **never formalised** |
| Frantar & Alistarh, **SparseGPT** | ICML 2023, arXiv:2301.00774 | layer-wise reconstruction with a **Hessian** metric; mask chosen by an iterative OBS-like procedure | non-identity metric: top-2 magnitude is explicitly *not* optimal; ours is the `H = I` corner |
| Frantar et al., **Sparsity × Quantization** | ICLR 2025, arXiv:2405.20935 | first proof that sparsity and quantisation are non-orthogonal (error terms interact) | proves non-orthogonality of *errors*, not that the **mask choice** changes; no tie policy |
| **2:4 proximal operator** | TMLR 2025, arXiv:2501.18015 | derives the proximal operator of a 2:4-constrained local squared loss with a correlation-aware regulariser; efficient per-group solution | unit-metric specialisation is the folklore top-2 rule; no statement of the tie-correct characterisation, no formalisation |
| **TSENOR** | 2025, arXiv:2505.23949 | transposable N:M masks as an optimal-transport problem | the hard part is the transposability coupling, not the per-group top-2 fact |
| **Is 2:4 Still Worth It?** | 2026, arXiv:2610.28947 | equal-bit empirical comparison of 2:4 vs. lower precision across GEMM operands | measurement study; mask optimality after quantisation is not addressed |
| **FloatLib** | 2026, arXiv:2609.19352 | large Lean 4 library for floating point, rounding, fixed-width kernels | 2158 `.lean` files, **zero** sparsity/pruning/mask theorems (§2) |
| QEBVerif | 2022, arXiv:2212.02781 | SMT/abstract-interpretation quantisation-error bounds for NN | not an ITP formalisation, no masks |

**Gap (precise).** No proof assistant contains the statement "for a group of four
reals, every 2-of-4 pruning discards at least the two smallest squared
magnitudes, with equality iff the separator holds".  The statement is textbook;
the *artifact* — a tie-explicit version in the same library as the quantisers it
composes with, plus the counterexample that stops the composition from being
naive — is what this task can publish.

## 4. The claim, checked

### 4.1 Model and quantifiers (frozen)

A 2:4 group is `w : Fin 4 → ℝ`.  The coordinates are given **already ordered by
non-increasing magnitude**:

```
|w 3| ≤ |w 2| ≤ |w 1| ≤ |w 0|
```

supplied as hypotheses `h23 h12 h01`; the proof never sorts, and the theorem is
invariant under permuting the indices of a sorted group.  `M : Finset (Fin 4)`
is the set of **pruned (dropped)** coordinates with `M.card = 2` (the six
choices); the retained mask is `Mᶜ`, also of cardinality two.  The error is the
dropped squared mass

```lean
def pruneError (w : Fin 4 → ℝ) (M : Finset (Fin 4)) : ℝ := ∑ i ∈ M, w i ^ 2
```

Ties in magnitude are **permitted everywhere**; there is no `w ≠ 0`, no
tie-free, and no distinctness assumption.

### 4.2 What is true (exhaustive check, exact rationals)

Python over 200 000 random integer/half-integer groups (all 6 masks each):

| Check | Violations |
| --- | --- |
| `w 2² + w 3² ≤ pruneError w M` for every 2-element `M` | 0 |
| `pruneError w M = w 2² + w 3² ⟺ ∀ i∈M, ∀ j∉M, |w_i| ≤ |w_j|` | 0 |
| attainment at `M = {2,3}` | 0 |

Witnesses of the three regimes:

| `w` | mask | `pruneError` | value `w2²+w3²` | separator |
| --- | --- | --- | --- | --- |
| `(4,3,2,1)` | `{2,3}` (drop 2,1) | 5 | 5 | holds |
| `(4,3,2,1)` | `{0,1}` (drop 4,3) | 25 | 5 | fails |
| `(1,1,1,1)` | any of the 6 | 2 | 2 | holds — **all six optimal** |
| `(3,2,2,2)` | `{1,2}`, `{1,3}`, `{2,3}` | 8 | 8 | holds (three optima) |

### 4.3 The convention trap (found in this G0 — must be frozen)

The Stage-1 sketch writes

```lean
w 2 ^ 2 + w 3 ^ 2 ≤ ∑ i ∈ M, w i ^ 2
```

while its prose defines `err(M) = Σ_{i∉M} w_i²` (`M` = **kept**).  The formula
is only the optimality statement under the first reading (`M` = **dropped**).
Under the second reading the same formula says "any retained pair keeps at least
the bottom-two mass", which is *true as well* but is not an optimality claim: in
`w = (4,3,2,1)` it is satisfied with equality by the **worst** mask `{2,3}`
(kept mass 5 = 2²+1²).  The optimality statement in kept form is the opposite
inequality `∑_{i∈K} w i² ≤ w 0² + w 1²` (`top2_kept_le`).

Consequences frozen into the contract:

- `pruneError` is a named definition, so `M` is the dropped set in the code and
  not only in the prose;
- the headline keeps the Stage-1 formula **verbatim** (so Stage-1's compiling
  sketch is reused, not restated);
- the kept form is a separate companion with the opposite inequality.

### 4.4 Tie policy (frozen)

The contract makes **no uniqueness claim**.  It freezes:

1. a `∀`-mask lower bound (headline) — true with arbitrary ties;
2. an attainment lemma at `M = {2,3}` — proves the bound is the *minimum*, so
   `w 2² + w 3²` deserves the name "optimal value";
3. the `=`-valued separator characterisation
   `pruneError w M = w 2² + w 3² ⟺ ∀ i∈M, ∀ j∉M, |w i| ≤ |w j|` — the boundary
   between "optimal" and "not optimal" is a **closed** condition, so ties in
   magnitude are exactly the masks that are optimal together;
4. an explicit non-uniqueness witness (`argmin_not_unique`).

The separator is stated about magnitudes, not about a chosen index order: any
deterministic implementation that picks "the two largest by `≥` with a fixed
index tie-break" satisfies it, and any attempt to claim *the* top-2 mask is
unique is refuted by `(1,1,1,1)`.

### 4.5 Operationally the interesting part: quantisation does not commute

`roundToInt` (`SilicaMine/Approx/UniformQuant.lean`) is `⌊x + 1/2⌋`, i.e.
ties-up, hence **sign-asymmetric**: `roundToInt (3/2) = 2` but
`roundToInt (-(3/2)) = -1`.  With `w = (2, 1.5, -1.5, 0)` and step `s = 1` the
second and third magnitudes tie, so both `{2, 3}` and `{1, 3}` are optimal
*dropped* sets before quantisation; after quantisation the dropped masses are

```
drop {-1.5, 0}  ->  |−1|² + 0² = 1        (kept values 2, 1.5)
drop {1.5, 0}   ->  | 2|²  + 0² = 4        (kept values 2, −1.5)
```

so "a mask that is optimal on the original weights is optimal on the quantised
weights" is **false** as stated.  The contract therefore does **not** claim
commutation; it records the counterexample (`tiebreak_matters`) and makes the
policy explicit: mask selection must be done either on the magnitudes before
quantisation with a frozen tie-break, or on the quantised values, or with a
sign-symmetric rounding.  This is the one place where a reader could otherwise
mistake the artifact for a composition theorem.

## 5. Feasibility (measured, not guessed)

`lake env lean research/tasks/top2-mask/sketches/Skeleton.lean` → exit 0,
26 s, `set_option autoImplicit false`, no `sorry`/`admit`.

| Lemma | Mathlib ingredient | Exact name / location |
| --- | --- | --- |
| `top2_mask_optimal` | 2-element set split | `Finset.card_eq_two` — `Mathlib/Data/Finset/Card.lean:801` |
| | square ↔ abs | `sq_le_sq` — `Mathlib/Algebra/Order/Ring/Abs.lean:122` |
| | 6-case enumeration | `fin_cases` + `simp_all` + `nlinarith` |
| `exchange_strict` | erase/sum split | `Finset.sum_erase_add` (to_additive of `prod_erase_mul`, `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:779`) |
| | strict square ↔ abs | `sq_lt_sq` — `Mathlib/Algebra/Order/Ring/Abs.lean:116` |
| `top2_mask_optimal_iff` (⟹) | insert/erase cardinality | `Finset.card_erase_of_mem` (`Card.lean:152`), `Finset.card_union_of_disjoint` (alias of `card_union_eq_card_add_card`, `Card.lean:592–595`), `Finset.sum_union`, `disjoint_singleton_right` |
| `top2_mask_optimal_iff` (⟸) | expand `∀ j : Fin 4` | `Fin.forall_fin_succ` + `Finset.mem_insert` / `mem_singleton` in `simp_all`, then `linarith` on squared separator facts |
| `top2_kept_le` | same as headline | `fin_cases` + `nlinarith` |
| `argmin_not_unique`, `top2_attained` | `simp` | — |
| `roundToInt_asym`, `tiebreak_matters` | already in `Approx.UniformQuant` | `roundToInt`, `quantize`, `norm_num` |

No sorting is needed anywhere: `Finset.sort`, `List.mergeSort` and order
statistics are **not** used, which removes the usual `Finset.max'`/`argmax`
friction.  The `⟸` direction of the characterisation needed one idiom that is
worth recording for the Miner: `simp_all [Fin.forall_fin_succ, Finset.mem_insert,
Finset.mem_singleton]` expands the universally quantified separator over the six
concrete pairs with their concrete complements, after which every goal is
linear in `w i ^ 2`.

## 6. Frozen claim

```lean
def pruneError (w : Fin 4 → ℝ) (M : Finset (Fin 4)) : ℝ := ∑ i ∈ M, w i ^ 2

theorem top2_mask_optimal (w : Fin 4 → ℝ)
    (h01 : |w 1| ≤ |w 0|) (h12 : |w 2| ≤ |w 1|) (h23 : |w 3| ≤ |w 2|)
    (M : Finset (Fin 4)) (hM : M.card = 2) :
    w 2 ^ 2 + w 3 ^ 2 ≤ pruneError w M
```

Companions (all in `contract.json` `formal.companions`):

```lean
theorem top2_attained (w : Fin 4 → ℝ) :
    pruneError w ({2, 3} : Finset (Fin 4)) = w 2 ^ 2 + w 3 ^ 2

theorem top2_kept_le (w : Fin 4 → ℝ)
    (h01 : |w 1| ≤ |w 0|) (h12 : |w 2| ≤ |w 1|) (h23 : |w 3| ≤ |w 2|)
    (K : Finset (Fin 4)) (hK : K.card = 2) :
    ∑ i ∈ K, w i ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2

theorem exchange_strict (w : Fin 4 → ℝ) (M : Finset (Fin 4))
    {i j : Fin 4} (hi : i ∈ M) (hij : |w i| < |w j|) :
    ∑ k ∈ M, w k ^ 2 < ∑ k ∈ M.erase i, w k ^ 2 + w j ^ 2

theorem top2_mask_optimal_iff (w : Fin 4 → ℝ)
    (h01 : |w 1| ≤ |w 0|) (h12 : |w 2| ≤ |w 1|) (h23 : |w 3| ≤ |w 2|)
    (M : Finset (Fin 4)) (hM : M.card = 2) :
    pruneError w M = w 2 ^ 2 + w 3 ^ 2 ↔ ∀ i ∈ M, ∀ j, j ∉ M → |w i| ≤ |w j|

theorem top2_error_le_two_thirdsq (w : Fin 4 → ℝ) (h23 : |w 3| ≤ |w 2|) :
    w 2 ^ 2 + w 3 ^ 2 ≤ 2 * w 2 ^ 2

theorem argmin_not_unique :
    pruneError (fun _ => (1 : ℝ)) ({0, 1} : Finset (Fin 4)) =
      pruneError (fun _ => (1 : ℝ)) ({2, 3} : Finset (Fin 4))
```

plus the quantisation pair `roundToInt_asym` and `tiebreak_matters`.

**Contribution, stated honestly**: a tie-explicit, machine-checked statement of
the folklore top-2 rule, its separator characterisation (not just the
inequality), and the counterexample that shows the rule does not survive
ties-up rounding.  The `⟸` half of the characterisation and the counterexample
are what a reader cannot get from OBS.

## 7. Explicit non-claims

- **Not new mathematics.**  With `H = I`, OBS's saliency is `w_q²`; magnitude
  pruning being optimal for squared error is textbook.  The `⟸` direction is a
  one-line exchange argument.
- **Unit metric only.**  No claim about the Hessian-weighted objective
  (OBS/SparseGPT).  In that metric top-2 magnitude selection is *not* optimal,
  and this task does not model it.
- **No uniqueness.**  The argmin may tie (all-equal magnitudes give six optima);
  the contract never says "the" optimal mask.
- **No quantisation commutation.**  `tiebreak_matters` is a counterexample, not
  a composition theorem: ties-up rounding is sign-asymmetric and the optimal
  mask can change (`1` vs `4` above).  Any composition claim would need a
  frozen tie policy or a sign-symmetric rounding, which is out of scope here.
- **Not N:M for general N, M.**  Only `N = 2`, `M = 4`, one group of four
  coordinates.  No transposable masks (TSENOR), no cross-group coupling, no
  global budget.
- **Not a statement about training, generalisation, accuracy or hardware.**
  No LLM experiment is reproduced or predicted; the empirical claims live in
  arXiv:2610.28947 and arXiv:2405.20935.
- **Not about FloatLib semantics.**  FloatLib is the negative prior-art check
  (no sparsity); nothing from it is re-proved or imported beyond
  `Approx.UniformQuant`'s `roundToInt`.

## 8. Kill criterion

Stop, or demote to an appendix inside another rounding × combinatorics task, if

1. any ITP development (Lean/Coq/Isabelle/ACL2) is found stating N:M mask
   optimality — then this is `DUPLICATE`, not `REFORMALIZATION`;
2. the separator `iff` fails to typecheck — then the contract keeps only the
   headline + attainment (`≤` form) and the tie section becomes prose (the
   inequality alone is still true and still formalisable);
3. the tie policy would need **uniqueness** to be meaningful — it does not:
   §4.4 freezes the value-level statement, and `(1,1,1,1)` is a standing witness
   against uniqueness;
4. the quantisation counterexample turned out to require a different rounding
   model than `Approx.UniformQuant.roundToInt` — it does not: `tiebreak_matters`
   compiles against the existing definition, and if `roundToInt` were changed
   the counterexample would have to be re-derived (killing criterion for the
   composition *claim*, not for the mask theorem).

Checked and **not** triggered: no formalisation found (§2, §3); the `iff`
compiles (§5); uniqueness is not used; the counterexample compiles against the
current `roundToInt`.

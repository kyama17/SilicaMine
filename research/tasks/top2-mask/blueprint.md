# Blueprint: `top2-mask` — 2:4 mask optimality under squared error

## Goal

Freeze the 2:4 mask problem as a statement about four reals with **ties
allowed**, prove that every 2-of-4 pruning discards at least the two smallest
squared magnitudes (value `w 2² + w 3²`, attained at `M = {2,3}`), characterise
the attaining masks by the separator `dropped ≤ kept` in magnitude, and record
that ties-up quantisation does not commute with mask selection.

No sorting, no order statistics, no `argmax`: the group has exactly four
coordinates and the proof enumerates the six dropped pairs.

## Frozen definitions and conventions (`SilicaMine/Approx/SparseMask.lean`)

```lean
/-- Squared mass of the pruned (dropped) coordinates of a 2:4 group. -/
def pruneError (w : Fin 4 → ℝ) (M : Finset (Fin 4)) : ℝ := ∑ i ∈ M, w i ^ 2
```

- `w : Fin 4 → ℝ` is one group, **given sorted**: hypotheses
  `h01 : |w 1| ≤ |w 0|`, `h12 : |w 2| ≤ |w 1|`, `h23 : |w 3| ≤ |w 2|`.
- `M` is the set of **pruned/dropped** coordinates with `M.card = 2`; the
  retained mask is `Mᶜ`.
- Ties are permitted; `pruneError` is the *only* new definition, so `M` means
  "dropped" in the code as well as in the prose (see `G0_novelty.md` §4.3 — the
  same formula with `M` read as "kept" is a different, much weaker claim).

Reading: the hardware keeps `Mᶜ` and zeroes `M`; the reconstruction error of the
group is `pruneError w M`.

## Frozen statements

```lean
theorem top2_mask_optimal ... : w 2 ^ 2 + w 3 ^ 2 ≤ pruneError w M          -- headline
theorem top2_attained  ... : pruneError w {2,3} = w 2 ^ 2 + w 3 ^ 2          -- the bound is the min
theorem top2_kept_le   ... : ∑ i ∈ K, w i ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2            -- retained form
theorem exchange_strict ... : ∑ k ∈ M, w k ^ 2 < ∑ k ∈ M.erase i, w k ^ 2 + w j ^ 2
theorem top2_mask_optimal_iff ... :
  pruneError w M = w 2 ^ 2 + w 3 ^ 2 ↔ ∀ i ∈ M, ∀ j, j ∉ M → |w i| ≤ |w j|
theorem top2_error_le_two_thirdsq ... : w 2 ^ 2 + w 3 ^ 2 ≤ 2 * w 2 ^ 2
theorem argmin_not_unique ... : pruneError (fun _ => 1) {0,1} = pruneError (fun _ => 1) {2,3}
theorem roundToInt_asym ...      -- ties-up is sign-asymmetric
theorem tiebreak_matters ...     -- quantised dropped masses 1 vs 4
```

A compiling reference proof of all nine is in `sketches/Skeleton.lean`
(exit 0, 26 s, axioms `[propext, Classical.choice, Quot.sound]`).

## Lemma DAG (leaf-first)

```
L0 pruneError (def)
 ├── L1 top2_mask_optimal  ................. headline, 6-case enumeration
 │    ├── L2 top2_attained ................ `simp [pruneError]`
 │    ├── L3 top2_kept_le ................. same 6 cases, opposite inequality
 │    ├── L5 top2_mask_optimal_iff
 │    │    ├── (⟹) L4 exchange_strict ..... sum_erase_add + card bookkeeping
 │    │    └── (⟸) L1 + squared separator + Fin.forall_fin_succ case bash
 │    ├── L6 top2_error_le_two_thirdsq .... w3² ≤ w2², linarith
 │    └── L7 argmin_not_unique ............ all-equal witness
 └── (independent) L8 roundToInt_asym ── L9 tiebreak_matters
```

**L1 `top2_mask_optimal`** — the whole combinatorial content.

`Finset.card_eq_two.mp hM` gives `M = {a, b}` with `a ≠ b`.  From the ordering
hypotheses derive the four squared comparisons

```
w 2² ≤ w 0²,  w 2² ≤ w 1²,  w 3² ≤ w 0²,  w 3² ≤ w 1²     (via sq_le_sq)
```

then `fin_cases a <;> fin_cases b <;> simp_all [pruneError] <;> nlinarith`
closes all six pairs (`4·4 = 16` syntactic cases, 6 after `a ≠ b`).  Each case is
linear in `w i ^ 2` because only the four comparisons above are used; no sorting
of `w` is ever performed.

**L2 `top2_attained`** — `simp [pruneError]`; makes "optimal value" honest
(L1 alone is only a lower bound over masks).

**L3 `top2_kept_le`** — the complement reading, with the *opposite* inequality
`∑_{i∈K} w i² ≤ w 0² + w 1²`.  Same six cases; keep it separate from L1 because
conflating the two readings is exactly the trap documented in G0 §4.3.

**L4 `exchange_strict`** — one rewrite:
`Finset.sum_erase_add` gives `∑_{k∈M} = ∑_{k∈M.erase i} + w i²`, and
`sq_lt_sq` turns `|w i| < |w j|` into `w i² < w j²`.

**L5 `top2_mask_optimal_iff`** — the tie characterisation.

- (⟹) Assume `pruneError w M = w 2² + w 3²` and suppose some dropped `i` has
  `|w j| < |w i|` for a retained `j`.  Then `M' = M.erase i ∪ {j}` is another
  2-element dropped set (`card_union_of_disjoint`, `card_erase_of_mem`,
  `card_singleton`) with `pruneError w M' < pruneError w M`, contradicting L1
  applied to `M'`.  `hsplit` is `Finset.sum_union` + `sum_singleton`.
- (⟸) From the separator derive `w i² ≤ w j²` for all `i ∈ M`, `j ∉ M`
  (`sq_le_sq`), then
  `fin_cases a <;> fin_cases b <;>
   simp only [pruneError, Fin.isValue] at hle hsq ⊢ <;>
   simp_all [Fin.forall_fin_succ, Finset.mem_insert, Finset.mem_singleton] <;>
   linarith`.
  `Fin.forall_fin_succ` is essential: it expands `∀ j : Fin 4` into four
  concrete conjuncts so that the concrete complements (`{1,2}`, `{0,2}`, …) are
  discharged by `simp`, after which every goal is linear.

**L6 `top2_error_le_two_thirdsq`** — the value is at most `2 w 2²`; equality at
`w 3² = w 2²`.  Used in the write-up to bound the worst group error by twice the
third-largest squared magnitude.

**L7 `argmin_not_unique`** — `w = (1,1,1,1)` makes every mask optimal; this is
the standing witness against any uniqueness claim (the contract has none).

**L8/L9 quantisation** — `roundToInt x = ⌊x + 1/2⌋` is ties-up, hence
`roundToInt (3/2) = 2` but `roundToInt (-(3/2)) = -1`; with `w = (2, 3/2, -3/2, 0)`
and step `1` the two admissible top-2 masks (drop `{2,3}` vs. drop `{1,3}`) have
quantised dropped masses `1` and `4`.  This is a **counterexample only**: it
shows the naive composition "optimal before quantisation ⇒ optimal after" is
false, and justifies freezing a tie policy (pick on quantised values, or on
pre-quantisation magnitudes with a fixed index tie-break, or use a sign-symmetric
rounding).

## Tie-policy scope (frozen)

| Question | Frozen answer |
| --- | --- |
| Is the optimal *value* unique? | Yes: `w 2² + w 3²`, attained by every restricting mask |
| Is the optimal *mask* unique? | **No** — never claimed; `(1,1,1,1)` gives six |
| What characterises attaining masks? | `∀ i∈M, ∀ j∉M, |w i| ≤ |w j|` — necessary **and** sufficient (L5) |
| What if `|w|` has ties? | Allowed; the separator is closed, so tied masks are all optimal |
| Quantisation ties | Out of the theorem; counterexample only (L9) |

Implementation contract implied by L5: any deterministic "top-2 by magnitude"
routine that breaks magnitude ties by index satisfies the separator and is
therefore optimal; a routine that breaks ties by the *quantised* value can pick
a different mask, which is legitimate but is a different policy (and, as L9
shows, is not equivalent).

## Acceptance plan (G4)

**Vacuity** (`audit/vacuity.lean`, all instances must have the hypotheses
inhabited and the conclusion non-trivial):

| instance | `w` | `M` | claim exercised |
| --- | --- | --- | --- |
| strict, non-trivial | `(4,3,2,1)` | `{0,1}` | `5 ≤ 25` |
| attainment | `(4,3,2,1)` | `{2,3}` | `5 = 5` |
| tie | `(1,1,1,1)` | `{0,1}`, `{2,3}` | both `2 = 2` |
| tie, three optima | `(3,2,2,2)` | `{1,2}`, `{1,3}`, `{2,3}` | all `8 = 8` |
| quantised tie-break | `(2,3/2,-3/2,0)`, `s = 1` | `{2,3}` vs `{1,3}` | dropped masses `1` vs `4` |

Closed by `norm_num`/`decide` on the concrete instance plus the theorem, so the
file fails if a hypothesis becomes unsatisfiable.

**Mutants** (`audit/mutants/*.lean`, each MUST fail `lake env lean`):

1. `mutant_strict` — headline with `<` instead of `≤`.  Killed at
   `w = (1,1,1,1)`, `M = {2,3}`: `2 < 2`.
2. `mutant_drop_h23` — headline without `h23` (ordering assumed only for the
   top pair).  Killed at `w = (1,1,1,10)`, `M = {0,1}`: `w2² + w3² = 101` but
   `pruneError = 2`.
3. `mutant_iff_orientation` — L5 with the separator flipped to
   `|w j| ≤ |w i|` (the "kept ≤ dropped" misreading).  Killed at
   `w = (3,2,2,2)`, `M = {1,2}`: the value is `8 = 8`, but the flipped
   condition demands `|w 0| ≤ |w 1|`, i.e. `3 ≤ 2`.

Optional 4th: `mutant_raise_rhs` — claim `w 1² + w 2² ≤ pruneError`; killed at
`w = (4,3,2,1)`, `M = {2,3}` (`13 ≤ 5`).

## Deliverables for Stage 3

1. `SilicaMine/Approx/SparseMask.lean` (namespace `SilicaMine.Approx`, imports
   `SilicaMine.Approx.UniformQuant` for `roundToInt`/`quantize`), wired into
   `SilicaMine.lean` and `scripts/check_axioms.lean`.
2. `audit/vacuity.lean` + three mutants as above.
3. `bash scripts/verify.sh` → 0; `python3 scripts/audit_runner.py research/tasks/top2-mask`.
4. Registry/ledger refresh (`lemma_index.py build`, `mine_map.py render`).

## Risks

| Risk | Mitigation |
| --- | --- |
| reader takes `M` as the kept set (Stage-1 sketch is ambiguous in prose) | `pruneError` makes the convention code-level; `top2_kept_le` states the other reading explicitly; G0 §4.3 has the `(4,3,2,1)`/`{2,3}` witness |
| uniqueness assumed implicitly | contract never says "the" mask; `argmin_not_unique` + `(1,1,1,1)` vacuity instance |
| the `⟸` direction needs order statistics | no: `Fin.forall_fin_succ` + six concrete cases; verified in the skeleton |
| `nlinarith` fragility on the 6 cases | only four squared comparisons are used, all from `sq_le_sq`; verified |
| over-reading as a quantisation composition theorem | L9 is a counterexample; `nl_spec` and non-claims say so explicitly |
| reviewer asks for general N:M | out of scope by construction (`Fin 4`); non-claim recorded |

# Blueprint: `sat-tree`

## Goal

Formalize the saturated reduction tree and prove that distributed saturation is
never better than one final clamp, with an explicit strict counterexample and a
tight additive error decomposition.

The chain-level building blocks are in
`SilicaMine/Approx/SaturatingAccum.lean`: `satClamp`, `satClamp_bounded`,
`satClamp_eq_self`, `satClamp_overflow_penalty`.

## Frozen definitions

```lean
inductive SatTree where
  | leaf : ℝ → SatTree
  | node : SatTree → SatTree → SatTree

namespace SatTree

def IsNode : SatTree → Prop
  | leaf _ => False
  | node _ _ => True

def evalSat (M : ℝ) : SatTree → ℝ
  | leaf x => x
  | node l r => satClamp M (evalSat M l + evalSat M r)

def evalExact : SatTree → ℝ
  | leaf x => x
  | node l r => evalExact l + evalExact r

def penalty (M : ℝ) : SatTree → ℝ
  | leaf _ => 0
  | node l r =>
      max 0 (|evalSat M l + evalSat M r| - M) + penalty M l + penalty M r

def fullTree : Nat → SatTree
  | 0 => leaf 1
  | d + 1 => node (fullTree d) (fullTree d)
```

## Lemma DAG

- **L1 `abs_clamp_le_abs_of_mem`**:
  if `-M ≤ y ≤ M`, then `|satClamp M s - s| ≤ |y - s|`.
  - case split on `s ≤ M` and `-M ≤ s`.
  - in range: `satClamp_eq_self`, left side zero.
  - above: `satClamp M s = M` (prove by antisymmetry from `satClamp_bounded`),
    then `s - M ≤ s - y` because `y ≤ M`.
  - below: `satClamp M s = -M`, then `-M - s ≤ y - s` because `-M ≤ y`.

- **L2 `evalSat_mem`**:
  for `0 ≤ M` and a non-leaf tree, `-M ≤ evalSat M t ≤ M`.
  - `cases t`; the leaf case is excluded by `IsNode`; the node case is
    `satClamp_bounded`.

- **T1 `satTree_error_le_penalty`**:
  `|evalSat M t - evalExact t| ≤ penalty M t` for every tree and `0 ≤ M`.
  - induction; node case is the triangle inequality through `a+b` plus
    `satClamp_overflow_penalty` and the two induction hypotheses.

- **T2 `final_clamp_optimal`** (contract theorem):
  `|satClamp M (evalExact t) - evalExact t| ≤ |evalSat M t - evalExact t|`
  for `0 ≤ M` and a non-leaf tree.
  - apply L1 with `y = evalSat M t` and L2.

- **T3 `distributed_strictly_worse`**:
  `∃ M t, 0 < M ∧ t.IsNode ∧ |satClamp M (evalExact t) - evalExact t| <
    |evalSat M t - evalExact t|`.
  - witness `M = 5`,
    `t = node (node (leaf 10) (leaf (-20))) (leaf 10)`.
  - `evalExact t = 0`; the inner node saturates to `-5`, the root to `5`;
    final clamp of `0` is `0`.  `norm_num [evalSat, evalExact, satClamp]`.

- **L3 `evalExact_fullTree`**: `evalExact (fullTree d) = 2^d`.

- **L4 `evalSat_fullTree_one`**: `evalSat 1 (fullTree d) = 1`.

- **L5 `penalty_fullTree_one`**: `penalty 1 (fullTree d) = 2^d - 1`.

- **T4 `penalty_tight_fullTree`**:
  `|evalSat 1 (fullTree d) - evalExact (fullTree d)| = penalty 1 (fullTree d)`.
  - rewrite L3--L5; `|1 - 2^d| = 2^d - 1` because `1 ≤ 2^d`.

## Acceptance

- `lake build SilicaMine.Approx.SatTree` and `lake build` exit 0.
- `#print axioms` for T2/T3/T4 shows only
  `{propext, Classical.choice, Quot.sound}`.
- G4: vacuity compiles; three mutants rejected:
  (a) claim equality of tree and final-clamp errors at the witness,
  (b) claim the final clamp can be worse than some tree,
  (c) drop the `M` bound in `evalSat_mem` (claim a leaf can be bounded).

## Notes

- The theorem is about **value-level** saturating trees, not the
  function-composition prefix tree of Papadantonakis et al. (FPT 2005).  Say so
  in the paper; saturated addition is not associative, and both objects are
  meaningful.
- The optimality is a projection fact: `evalSat` lands in `[-M,M]`, and the
  closest point of that interval to the exact sum is its clamp.  The value of
  the formalization is the exact tree accounting, the strict witness, and the
  audit trail, not a new inequality.
- Leaves may lie outside `[-M,M]`; only non-leaf roots are guaranteed in range.
  That is why `IsNode` appears in L2/T2.

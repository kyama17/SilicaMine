# Blueprint: `mx-scale-gap`

## Goal

Show that the factor-two **step** bound of `SilicaMine.Approx.MXScale` is not a
factor-two **error** bound.  For every `n` there is a block and an admissible
E8M0 ceil-scale whose realized subnormal error exceeds `n` times the error of
the ideal aligned scale, even though its step is still below twice the aligned
step.

## Frozen definitions

No new definitions.  Use `CeilScale`, `alignedScale`, `subnormalQuantize` from
`SilicaMine/Approx/MXScale.lean`.  The module may add the two rounding lemmas
below.

## Lemma DAG

- **L1 `roundToInt_eq_zero_of_mem`**:
  `0 ≤ y → y < 1/2 → roundToInt y = 0`.
  - unfold `roundToInt`; `Int.floor_eq_iff`; `linarith`.

- **L2 `roundToInt_eq_one_of_mem`**:
  `1/2 ≤ y → y < 1 → roundToInt y = 1`.
  - same recipe.

- **T1 `error_ratio_unbounded`** (contract theorem):
  for every `n : Nat`, there exist `amax S x` with `0 < amax`,
  `CeilScale amax S`, `0 < x`, `x ≤ 7 * alignedScale amax / 512`, and
  `(n : ℝ) * |subnormalQuantize (alignedScale amax) x - x| <
   |subnormalQuantize S x - x|`.

## Construction and proof sketch

Let `N = n + 3`, `t = 1/N` (so `0 < t ≤ 1/3`), and set

- `Sstar = 1 / (2 - t^2)`, `S = 1`, `amax = 448 * Sstar`,
- `x = (1/2 - t^2) / 512`.

Then `alignedScale amax = Sstar`, and:

1. `CeilScale amax 1`: `Sstar ∈ (1/2, 1]`, so
   `Sstar ≤ 1 < 2 * Sstar`; `1 = 2^0`.
2. `x` is in the subnormal range: `x ≤ 7 * Sstar / 512` because
   `1/2 - t^2 < 7 * Sstar` and `Sstar > 1/2`.
3. `subnormalQuantize 1 x = 0`: the grid coordinate is `1/2 - t^2`,
   which lies in `(0, 1/2)`, so L1 applies.
4. `subnormalQuantize Sstar x = Sstar / 512`: the grid coordinate is
   `(1/2 - t^2)(2 - t^2) = 1 - (5/2)t^2 + t^4`, which lies in
   `[1/2, 1)` for `t ≤ 1/3`, so L2 applies.
5. The realized errors are therefore `x` and `Sstar/512 - x`, and the goal
   reduces to
   `n * (Sstar - 1/2 + t^2) < 1/2 - t^2`.

Prove the reduced inequality with the bound
`Sstar - 1/2 = t^2 / (2*(2 - t^2)) ≤ t^2/3` (since `t^2 ≤ 1/3`), hence
`n * (Sstar - 1/2 + t^2) ≤ 4n t^2 / 3`, and
`4n t^2/3 < 1/2 - t^2` because, after multiplying by `6N^2`,
it is `8n < 3N^2 - 6`, i.e. `0 < 3n^2 + 10n + 21`.

## Acceptance

- `lake build SilicaMine.Approx.MXScaleGap` and `lake build` exit 0.
- `#print axioms error_ratio_unbounded` shows only
  `{propext, Classical.choice, Quot.sound}`.
- G4: vacuity witness compiles; three mutants are rejected:
  (a) claim the ratio is bounded by 2, (b) claim the step ratio can be 2,
  (c) reverse the error inequality at the witness.

## Notes

- The theorem is an existence statement for each `n`; it is not a statement
  about average-case blocks.  The companion evaluation script covers the
  distribution.
- The construction uses `amax` as a real parameter; it does not require a
  block of a fixed length.  For a paper, instantiate it with a block whose
  maximum is `amax` and whose other elements are zero.
- Do not claim the E8M0 step bound itself is wrong; it is correct.  The point
  is the step-to-error gap, caused by the rounding direction near underflow.

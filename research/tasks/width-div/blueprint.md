# Blueprint: `width-div` — W-bit truncation of the restoring divider

## Goal

Freeze the W-bit datapath model of the restoring divider, and prove the **sharp**
region on which the `2^-k` error guarantee survives the truncation, together
with the exact worst case outside it.

The unbounded-`Nat` invariant is **not** re-proved: it is FloatLib
`natQuotientSteps_div_mod` (`q_n = (a * 2^n) / den`).  The only new content is
what the W-bit shifter destroys before the division starts.

## Frozen definitions (`SilicaMine/Approx/WidthDivider.lean`)

```lean
/-- A W-bit shifter feeds a W-bit divider: shift left by `k`, keep the low `W`
bits of the shifted dividend, then divide by `b`. -/
def widthShiftDiv (W k a b : Nat) : Nat := ((a * 2 ^ k) % 2 ^ W) / b
```

Reading: `q̂ = widthShiftDiv W k a b` is the integer quotient, and `q̂ / 2^k` is
the fixed-point value the datapath reports; the exact value is `a / b`.
Quantifiers: `0 < b`, `b ≤ 2^W` (a W-bit divisor), `a` arbitrary (`a < 2^W` in
practice), `k, W : Nat`.  No `b ≤ a` normalisation.

Frozen: `widthShiftDiv` and the statements of
`width_div_feasible`, `width_div_sharp`, `width_div_error_le_one`,
`width_div_worst`.  A compiling reference proof is in `sketches/Skeleton.lean`.

## Why the absolute form

The issue's original phrasing was relative, `|q̂/2^k - a/b| ≤ 2^-k · (a/b)`,
which is false without `b ≤ a` (`a = 1, b = 3, k = 1`).  The absolute form is the
honest primary statement; the relative corollary is derived at the end and needs
`b ≤ a`.

## Lemma DAG (leaf-first)

```
L1 width_div_error_eq          (exact decomposition, ℝ)
 ├── L2 width_div_feasible      (m = 0 ⟹ error < 2^-k)          [headline, issue's claim]
 ├── L3 width_div_sharp         (⟸ L2; ⟹ m ≥ 1 forces error ≥ 2^-k)
 ├── L4 width_div_error_le_ratio (error ≤ a/b)
 │    └── L5 width_div_error_le_one  (a ≤ b ⟹ error ≤ 1)
 └── L7 width_div_worst_error   (witness: error = 1)
      └── L6 width_div_worst    (q̂ = 0 at k = W, a = b = 2^W - 1)
```

**L1 `width_div_error_eq`** — the only real work.

For `X = a * 2^k`, `m = X / 2^W`, `Y = X % 2^W`, `q = Y / b`, `s = Y % b`:

- `Nat.div_add_mod X (2^W)`: `2^W * m + Y = X`;
- `Nat.div_add_mod Y b`: `b * q + s = Y`;
- hence `X = b * q + (m * 2^W + s)` in `Nat`, and after casting,

  ```
  a/b - q/2^k = (X - b*q) / (b * 2^k) = (m * 2^W + s) / (b * 2^k)
  ```

  (`field_simp` with `b ≠ 0`, `2^k ≠ 0`; the Nat identity is transported with
  `rw [hX]; push_cast; ring`).

**L2 `width_div_feasible`** — `X < 2^W` gives `m = 0` (`Nat.div_eq_of_lt`) and
`Y = X` (`Nat.mod_eq_of_lt`), so the RHS of L1 is `s / (b * 2^k)` with
`s < b` (`Nat.mod_lt`); clear the positive denominator with `div_lt_iff₀`
(mathlib v4.36; `div_lt_iff` does not exist) and `field_simp`.

**L3 `width_div_sharp`** — `⟸` is L2.  For `⟹`, suppose `2^W ≤ X`; then
`m ≥ 1` (`Nat.div_eq_zero_iff_lt`), so `m * 2^W ≥ 2^W ≥ b`, hence the L1
numerator is at least `b` and the error at least `1/2^k`, contradicting `<`.

**L4/L5** — `m * 2^W + s ≤ X = a * 2^k` in `Nat` (`Nat.div_add_mod` +
`Nat.mod_le`), so the error is `≤ a/b`; with `a ≤ b` also `≤ 1`.
Do this inequality in `Nat` first (`omega` after normalising the product order
with `Nat.mul_comm`), then cast — `omega`/`linarith` will not do it after casting.

**L6/L7** — `(2^W - 1) * 2^W % 2^W = 0` (`Nat.mul_mod_right`) gives `q̂ = 0`;
then the reported value is `0` and the exact value is `(2^W - 1)/(2^W - 1) = 1`
(`div_self`, needs `W ≥ 1`), so the error is exactly `1`.

Optional **L8 (corollary, not frozen)** — for `b ≤ a`, divide the absolute bound
by `a/b > 0`: the relative error is `< 2^-k` exactly on the same region.

## Acceptance plan (G4)

**Vacuity** (`audit/vacuity.lean`), `W = 8`, `k = 4`:

| instance | `a` | `b` | claim exercised |
| --- | --- | --- | --- |
| inside, nonzero residual | 15 | 7 | `q̂ = 34`, error `1/56 < 1/16` |
| inside, exact | 15 | 15 | `q̂ = 16`, error `0` |
| boundary | 16 | 17 | `X = 2^8`, `q̂ = 0`, error `16/17 > 1/16` |
| worst case | `2^W - 1` | `2^W - 1` | `k = W`, error `1` |

Each is closed by `decide`/`norm_num` on the `Nat` side plus the theorem for the
real inequality, so the file fails if a hypothesis becomes unsatisfiable.

**Mutants** (`audit/mutants/*.lean`, each MUST fail `lake env lean`):

1. `mutant_no_truncation` — datapath forgets the `% 2^W` and claims
   `width_div_worst`.  Killed at `W = 2`, `a = b = 3`, `k = 2`: the untruncated
   quotient is `4`, not `0`.  Shows the truncation is not cosmetic.
2. `mutant_weak_threshold` — claims the non-strict region `a * 2^k ≤ 2^W` still
   gives `< 2^-k`.  Killed at `W = 8`, `k = 4`, `a = 16`, `b = 17`: error
   `16/17 > 1/16`.  Shows the inequality in `width_div_sharp` must be strict.
3. `mutant_drop_wrap_term` — states the decomposition with only the division
   residue, `a/b - q̂/2^k = s/(b * 2^k)` (the classic "the discarded high bits
   are zero" bug).  Killed at `W = 8`, `k = 4`, `a = 16`, `b = 17`: LHS `16/17`,
   RHS `0`.

Optional 4th: `mutant_error_le_one_unconditional` — claims `≤ 1` without
`a ≤ b`; killed at `W = 8`, `k = 4`, `a = 240`, `b = 17` (error `240/17`).

## Honest scope

- **Model is load-bearing.**  This task truncates the *shifted dividend*.  A
  datapath that instead lets the *quotient register* wrap,
  `q̂ = (a * 2^k / b) % 2^W`, has the different (weaker) exact threshold
  `a * 2^k < b * 2^W`; both models share the `k = W, a = b = 2^W - 1` witness.
  Only the shifter model is frozen here.
- **Not** an RTL claim; no SystemVerilog, no timing, no synthesis.  The divider is
  a `Nat` function, and the `k`-step recurrence is FloatLib's (cited, not
  re-proved, and not a dependency in `lakefile`).
- **Not** a rounding claim: floor/truncation only.  Nearest-even for the
  unbounded case is FloatLib `roundScaledQuotient_toNat`.
- The `2^-k` bound is a strict supremum inside the region, not attained there
  (`s < b`); it is attained as `1` only at the worst case, i.e. three orders of
  magnitude larger.  That gap is the point of `width_div_sharp`.
- The feasible region is non-empty exactly when `k < W`
  (`a < 2^(W-k)`), so `k ≥ W` makes `width_div_feasible` vacuous — the
  blueprint therefore instantiates the vacuity file at `k = 4 < W = 8`.

## Risks

| Risk | Mitigation |
| --- | --- |
| real-cast friction (`Nat` → `ℝ`, `2^k ≠ 0`) | already solved in `sketches/Skeleton.lean`, which compiles |
| mathlib rename (`div_lt_iff` → `div_lt_iff₀`) | exact names recorded in `G0_novelty.md` §4 and the skeleton |
| reader reads the theorem as an RTL result | non-claims above; the contract `nl_spec` says "integer datapath" |
| the `⟺` is the only interesting content | accepted: the task is classified REFORMALIZATION/artifact, not new mathematics |

# G0 novelty check: `width-div` — W-bit datapath truncation for the restoring divider

- **Task id**: `width-div` (issue #3, re-scoped to the W-bit truncation)
- **Date**: 2026-11-29
- **Source**: issue [#3](https://github.com/kyama17/SilicaMine/issues/3)
  "[theme] 近似除算器の相対誤差界（任意幅）"
- **Stage-1 survey**: [issue comment](https://github.com/kyama17/SilicaMine/issues/3#issuecomment-7248889029)
- **Original candidate** (issue): "a `k`-step restoring divider has relative error
  `≤ 2^-k`" — **dead**, it is a 3-line corollary of FloatLib and false without
  normalisation.
- **Re-scoped candidate** (this task): the **W-bit datapath truncation**, i.e. the
  region of `(a, b, k)` on which the truncated quotient still meets the `2^-k`
  bound, plus the exact worst case outside it.

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION** (hardware semantics / artifact): the unbounded-Nat theorem exists, the W-bit truncation does not |
| Duplicate? | **No** — FloatLib's `FixedWord/Quotient` proves *exactness under fit hypotheses*, never a truncation error bound or a region characterisation (§3) |
| Mathematical novelty | **None claimed**: the content is one exact decomposition plus a one-line threshold argument |
| Artifact novelty | a W-bit-datapath model and a **sharp iff** for the feasible region, machine-checked, with the worst case |
| Proceed to G1/Stage 3? | **Yes**, with the non-claims in §6 |
| Kill criterion (issue) | **Not triggered** (see §7) |

The decisive question for this G0 was whether FloatLib's module named
`FixedWord` already contains the fixed-**width** theorem.  It does not: “FixedWord”
there means “fixed word *size*” (`UInt64` / 2-limb `UInt128`), and every theorem
is conditioned on the value fitting, so the wrap never happens.  The truncated
datapath — where the shifted dividend is cut to `W` bits *before* the division —
is outside its model.

## 2. Query log

```
python3 scripts/mine_map.py check "fixed-width restoring divider truncation feasible region relative error" --external
Verdict: SIMILAR_EXISTS (exit 12)  -> only SilicaMine's own approx_mul / MXFP8 / BVDecideBridge;
                                      no divider target
python3 scripts/mine_map.py check "restoring division k steps absolute error 2^-k datapath width" --external
Verdict: CLEAR_TO_MINE (exit 0)
python3 scripts/mine_map.py check "fixed-point divider truncated quotient error bound width" --external
Verdict: SIMILAR_EXISTS (exit 12)  -> same approx_* artifacts, no divider
```

Live sources checked on 2026-11-29:

| Source | Query | Result |
| --- | --- | --- |
| Local clone `/tmp/opencode/FloatLib` (commit `7835e85`, 2026-11-27) | `Kernels/FixedWord/Quotient/{Proof,Runtime}.lean`, `Restoring128Proof.lean`, `CertifiedDivision/Proof.lean` | all quotient theorems read line by line; §3 |
| GitHub | `FloatLib` quotient / truncation | no truncation-error theorem (grep `truncat`, `relErr`, `feasible`: only un-related P3109/OCP/Decimal hits) |
| arXiv / OpenAlex | fixed-point divider error, formal verification of division | Kapoor, ARITH 2023 (IEEE-754 divider equivalence checking); FARAD (VLSID 2025, circuit-level); no analytic truncation bound |
| Flocq (in FloatLib) | `div_round_residual_flx` | rounding-level residual for a *normalised* format; says nothing about a W-bit shifter |
| Local registry | `width-div` | absent |

## 3. Prior art and the gap

### 3.1 FloatLib — what is actually there (API-verified, not inferred)

`FloatLib/Kernels/FixedWord/Quotient/Proof.lean` (709 lines, 6 statements):

| Theorem | Statement (abridged) | Hypothesis that kills the width question |
| --- | --- | --- |
| `natQuotientStep_spec` | `q' * den + r' = 2 * (q * den + r)`, `r' < den` | unbounded `Nat` |
| `natQuotientSteps_spec` | same after `n` steps, `* 2 ^ n` | unbounded `Nat` |
| `natQuotientSteps_div_mod` | `q_n = (a * 2^n) / den`, `r_n = (a * 2^n) % den` | unbounded `Nat` |
| `roundQuotientState_toNat` | native nearest-even = `Numerics.roundQuotientEven` | `den < 2^63`, `scaled / den + 1 < 2^63` |
| `isFloorQuotient_spec` | accepted candidate *is* the floor quotient | `guess < 2^63 - 1` |
| `roundScaledQuotient_toNat` | `roundScaledQuotient num den shift = roundQuotientEven ((num <<< shift) / den)` | `(num.toNat <<< shift) / den + 1 < 2^63` |

`CertifiedDivision/Proof.lean` adds `restoringCandidate_complete`,
`roundQuotient_toNat` (2-limb, `quotient + 1 < 2^128`) — again **equality to the
exact nearest-even value, under fit**.

`Flocq/Theory/Error/DivisionSqrt.lean`: `div_round_residual_flx` gives a residual
bound at a *floating-point rounding step*; a W-bit shifter that wraps before the
division is not expressible in that format model.

**Gap (precise)**: every FloatLib statement has the shape
`fit-hypothesis → value = exact`; none has the shape
`no-fit-hypothesis → error ≤ bound`, and none characterises the set of operands
on which the bound holds.  That characterisation is exactly the question a
fixed-point datapath designer asks ("do I need one extra bit of headroom?").

### 3.2 Other work

| Work | What it establishes | Why the gap remains |
| --- | --- | --- |
| FARAD, VLSID 2025 (10.1109/vlsid64188.2025.00021) | circuit-level verification of approximate restoring array dividers (corrector + equivalence) | no analytic error theorem, no parametric `k` |
| Moore–Lynch–Kaufmann, IEEE ToC 1998; Russinoff, LMS JCM 1998 | ACL2/ACL2-rTL proofs of AMD SRT dividers | IEEE-754 rounding, fixed architecture |
| Monniaux–Pain, arXiv:2207.08420 | verified 32/64-bit integer division via FP | fixed width, no error family |
| Kapoor et al., ARITH 2023 | formal verification methodology for FP dividers | equivalence checking, not an error region |
| Solovyev et al., arXiv:1707.02115 | verified finite-precision error-bound checker | needs a numeric certificate per instance; no closed-form region |

## 4. The claim, checked

### 4.1 Model (frozen)

A `W`-bit shifter feeds a `W`-bit divider; the `k`-step restoring loop is exact
once its operands fit (FloatLib `natQuotientSteps_div_mod`), so the only loss is
the truncation of the shifted dividend:

```lean
def widthShiftDiv (W k a b : Nat) : Nat := ((a * 2 ^ k) % 2 ^ W) / b
```

Quantifiers: `a` is any `Nat` (in practice `a < 2^W`), `b` is any `Nat` with
`0 < b` (in practice `b < 2^W`), `k, W : Nat`.  The result `q̂` is read as the
fixed-point value `q̂ / 2^k`; the exact value is `a / b`.  **No normalisation
`b ≤ a` is needed** for the absolute-error statements (it *is* needed for the
relative-error corollary).

### 4.2 Exact error decomposition (the whole proof)

Write `X = a * 2^k`, `m = X / 2^W`, `Y = X % 2^W`, `s = Y % b`.  Then
`X = (Y / b) * b + (m * 2^W + s)`, so

```
a/b - q̂/2^k  =  (m * 2^W + s) / (b * 2^k)        (exactly, in ℝ)
```

Three consequences, all machine-checkable in a few lines:

1. **Feasible region**: `m = 0` (i.e. `X < 2^W`) gives `s < b`, hence error
   `< 2^-k`.  This is the issue's implication.
2. **Sharpness**: if `m ≥ 1` then `m * 2^W ≥ 2^W ≥ b`, hence error `≥ 2^-k`.
   Therefore, for `b ≤ 2^W`,

   ```
   |q̂/2^k - a/b| < 2^-k   ⟺   a * 2^k < 2^W
   ```

   — a genuine **iff**, not just a sufficient condition.
3. **Worst case**: `m * 2^W + s ≤ X` gives error `≤ a/b`, so `a ≤ b` gives
   error `≤ 1`; and `k = W`, `a = b = 2^W - 1` gives `q̂ = 0`, error exactly `1`.

### 4.3 Brute force (Python, exact rationals)

| Check | Range | Violations |
| --- | --- | --- |
| `a·2^k < 2^W → error < 2^-k` | `W ≤ 6`, `k ≤ 7`, all `a`, all `b` | 0 |
| `error < 2^-k ⟺ a·2^k < 2^W` (`b ≤ 2^W`) | same | 0 |
| exact formula `error = (m·2^W + s)/(b·2^k)` | 2·10⁵ random, `W ≤ 12`, `k ≤ 14` | 0 |
| `error ≤ a/b`; `a ≤ b → error ≤ 1` | 2·10⁵ random | 0 |
| relative form `error/(a/b) < 2^-k ⟺ a·2^k < 2^W` (`b ≤ a`) | `W ≤ 6`, `k ≤ 7` | 0 |
| `k = W, a = b = 2^W - 1 → q̂ = 0`, error `= 1` | `W = 1..6` | confirms `1` |

Concrete vacuity witnesses (`W = 8`, `k = 4`):

| `a` | `b` | `q̂` | error | `2^-4 = 0.0625` | region? |
| --- | --- | --- | --- | --- | --- |
| 15 | 7 | 34 | 1/56 ≈ 0.0179 | below | inside (`240 < 256`) |
| 15 | 15 | 16 | 0 | below | inside |
| 16 | 17 | 0 | 16/17 ≈ 0.941 | above | outside (`256 = 2^8`) |
| 240 | 17 | 0 | 240/17 ≈ 14.1 | above | outside, `error > 1` since `a > b` |

## 5. Frozen claim

```lean
theorem width_div_feasible {W k a b : Nat} (hb : 0 < b)
    (hfit : a * 2 ^ k < 2 ^ W) :
    |(widthShiftDiv W k a b : ℝ) / 2 ^ k - (a : ℝ) / b| < 1 / 2 ^ k

theorem width_div_sharp {W k a b : Nat} (hb : 0 < b) (hbW : b ≤ 2 ^ W) :
    |(widthShiftDiv W k a b : ℝ) / 2 ^ k - (a : ℝ) / b| < 1 / 2 ^ k ↔
      a * 2 ^ k < 2 ^ W

theorem width_div_error_le_one {W k a b : Nat} (hb : 0 < b) (hab : a ≤ b) :
    |(widthShiftDiv W k a b : ℝ) / 2 ^ k - (a : ℝ) / b| ≤ 1

theorem width_div_worst (W : Nat) (hW : 0 < W) :
    |(widthShiftDiv W W (2 ^ W - 1) (2 ^ W - 1) : ℝ) / 2 ^ W - 1| = 1
```

A reference proof of all four (plus the exact decomposition
`width_div_error_eq` and the `≤ a/b` bound `width_div_error_le_ratio`) already
compiles in `sketches/Skeleton.lean`; axioms are
`[propext, Classical.choice, Quot.sound]`.  The Stage-3 job is the production
module, the audit and the write-up, not a search.

**Contribution, stated honestly**: the *characterisation* of the W-bit feasible
region (the `⟺`) and the exact worst case.  FloatLib's unbounded theorem makes
the `←` direction a corollary; the `→` direction and the model are new.

## 6. Explicit non-claims

- **Not** new mathematics.  The decomposition is `Nat.div_add_mod` applied twice.
- **Not** a claim about the unbounded model; that is FloatLib
  `natQuotientSteps_div_mod` and is not re-proved.
- **Model choice is load-bearing.**  Another defensible datapath truncates the
  *quotient register* instead: `q̂ = (a * 2^k / b) % 2^W`.  For that model the
  exact threshold is `a * 2^k < b * 2^W` (verified numerically, 0 violations),
  which is **weaker** than `a * 2^k < 2^W` and does **not** reproduce the issue's
  `k = W, a = b = 2^W - 1` witness as a *threshold* failure (it still returns
  `q̂ = 0`, so the witness itself survives).  The task fixes the shifter model and
  states the quotient-register model as a variant, never mixed.
- **Not** an RTL claim: no SystemVerilog, no timing, no synthesis.  The divider is
  a `Nat` function.
- **Not** a rounding claim: truncation (floor) only, no nearest-even.  FloatLib's
  `roundScaledQuotient_toNat` covers nearest-even *under fit*.
- The relative-error corollary needs `b ≤ a`; without it the relative claim is
  false (`a = 1, b = 3, k = 1`, as Stage 1 noted).
- The `error ≤ 1` statement needs `a ≤ b`; outside that regime the error grows
  like `a/b` (witness `a = 240, b = 17, W = 8, k = 4` gives `14.1`).

## 7. Kill criterion

Stop, or demote to an appendix, if

1. `sketches/Skeleton.lean` fails to typecheck (then the `⟺` is mis-stated);
2. a prior artifact already states an error bound (not merely exactness) for a
   truncated fixed-width divider — re-check FloatLib `main` and GitHub code
   search for `% 2 ^` next to `/` before Stage 4;
3. the quotient-register variant turns out to be the one the paper needs (then
   the headline changes to `a * 2^k < b * 2^W` and the `⟺` above becomes a
   `→`-only statement);
4. the region `a * 2^k < 2^W` were vacuous for every realistic `k ≥ W` — it is
   not: it is non-empty exactly when `k < W` (`a < 2^(W-k)`), which is the
   non-degenerate fixed-point regime.

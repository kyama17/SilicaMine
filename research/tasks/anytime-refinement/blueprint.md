# Blueprint: `anytime-refinement`

## Goal

Make latency **data dependent** in an approximate refinement.  The
implementation is an iterative loop with a residual test: stop when one step
moves less than a threshold.  The theorem must say that (a) the loop fits a
deadline and (b) its output meets the deadline's error budget, *without*
knowing the stopping time in advance.

The new ingredient relative to `Core.LatencyRefinement` is the a posteriori
certificate from the contraction gap: an observable step size bounds the
unobservable distance to the fixed point.

## Frozen definitions (`SilicaMine/Approx/AnytimeRefinement.lean`)

```lean
abbrev Budgeted (I O : Type) := Nat → I → O

def DeadlineRefines (obs : O → ℝ) (F : I → O) (C : Budgeted I O)
    (ε : Nat → ℝ) : Prop :=
  ∀ D inp, |obs (C D inp) - obs (F inp)| ≤ ε D

structure Contraction (f : ℝ → ℝ) (α : ℝ) : Prop where
  nonneg : 0 ≤ α
  lt_one : α < 1
  lipschitz : ∀ a b, |f a - f b| ≤ α * |a - b|

def iterate (f : ℝ → ℝ) : Nat → ℝ → ℝ

noncomputable def runResidual (f : ℝ → ℝ) (thr : ℝ) : Nat → ℝ → ℝ × Nat
  -- fuel-bounded loop; `(output, steps used)`

def affine (α c : ℝ) (x : ℝ) : ℝ := α * x + c
```

## Lemma DAG

- **L1 `deadlineRefines_mono`**: larger budget.
- **L2 `deadlineRefines_weaken`**: specification perturbation.
- **L3 `deadlineRefines_seq`**: horizontal composition; errors add through the
  downstream Lipschitz constant.
- **L4 `iterate_error`**: `|f^k x - x*| ≤ α^k |x - x*|`, by induction; the
  successor step is the Lipschitz bound and `pow_succ`.
- **L5 `residual_error`**: `|f x - x| ≤ (1 - α) δ → |f x - x*| ≤ δ`.
  - triangle inequality twice, `abs_sub_comm`, then cancel `1 - α > 0`.
- **L6 `runResidual_snd_le`**: the loop never exceeds its fuel.
- **L7 `runResidual_error`**: for any stopping time, the output is within
  `max (α^{k+1} |x - x*|) δ`; the stopping branch uses L5, the continuing
  branch uses L4 and the one-step contraction.
- **T1 `earlyExit_deadline`** (contract): L6 for the cost, L7 for the error,
  with the deadline side condition `c (k + 1) ≤ D`.
- **L8 `affine_contraction`**, **L9 `affine_fixedPoint`**: the concrete
  instance `x ↦ α x + c` with fixed point `c / (1 - α)`.

## Acceptance

- `lake build` and `bash scripts/verify.sh` exit 0.
- `#print axioms` for T1 and the main lemmas shows only
  `{propext, Classical.choice, Quot.sound}`.
- G4: vacuity instantiates `α = 1/2`, `c = 1`; three mutants are rejected:
  (a) the residual test without the `(1 - α)` factor,
  (b) an off-by-one iterate bound (`α^k` instead of `α^{k+1}`),
  (c) an early-exit loop that always stops after one step.

## Honest scope

- Real-valued iteration; floating-point rounding is not modelled.
- Uniform per-step cost `c`; no memory hierarchy or contention.
- Deterministic deadlines; no probability of missing a deadline.
- The affine instance is the non-vacuity witness; no neural network is verified.

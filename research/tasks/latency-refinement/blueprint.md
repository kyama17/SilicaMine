# Blueprint: `latency-refinement`

## Goal

Add the missing time index to `ApproxRefines`: a registered implementation
observes its input after a pipeline delay, so comparing it with a
combinational specification at the *same* cycle is impossible for any Moore
machine.  The relation `LatencyRefines obs ε l C F` compares the output at
cycle `t + l` with a stream specification `F` at cycle `t`, and the main result
is a `k`-stage pipeline of Lipschitz stages whose error is the sum of the
per-stage errors.

Scope note: throughput is deliberately *not* a third index.  `SeqCircuit`
accepts one input per cycle, so every design in this model is fully pipelined
with initiation interval one; stall- and backpressure-induced loss lives in
`SilicaMine.Protocol` (`valid`/`ready`).

## Frozen definitions

```lean
abbrev StreamSpec (I O : Type) := (Nat → I) → Nat → O

def LatencyRefines (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop :=
  ∀ (inp : Nat → I) (t : Nat),
    |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε

def register (init : α) : SeqCircuit α α α where
  init := init
  next _ i := i
  out s := s

def mapApprox (f : ℝ → ℝ) (e init : ℝ) : SeqCircuit ℝ ℝ ℝ where
  init := init
  next _ i := i
  out s := f s + e

abbrev PipeState : Nat → Type
  | 0 => ℝ
  | k + 1 => PipeState k × ℝ

def pipeApprox : (k : Nat) → (ℝ → ℝ) → (Nat → ℝ) → ℝ →
    SeqCircuit (PipeState k) ℝ ℝ
  | 0, f, e, init => mapApprox f (e 0) init
  | k + 1, f, e, init =>
      (pipeApprox k f e init).seq (mapApprox f (e (k + 1)) init)
```

## Lemma DAG

- **L1 `latencyRefines_mono`**: a larger budget is still valid.

- **L2 `latencyRefines_weaken`**: if `C` meets `F` within `ε` and `F` is
  pointwise within `δ` of `G`, then `C` meets `G` within `ε + δ`.
  - triangle inequality on the two observations.

- **L3 `register_eval_succ`**: `(register init).eval inp (t+1) = inp t`.
  - `rfl` by the definition of `run`/`eval`.

- **L4 `latencyRefines_register`**: inserting a register after `C` gives
  latency `l + 1` and the same budget.
  - rewrite `t + (l+1) = (t+l) + 1`, `seq_eval`, L3.

- **T1 `latencyRefines_seq`** (serial rule):
  `C₁` meets `F₁` within `ε₁` at latency `l₁`; `C₂` computes `f₂` within `ε₂`
  at latency `l₂`; `f₂` is `L`-Lipschitz on the observations.  Then
  `C₁.seq C₂` meets `f₂ ∘ F₁` within `L * ε₁ + ε₂` at latency `l₁ + l₂`.
  - triangle inequality through `f₂ (u (t+l₁))`
    (`seq_eval` gives `C₂` the stream `u k = C₁.eval inp k`).

- **L5 `mapApprox_latency`**: one stage has latency one and error `e`.
  - `eval inp (t+1) = f (inp t) + e`, then `|x + e - x| = e`.

- **T2 `pipeApprox_latency`** (contract theorem):
  a `k+1`-stage pipeline of 1-Lipschitz stages with per-stage errors `e i`
  has latency `k + 1` and error `∑ i ∈ range (k+1), e i`.
  - induction on `k`; the successor case is T1 with `L = 1`, `l₁ = k+1`,
    `l₂ = 1`, followed by
    `f ∘ f^[k+1] = f^[k+2]` (`Function.iterate_succ_apply'`) and
    `Finset.sum_range_succ`.

## Acceptance

- `lake build SilicaMine.Core.LatencyRefinement` and `lake build` exit 0.
- `#print axioms` for T1/T2 shows only
  `{propext, Classical.choice, Quot.sound}`.
- G4: vacuity compiles; three mutants rejected:
  (a) claim the one-stage map has latency zero,
  (b) claim the pipeline error is the first stage's error alone,
  (c) claim the pipeline latency is `k` rather than `k + 1`.

## Honest scope

- LID (Carloni et al.) and retiming preserve *function*, not a numeric error
  budget; they do not compose `ε` with a delay.  The novelty here is the
  machine-checked `ε`/latency composition, a reformalization, not a new
  theory of latency-insensitive design.
- The pipeline theorem assumes each stage is 1-Lipschitz.  For a stage with
  constant `L ≠ 1` the error becomes `∑ L^i e_i`; that generalisation is not
  formalized and is stated as such in the paper.
- Throughput is not modelled.  The paper says so and points at the protocol
  library.

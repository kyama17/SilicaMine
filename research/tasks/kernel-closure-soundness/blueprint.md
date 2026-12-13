# Blueprint: `kernel-closure-soundness`

## Goal

Add a **witness-indexed, kernel-checked classification of mutant survival** to
the frozen deadline-indexed refinement API, in one new additive module
`SilicaMine/Spec/ClosureSoundness.lean`. A reachable gap witness between the
golden goal and the mutated goal, plus uniqueness of the observable inside a
certified `CostRefines` deadline window, must refute the mutant's claim to meet
the golden contract; survivors are classified by refinement witnesses, not by a
`decide` over a frozen mutant list. Contribution is the *certainty* of the
witness connection, **not** a mathematical novelty and **not** the closure-
soundness paper's simulation metric. Classification: **REFORMALIZATION /
artifact extension** (issue #74, G0 2026-12-13).

## L0 — Reusable API (frozen, imported only)

| Layer | Declaration | Role |
| --- | --- | --- |
| Circuit | `SeqCircuit`, `SeqCircuit.eval`, `SeqCircuit.run`, `run_succ` (`Core/Circuit.lean`) | `eval inp (t+k)` is the evidence value at a cycle inside the deadline window. |
| Deadline refinement | `CostRefines obs D C evt goal`, `costRefines_mono`, `costRefines_of_latencyRefines` (`Core/CostRefinement.lean`) | **Substrate.** `costRefines_mono` is deadline monotonicity, NOT the contrapositive of a spec gap (Stage 1 correction). |
| Latency refinement | `LatencyRefines`, `StreamSpec`, `latencyRefines_weaken` (ε+δ upper bound), `latencyRefines_mono` (`Core/LatencyRefinement.lean`) | Boundary witness F4 only; explicitly not the novelty core. |
| Concrete revealing observable | `xTaintCountW`, `xTaintCountW_pos_of_x` (`Spec/StatefulXDetectorWidth.lean`) | Available as an optional concrete observable layer; no new theorem about it is claimed. |

SHA-256 values for every reused file are in `contract.json` (measured
2026-12-13). No file in `SilicaMine/Core/` or the detector library is edited.

## L1 — New definitions (new module only, frozen at G1)

```lean
def DeadlineWitnessUnique {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop) : Prop :=
  ∀ inp t, evt inp t → ∀ k k' : Nat, k ≤ D → k' ≤ D →
    obs (C.eval inp (t + k)) = obs (C.eval inp (t + k'))

def HasGapWitness {I : Type} (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ) (δ : ℝ) : Prop :=
  ∃ inp t, evt inp t ∧ |goal' inp t - goal inp t| > δ

inductive BugClass {S I O : Type} (obs : O → ℝ) (D : Nat)
    (C : SeqCircuit S I O) (evt : (Nat → I) → Nat → Prop)
    (goal goal' : (Nat → I) → Nat → ℝ) (δ : ℝ) : Prop
  | revealed   : HasGapWitness evt goal goal' δ → BugClass ...
  | tolerated  : ¬ HasGapWitness evt goal goal' δ →
                 (∃ inp t, evt inp t ∧ goal inp t ≠ goal' inp t) → BugClass ...
  | equivalent : (∀ inp t, evt inp t → goal inp t = goal' inp t) → BugClass ...

def constOneCircuit : SeqCircuit ℝ Bool ℝ where     -- D=3 vacuity witness
  init := 0; next s _ := s; out s := s + 1
def stepToOneCircuit : SeqCircuit ℝ Bool ℝ where    -- D=1 ambiguity counterexample
  init := 0; next _ _ := 1; out s := s
abbrev EvtB / Evt0 / Goal0 / Goal1  -- event t=anything / t=0; goals 0 / 1
```

**Why `DeadlineWitnessUnique` is necessary**: `CostRefines` asserts only
`∃ k ≤ D`. Two refinements of one circuit to two different goals can use
`k ≠ k'`, so the observations need not be comparable. F6 below exhibits exactly
such a circuit; any proof that omits the uniqueness hypothesis is wrong.
`BugClass` is `Prop`-valued and witness-indexed, **not** a computable classifier
over a frozen mutant list (kill K3).

## Feasibility decision node (resolved at G0, re-check at G2/G3)

```
Q: Does the reveal close without a new window property, i.e. from
   costRefines_mono / latencyRefines_weaken alone?
   ├─ YES → KILL as DUPLICATE / engineering note. Do not open G3.
   └─ NO  → Does the reveal close with DeadlineWitnessUnique?
             ├─ NO  → STUCK: <file> <lemma> <error>; keep closed prefix.
             └─ YES → proceed; demote latencyRefines_reveals_mutant (F4)
                      to a boundary witness and keep F1/F2 as headline.
```

G0 evidence: `costRefines_reveals_mutant` (F1), `survivor_iff_no_witness` (F2),
`closureClass` (F3), `latencyRefines_reveals_mutant` (F4), the D=3 vacuity
witness (F5), the D=1 counterexample (F6) and all supporting lemmas were
written in `/tmp/opencode/ClosureSoundCheck{,2,3}.lean` and compiled with
`lake env lean` → **exit 0** on 2026-12-13. F1's proof: two witness
extractions, `huniq` rewrite, `linarith` to `goal inp t = goal' inp t`, then
`rw [heqgoal, sub_self, abs_zero]` and `linarith`. These temporary files are
**not** repo deliverables.

## Lemma DAG (leaf first)

```
L0  Core/Circuit.lean + Core/CostRefinement.lean + Core/LatencyRefinement.lean
    (FROZEN; run/eval, CostRefines, costRefines_mono, latencyRefines_weaken)
     |
L1  DeadlineWitnessUnique / HasGapWitness / BugClass /
    constOneCircuit / stepToOneCircuit / EvtB / Evt0 / Goal0 / Goal1  (new)
     |
    +------------------+-------------------+--------------------+
    |                  |                   |                    |
L2  F1 costRefines_    F2 survivor_iff_    F3 closureClass     F4 latencyRefines_
    reveals_mutant     no_witness          (by_cases on        reveals_mutant
    (C1, reveal)       (C2, novelty core)  witnesses)          (BOUNDARY ONLY,
    |                  |                   |                   weaken-derived)
    |                  +---------+---------+                    |
    |                            |                             |
L3  F5 closureSound_revealed_nonvacuous (D=3, gap 1 > 1/2)      |
    F6 closureSound_window_ambiguous_counterexample (D=1) ------+
    (kill K1/K4; F6 kills any mutant that drops huniq)
     |
L4  G4 audit: vacuity.lean, 3 mutants (+ >=1 indep_*), crosscheck.py,
    axiom whitelist, faithfulness review
     |
L5  G5: import in SilicaMine.lean, #print axioms, verify.sh, index refresh
```

## Stage 3 (G3) plan

1. Copy only the **signatures** into
   `research/tasks/kernel-closure-soundness/sketches/Skeleton.lean` with
   `set_option autoImplicit false`; run
   `lake env lean <skeleton>` (G2 gate). No sorries in the production module.
2. Query `python3 scripts/lemma_index.py search "CostRefines deadline witness refinement gap"` before mining; reuse the L0 lemmas, never re-prove them.
3. Prove L1 → L2 → L3 in the new module in a separate worktree. Any 3-retry stall → `STUCK` with the exact file/lemma/error; never weaken a signature.
4. `lake build SilicaMine.Spec.ClosureSoundness` exit 0, zero `sorry` / `admit` / custom axiom (G3 gate).

## Stage 4 (G4) audit plan

- **Vacuity**: `audit/vacuity.lean` must compile and prove F5 and F6. F5's golden goal is 0 while the sampled observation is 1; F6 shows the window can host two different witnesses, so `DeadlineWitnessUnique` is non-trivial. A proof using only `norm_num` on the gap is rejected (K1). If the only window-unique witness is a globally constant observation (F5) and no non-constant instance can be exhibited, K1 fires and the task is demoted.
- **Mutants**: (1) drop `huniq` → killed by F6; (2) `closureClass` as `decide` over a frozen list → killed by F5 + F2 (K3); (3) drop `hgoalMut` from F2 → killed by `constOneCircuit` with `goal = Goal1`, `goal' = Goal0` (golden refinement holds, gap witness exists). Reviewer adds `>=1` `indep_*` mutant from the contract only. 100% must be killed.
- **Crosscheck**: `scripts/crosscheck/kernel-closure-soundness.py`, stdlib only, `fractions.Fraction`; re-implement the two concrete circuits over cycles 0..10, check D=3 window uniqueness with observation 1 at k=0..3, gap `1 > 1/2`, D=1 ambiguity (`0` at t=0, `1` at t=1), zero-tolerance gap `1 > 0`, and two sabotage variants that must fail. Final line from `Checker.finish()` with `pass: true`.
- **Axioms**: `#print axioms` inside `[propext, Classical.choice, Quot.sound]` (`closureClass` may use `Classical.choice`).
- **Faithfulness**: independent reverse-translation must confirm F1 is about `CostRefines` (event predicate + existential per-event witness + window uniqueness), not a relabelled `latencyRefines_weaken` and not a list enumeration.

## Stage 5 (G5) plan

Merge only the new module branch; add one import line to `SilicaMine.lean` and one `#print axioms` block to `scripts/check_axioms.lean` (both hashes fixed in the contract); run `bash scripts/verify.sh` (exit 0); refresh `lemma_index.py build` and `mine_map.py render`; record the new module hash in `research/logs/proof_log.jsonl`. No commit, push, label change or publication is performed by this Stage 2 agent.

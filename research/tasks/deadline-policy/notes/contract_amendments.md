# G4 amendments to the frozen `deadline-policy` contract

The headline `policy_crossover_iff` and every frozen definition are used exactly
as frozen in `contract.json`: same binders (`{v : ℝ≥0} {η m : ℝ} {n T : ℕ}`),
same hypotheses (`hv hη0 hη1 hn hm hT`), same statement, and `Is24Optimal`,
`maskConst`, `crossoverBudget`, `scoreRadius`, `maskScoreBound`, `rounds24` are
byte-identical to the frozen text (modulo line wrapping).  `definitions_frozen`
hashes are unchanged.

Two **metadata** entries were amended at Stage 4.  `contract.json` records both
under `amendments`.

## 1. `mask_score_sharp` was transcribed with a wrong witness

Frozen text:

```lean
theorem mask_score_sharp :
    |(3 : ℝ) * 0 + 1 * (1 / Real.sqrt 2) + 0 + 0| = maskScoreBound |(1 : ℝ)| 1
```

Evaluated at `w = (3,1,1,1)`, `x = (0,0,1,1)/√2` this reads
`|1/√2| = maskScoreBound |1| 1`, i.e. `0.707 = √2`, which is **false**: three of
the four summands are placed on the wrong coordinates, so the witness is
evaluated on `x = (0,1/√2,0,0)` rather than on `x = (0,0,1/√2,1/√2)`.  The
`√2 = √2 · s₂ · ‖x‖₂` sharpness claim needs the two dropped coordinates to be
the non-zero ones, because the pair bound `two_coord` is attained only when the
two coefficients are equal (`p = q = 1`) and the two inputs have equal magnitude.

Corrected companion (what `SilicaMine/Approx/DeadlinePolicy.lean` proves under
that name, and what `acceptance.vacuity_obligations` already says):

```lean
theorem mask_score_sharp :
    |(3 : ℝ) * 0 + 1 * 0 + 1 * (1 / Real.sqrt 2) + 1 * (1 / Real.sqrt 2)|
      = maskScoreBound |(1 : ℝ)| 1
```

Right side: `1/√2 + 1/√2 = √2 = maskScoreBound 1 1`.  Vacuity also discharges
the same fact under an `Finset` formulation (`mask_attained` in
`audit/vacuity.lean`, with `xSharp` summing to `1`), and
`top2_error_le_two_thirdsq` is attained at the same `w` (`top2_attained_at_sharp`),
so the two halves of the sharpness story use one witness.

Why this is not a weakening: no hypothesis was added, no conclusion dropped, no
frozen definition touched, and the corrected statement is *stronger* on the
point that matters (it is true and it pins the direction of the 2:4 group).
Precedent for recording companion corrections in `notes/`:
`research/tasks/cdc-latency/notes/frozen_counterexamples.md`.

## 2. `acceptance.crosscheck` added

`main` (`7134bb8`) adds `scripts/crosscheck/deadline-policy.py` after the G1
contract was frozen.  `audit_runner.py` discovers it by task id and folds it into
G4, so the contract now names it.  It passes (1813 checks).

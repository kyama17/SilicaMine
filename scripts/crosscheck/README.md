# Independent Verifier cross-checks

`scripts/audit_runner.py` runs, in addition to the vacuity witness and the
mutants, an **independent cross-check**: a second implementation of the numeric
content of a contract, written from `research/tasks/<id>/contract.json` rather
than from the Lean proof.

Why: the audit so far answers "does the statement reject broken
implementations?" (mutants) and "is the statement non-vacuous?" (witness).  It
does not answer "is the Lean model the thing we claimed in prose?".  A
cross-check is the cheap part of ETRIEL's Independent Verifier: exact
arithmetic, no Lean, no shared code with the proof.

## Protocol

- Location: `scripts/crosscheck/<task_id>.py` (shared) or
  `research/tasks/<task_id>/audit/crosscheck.py` (task-local, takes precedence).
- Standard library only; `fractions.Fraction` for exact arithmetic,
  `decimal` with ≥ 50 digits only where `exp`/`tanh` is unavoidable.
- The script prints its findings and ends with one JSON line:

  ```json
  {"task_id": "width-div", "checks": 10433, "failures": [], "pass": true}
  ```

- Exit `0` on pass, `1` on any failure.  `audit_runner.py` folds the result into
  the G4 verdict and records it in `research/logs/proof_log.jsonl`; `claims.py`
  surfaces it as `g4.crosscheck` and `checks.crosscheck`.

## Available

| Task | Arithmetic | What it checks |
| --- | --- | --- |
| `width-div` | `Fraction` | closed form, (i) fit ⇒ 0 ≤ err < 2^-k, (ii) the 2^-k guarantee holds exactly on the fitting region, (iii) `a ≤ b` ⇒ err ≤ 1, (iv) worst case exactly 1 |
| `softmax-l1` | `Decimal`, 60 digits | headline bound on a deterministic grid, translation invariance, the n = 2 closed form `2 tanh (r/2)`, ratio → 1 and refutation of every constant < 1 |
| `top2-mask` | `Fraction` | all six masks: optimum, attainment, the separator iff, the `2 w2²` bound, the exchange lemma, ties-up rounding and the quantisation counterexample |
| `yosys-translator` | netlist | evaluates the checked-in Yosys JSON cell by cell and compares it with a hand transcription of `rtl/skid_buffer.sv` over all 16 states × 8 inputs, the async reset, and a 3-cycle trace (543 checks); catches emitter mistakes the Lean equality cannot see |
| `rtl-arbiter` | integer | re-implements `rtl/rr_arbiter.sv` at `N_REQ = 4` and checks totality, that the grant is the *first* request at or after `ptr` (a rotated scan would pass a shape-only test), the pointer advance, the 20-state invariant containing the 8 reachable states, and the four claimed corollaries incl. starvation freedom within `N+2` |
| `yosys-param` | netlist family | checks the six-width family the emitter reads: same cell inventory at every `W`, every connection is a constant or `k*W` across the family, and each member simulated bit-accurately equals `rtl/skid_buffer.sv` at that width (9,823 checks); catches a mis-scaled connection or a member that is not the RTL |
| `deadline-policy` | `Decimal`, 50 digits | pins the budget `K = 2v log(2n/η)` (= 10 at the witness point, `10 + log 4` at `n = 4`), the `6 + 4√2` identity, the crossover equivalence over a grid, the boundary just below and above, and the two witnesses; catches a flipped inequality, a dropped square root and the `log(2/η)`-for-`log(2n/η)` slip |
| `sync-fifo-rtl` | integer | comparison wrap = wrap mod `D`, the two width lemmas, and a cycle-exact RTL model (`in_ready`/`out_valid` combinational) against a list queue for `D = 1..5, 8`, checking the invariant and `abs` every cycle |
| `arbiter-liveness` | integer / bit replay | independent closed forms for the pinned N=4 (18-cell) and N=8 (26-cell) `prim_arbiter_ppc`: 5/9 reachable top-closed masks x 16/256 requests x 4/8 indices, bounded response within `k<=4`/`k<=8`, the rank-step disjunction, the three vacuity traces, the three mutants and a sabotage switch that must be detected |
| `cdc-fifo-async` | integer / bit replay | independent 3-bit `dec2gray`/`gray2dec` and `resolve` over all pointer/code/mask pairs, an explicit BFS over the two-stage nondeterministic resolve semantics (stale $k\le2$, occ $\le4$), the three two-clock vacuity traces, three mutants, the measured F2 verdict (clean deterministic replay does **not** kill the binary mutant; six ghost masks under `resolve`) and a one-bit Gray sabotage switch |

## Writing one

1. Read `nl_spec`; write the model again, from scratch.
2. Sweep boundaries: equality cases, ties, the sharpness limit, `0`, `1`, the
   smallest and largest admissible parameters.
3. Sabotage the model on purpose (ceiling instead of truncation, `<` instead of
   `≤`, off-by-one modulus) and confirm the check fails.  A cross-check that
   cannot fail is decoration.
4. Keep it under a second of runtime; `audit_runner` runs it every time.

## Scope

A cross-check is evidence about the *numeric* model, not a proof, and it does
not check the Lean statement itself (that is the Stage 4 faithfulness review).
Tasks with no arithmetic contract (e.g. pure API/engineering work) may omit it;
`audit_runner` then reports `crosscheck.ran = false` and does not fail.

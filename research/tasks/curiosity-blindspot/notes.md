# Notes — curiosity-blindspot (issue #48)

## 1. Measured loop (frozen pins)

- Source JSON: 49 cells, SHA `7be1fd1f…`, OpenTitan `d1ab82d`, Yosys 0.71.
- Mutants: 17 deterministic edits (`scripts/spec_blindspot/mutate.py`).
- Cases per mutant: **2,304** = 4 wptr × 4 rptr × 2 underRst × 3 storage ×
  2 rst × 4 handshake bits × 3 payloads.
- Baseline mirror of the Lean spec: **holds** on all reachable rst=1 cases.
- Survivors (functional difference, no exposed-theorem violation): see
  `data/survivors.json`. All five survivors change only raw
  `full_o`/`depth_o`, already listed as non-claims of paper 7.
- The first draft of the oracle omitted `underRst`; reviewer caught that
  `under_no_reset` is killed by the generated step (underRst clears on every
  reset-deasserted edge). The oracle now mirrors this, so it is counted as
  killed, not as a survivor. The audit mutant remains and is killed.

## 2. Boundaries

- The bit-accurate evaluator is a copy of the G4 cross-check's cell semantics
  without its SHA/census gate.  It is trusted, not proved.  The Lean kernel
  checks only the *theorems*, exactly as in paper 7.
- "Survival" is relative to the frozen observable spec.  A mutant that only
  changes unreachable states (`underRst=1`, `w = r+3`) does not count as a win.
- Templates are human-pinned.  `--prompts` exports LLM prompts for extra
  candidates, but no model output is consumed automatically.

## 3. First closed blind spot

- Mutant `full_eq_empty` rewires `full_o` to the empty comparator (`wptr == rptr`).
  It differs from the original at the empty state (`full_o` 0→1) and violates
  no theorem of `YosysPrimFifo`.
- New theorem `primFifo_full_o_iff_count_eq_two` in
  `SilicaMine/Spec/PrimFifoObservables.lean` kills the mutant at that state.
  The raw cone is decoded by `gFull`, checked against the netlist on all 128
  control assignments (128/128) before admission.
- `primFifo_depth_o_eq_count` closes the four surviving depth mutants;
  `gDepth` is validated on the 96 in-domain assignments (`w = r+3` excluded,
  where `depth_o = 3`).

G4 (final): vacuity 103.8\,s; 4/4 mutants killed (1 independent); cross-check 55 checks PASS.  `workflow.py check`, `claims.py check`, `check_papers.py` and `check_counts.py --strict` all PASS.

## 4. Non-claims

No autonomous mathematical discovery, no completeness, no synthesis/timing,
no re-proving of the OpenTitan shim.  This is a REFORMALIZATION of the loop
with a narrow NEW integration (kernel-checked repair of a discovered blind spot).

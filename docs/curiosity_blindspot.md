# Curiosity-driven specification blind-spot mining (issue #48)

This is an **additive** tool around the frozen `opentitan-fifo` contract.  It
reverses the usual G4 direction: instead of asking "do all human mutants die?",
it asks **"which functional mutants does our spec fail to notice?"** and then
repairs the spec with a kernel-checked theorem.

## Loop

1. `mutate.py` — 17 named, deterministic edits of the pinned 49-cell Yosys
   JSON (mux arms/selects, comparator constants, pointer increments, port
   rewrites, reset disable, storage bit order).
2. `filter.py` — evaluates baseline and all mutants on 2,304 concrete cases.
   A mutant must differ from the baseline (`neq`) and must not violate the
   Python mirror of `toRtl` / `primFifoInv` / `rtlFifoStep 1` / `FifoOutput`
   on reachable states (`survives`).  Differences confined to raw
   `full_o`/`depth_o`/`err_o` are tagged `known` (already documented
   non-claims of paper 7).
3. `score.py` — exact rational `C_mut` (surprise × impact × novelty with
   hard gates) and `C_spec` (kill gain × non-triviality / complexity^0.7).
4. `synthesize.py` — pinned theorem templates for the surviving channels;
   exports optional LLM prompts but never trusts model output.
5. Lean — the candidate is admitted only after `lake env lean` accepts the
   proof; a new theorem is always about the abstract protocol, never about a
   cycle number or an internal net name.
6. `audit_runner.py` + `scripts/crosscheck/curiosity-blindspot.py` — the mutant is
   killed by the new theorem, and the score arithmetic is independently
   recomputed.

Run it with:

```bash
python3 scripts/spec_blindspot/run_loop.py        # writes research/tasks/curiosity-blindspot/data
python3 scripts/crosscheck/curiosity-blindspot.py      # final line: JSON, pass=true
```

Mutant JSON files live only in `/tmp/opencode/spec-blindspot/`; the repo keeps
the manifest (ids, SHA-256, descriptions) and the reports.

## What this is not

- Not autonomous mathematical discovery: templates are human-pinned and the
  kernel is the acceptance gate.
- Not complete: the mutation set is finite and syntactic, pinned to one image.
- Not a replacement for the OpenTitan adaptation or the Yosys trusted base.

See `research/tasks/curiosity-blindspot/G0_novelty.md` for prior art and the
falsifiers, and `contract.json` for the frozen theorem statement.

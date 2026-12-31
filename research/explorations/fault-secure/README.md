# fault-secure — synthetic fault-injection probe (T-013)

Exploration probe for the non-Lean chip-verification exploration (T-013).
It reuses the existing #148 pinned Secure=1 140-cell Yosys JSON image and the
exact 2-state netlist evaluator from `scripts/crosscheck/prim-fifo-secure.py`
without modifying any existing task, contract, JSON, Lean module, or
crosscheck script.

## Goal

Characterize, on the synthetic 2-state model, how single register faults are
observed at the outputs of the pinned `prim_fifo_sync` image:
`err_o` assertion, functional-output mismatch, silent corruption
(functional mismatch with `err_o=0`), and undetected faults.

## Scope / fault model

- Clean-reset, reset-deasserted trajectory with `clr_i=0`; arbitrary
  reset-less initial storage values are explicit per trace in `results.json`.
- `flip`: single-bit transient upset on a register Q bit at the post-edge
  state of injection cycle t0.
- `stuck0` / `stuck1`: one register Q bit permanently forced to 0/1 from cycle
  t0 onward (forced before the t0 edge and after every subsequent edge; an
  ARST reset cannot clear it).
- `arst_bitflip`: one bit of an `$adff` `ARST_VALUE` inverted permanently.
- `spurious_reset`: one forced `rst_ni=0` cycle on the pristine netlist,
  aggregated separately from register-bit faults (mid-stream reset caveat).
- Single fault per run; register cells only (8 sequential cells / 27 bits);
  2-state logic only; no X/4-state, timing, combinational-cell output faults,
  or clock/reset-network faults.
- Synchronous observation matches `Netlist.step` in the existing crosscheck.

## Files

- `run.py` — single entry runner: runs the unchanged existing crosscheck
  regression (including its built-in sabotage/vacuity checks), the campaign,
  counterexample replay, report generation, and manifest creation. Exits
  non-zero if any regression/control/check fails.
- `fault_campaign.py` — deterministic campaign (fixed seed `0x148`, stdlib
  only); writes `results.json` and `fault_summary.csv`.
- `counterexamples_replay.py` — cycle-by-cycle replay of selected examples;
  independently recomputes `detected` / `first_cycle` / `first_signals` from
  the replayed trajectory, writes `counterexamples.json` and
  `counterexamples.md`, and exits non-zero if any replay disagrees with stored
  example metadata.
- `make_report.py` — writes `REPORT.md` strictly from `results.json`.
- Generated outputs: `manifest.json`, `results.json`, `fault_summary.csv`,
  `counterexamples.{json,md}`, `REPORT.md`, `run.log`, `*.log`.
- `REPORT.md` — full findings, tables, undetected corners, counterexamples,
  and non-claims (all counts generated from `results.json`).

## Reproduce

From the repository root:

```bash
python3 research/explorations/fault-secure/run.py
```

The script locates the repository root by searching upward from `__file__`
for `scripts/crosscheck/prim-fifo-secure.py` (standalone `fault_campaign.py`
and `counterexamples_replay.py` do the same; `--repo DIR` and
`SILICAMINE_REPO` override it). It uses only the Python standard library,
pins the input JSON and crosscheck script SHA-256 in `manifest.json`, and
records wall time and exit codes in `run.log`. `results.json`,
`fault_summary.csv`, `counterexamples.*`, and `REPORT.md` contain no
timestamps, wall times, or absolute repository paths and are byte-identical
across reruns and different checkout paths on the same Python/platform
(`run.log` is excluded because it records wall times; `manifest.json` output
paths are repo-relative for the default artifact directory).

## Controls

- Fault-free trajectories match the independent hand model / `Gen`
  projection with zero reset/invariant/`err_o` mismatches.
- Known primary-pointer flip positive control is detected.
- Known error-flag stuck-at-0 negative control is undetected.
- Complete fault-matrix coverage check (structural counts are recorded by the
  script in `results.json:controls.complete_fault_matrix`).
- The unchanged existing `prim-fifo-secure` crosscheck regression is executed
  by `run.py`; its exit code, pass flag and checks count are recorded in
  `manifest.json` / `run.log`.

Any control or regression failure makes `run.py` exit non-zero and is listed
in `results.json:failures` / `run.log`.

## Non-claims

This probe is exploratory sensitivity evidence on a synthetic 2-state model.
It makes no claim of physical fault completeness, security hardening, full
Verilog/SystemVerilog semantics, timing/metastability behavior, X-state
handling, multi-fault coverage, real-chip verification, or publication /
artifact metadata changes. Undetected means not detected within this finite
campaign and trace horizon, not proven undetectable.

# x-diff-fuzzing — X/4-state differential fuzzing probe (T-013 probe4)

Exploration probe for T-013 acceptance criterion (2d) differential fuzzing:
fixed-seed X/4-state differential simulation of `rtl/sync_fifo.sv` and
`rtl/rr_arbiter.sv` with Icarus Verilog 12.0 against the existing read-only
crosscheck reference models and a documented 4-state oracle extension.

## Scope

- **DUTs**: default `sync_fifo` (DEPTH=4, DATA_W=32) and `rr_arbiter`
  (N_REQ=4); both RTL files are read-only and pinned by SHA-256.
- **Golden oracle (2-state)**: imported read-only from
  `scripts/crosscheck/sync-fifo-rtl.py::RtlFifo` and
  `scripts/crosscheck/rtl-arbiter.py::step/scan`.
- **4-state/X oracle**: probe-local `Fifo4State` / `Arb4State`, explicitly
  specified in `results.json:detection_definitions` and cross-checked against
  the imported crosscheck oracle on every known 2-state trace cycle.
- **Stimulus**: fixed seed `0x5EED2026`; directed reset / backpressure / full /
  empty / wrap / mid-reset / X-data / X-handshake / X-request traces plus
  random known-2-state and random X-injected traces (`known2` and `x4`).
- **X handling**: X injected on data/handshake/request inputs only; reset is
  always known 0/1 (X on reset is out of scope). Post-edge outputs are sampled
  with Icarus; `out_data` is compared only when `out_valid` is `1` (so
  uninitialized X memory while empty is ignored). X-output counts are split:
  `x_output_cycles_any_port` counts X anywhere in output tokens including
  ignored `out_data` while `out_valid=0`, `x_output_cycles_compared_fields`
  counts X only in fields actually compared, and
  `x_output_data_ignored_x_cycles` counts the ignored-data subset; do not read
  any-port counts as compared-field X. Icarus/Verilog semantics
  modeled explicitly: `if(X)` is false; `unique case` of `{push,pop}` matches
  only exact `2'b10`/`2'b01`, so an X in the other handshake holds count even
  if a known-1 branch updates memory/head/tail. Arbiter request X bits are
  treated as not-1 and do not propagate X into registered grant.
- **Oracle validity**: imported crosscheck models are run as regression
  controls and pass; the 4-state oracle is cross-checked against them on every
  known2 cycle (counts in `results.json:summary.oracle_known2_compat`). Known
  difference: crosscheck models are 2-state and do not model reset/X/initial
  memory; our adapter resets pointers/count on reset and the extension models
  X/uninitialized memory explicitly. Oracle-vs-crosscheck disagreement is
  classified as an oracle control failure, not a DUT bug; a golden mismatch
  where both agree is `functional_mismatch`; sabotage CEX requires golden RTL
  to pass the same minimized trace.
- **Icarus X semantics fixed tests**: four pinned probes
  (`fifo_x_case_count_hold`, `fifo_x_control_no_advance`,
  `fifo_x_data_propagates`, `arbiter_x_req_not_one`) run Icarus and compare
  actual outputs against literal expected 4-state sequences, pinning the
  `if(X)=false` / `unique case` exact-match behavior and X data/req handling.
- **CEX**: failures are minimized by prefix truncation to the first mismatch,
  replayed on a fresh Icarus run with the same variant, require golden RTL to
  pass the same minimized trace, and record inputs/cycle time/golden-vs-faulty
  outputs/minimization/replay/isolation/reproduce command in `cex/*.json`.
  Non-reproducible CEX are rejected and never reported as accepted.
- **Controls/metrics**: golden healthy RTL must pass all traces (negative
  control); intentional sabotage copies must be detected with replay-verified
  CEX (positive control); oracle compatibility, X injection present, fixed
  X-semantics tests, timeout/skip/tool-error non-success policy, and existing
  crosscheck/audit_stats/claims regressions must pass. Metrics are derived
  from `results.json` (no handwritten counts).
- **Failures**: statuses distinguish `pass`, `functional_mismatch`,
  `x_mismatch`, `tool_error`, `timeout`, `unsupported`; only `pass` counts as
  success (timeout/skip/tool_error/unsupported are non-success).

## Files

- `run.py` — single entry runner (probe → report → manifest; non-zero on fail).
- `xfuzz_probe.py` — trace generation, Icarus compile/run, oracles, comparison,
  sabotage controls and regression checks.
- `make_report.py` — renders `REPORT.md` from `results.json`.
- `harness/tb_fifo.sv`, `harness/tb_arbiter.sv` — stimulus-driven testbenches
  using 4-state `%b` I/O.
- Generated: `results.json`, `REPORT.md`, `manifest.json`, `cex/*.json`,
  `logs/` (compile/regression logs; excluded from determinism), `run.log`,
  step logs.

## Reproduce

From the repository root:

```bash
python3 research/explorations/x-diff-fuzzing/run.py
```

The runner locates the repository root by upward search (`--repo` or
`SILICAMINE_REPO` override). Icarus Verilog 12.0 is resolved from
`--iverilog-prefix`, `IVERILOG_HOME`, or the relocated `~/.local/iverilog`
tree; compilation passes the relocated support directory via
`-B ~/.local/iverilog/lib/x86_64-linux-gnu/ivl` (the `iverilog` and `vvp`
versions are verified as 12.0). No network is used and no volatile /tmp tool
path is required; only auto-cleaned temp workdirs are created during runs.
Compile commands (`iverilog -B ... -g2012 -s ...`), runtime command, input
SHA-256 pins, fixed seed, finite trace distribution, metrics, X-semantics
fixed-test results, controls, regressions and CEX validation are recorded in
`results.json` / `manifest.json` / `REPORT.md`. `results.json`, `REPORT.md`,
`README.md`, `manifest.json`, and `cex/*.json` contain no timestamps or
absolute repo paths and are byte-identical across reruns and checkouts on the
same Python/Icarus environment.

## Non-claims

This is fixed-seed finite differential fuzzing of two default RTL modules, not
a formal proof or exhaustive X analysis; the 4-state oracle is a documented
extension; X on reset, non-default parameters, timing/glitch/metastability,
synthesis, physical/security guarantees, and publication/artifact metadata
changes are out of scope.

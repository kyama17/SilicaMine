# sva-fpv — SVA/FPV generation evaluation probe (T-013 probe5)

Exploration probe for assertion evaluation on two small RTL blocks using a
two-stage tool chain: **Verilator 5.055 concurrent-SVA lint** +
**Yosys 0.71 / SBY immediate-assert wrappers** (BMC/cover/prove). It also
measures simple RTL-mutation kill rates for baseline vs template-generated
property sets.

## Targets and scope

- `rtl/rr_arbiter.sv` (N_REQ=4):
  - baseline: one-hot-or-zero, grant subset of previous req, no spurious grant,
    work conservation.
  - generated: exact cyclic-priority reference monitor, bounded fairness wait
    counters, reset-clears-grant.
- `rtl/sync_fifo.sv` (DEPTH=4, DATA_W=8):
  - baseline: backpressure stability of out_valid/out_data, reset empty/ready,
    push implies next out_valid, empty implies in_ready.
  - generated: write-then-read data integrity, occupancy-consistent
    in_ready/out_valid, monitored head-data match.
- All RTL inputs, testbench/regression scripts, and reference files are
  read-only SHA-256 pins. No existing repository file is modified.
- **No LLM generation was performed** (no API available); only baseline and
  template/human-generated monitor property sets are evaluated. No pseudo-LLM
  results are reported.

## Tool flow (two-stage)

- Yosys 0.71 rejects concurrent SVA (`assert property` / `property ...`), so
  concurrent candidate properties are syntax-checked in `sva/*.sv` with
  Verilator `--lint-only -Wall`; Yosys formal verification uses immediate
  `assert(...)` wrappers in `harness/*.sv`, with explicit conversion rules
  (prev_* registers, monitor counters/queues, initial-reset assumption
  `f_past_valid -> assume(!rst_n)`, history monitors for `$past`-style
  references).
- SBY runs use `smtbmc bitwuzla`: mode `bmc` depth 8 (primary), mode `cover`
  depth 8 with `-DWITNESS` (non-vacuity witnesses), and a mode `prove` depth 8
  attempt recorded separately (unbounded proof not claimed).
- Tools: Yosys 0.71+164 (git sha1 9e75a4385), SBY v0.71-7-gb21f778, Verilator
  5.055, bitwuzla 0.9.1. Preinstalled YosysHQ oss-cad-suite at volatile
  `/tmp/opencode/ocs-second/oss-cad-suite` (not committed); resolved from
  `--tools-bin`, `OSS_CAD_SUITE_BIN`, `PATH`, or documented local fallback with
  exact version checks; acquisition/re-provisioning notes are in `manifest.json`.

## Controls

- All 4 wrappers pass golden SBY BMC depth 8; cover-witness runs pass with all
  declared cover statements reached (non-vacuity).
- Broken-property controls (intentionally appended false assertion) must fail
  with CEX for both targets.
- Verilator lint accepts concurrent SVA for both SVA files; Yosys concurrent
  SVA rejection is recorded as a negative tool result.
- Mutants: 6 simple RTL edits (3 arbiter, 3 FIFO) are evaluated with both
  property sets. Killed means SBY BMC returns a CEX; timeout/inconclusive/
  unsupported are never counted as pass or killed. Generated candidates must
  kill at least 75% on each target.
- Existing regressions: `scripts/rtl_cosim.py`, crosscheck
  `rtl-arbiter.py`, `sync-fifo-rtl.py`, `prim-fifo-secure.py`,
  `audit_stats.py --check`, `claims.py check` all pass.
- **CEX / witness artifacts**: every killed mutation and broken-property control
  saves a deterministic `cex/*.json` plus SBY trace VCD (`cex/*.vcd`); golden
  cover runs and the broken-constraint vacuity control save
  `witnesses/*.json` plus witness VCDs; mutant edits are saved as
  `mutants/*.diff`. All these files are SHA-256 pinned in `manifest.json`
  outputs. SBY logs stay under `logs/` (excluded from determinism).

## Reproduce

From the repository root:

```bash
python3 research/explorations/sva-fpv/run.py
```

The runner locates the repo root via upward search (`--repo` or
`SILICAMINE_REPO` override), uses Python stdlib only, writes `results.json`,
`REPORT.md`, `kill_matrix.csv`, `manifest.json`, and `logs/`. Fixed placeholder
seed `0`; no randomness. `results.json`, `REPORT.md`, `README.md`,
`kill_matrix.csv`, and `manifest.json` contain no timestamps/absolute repo
paths and are byte-identical across reruns and checkout paths on the same
Python/platform/tool versions (`logs/` and `run.log` are excluded).

## Non-claims

This is a bounded (depth-8 BMC) exploration with small synthetic mutants and
two hand/template-authored property sets; it does not claim unbounded proofs,
complete SVA/SystemVerilog support, industrial FPV, LLM generation performance,
new RTL/OpenTitan vulnerabilities, new mathematical theorems, physical/security
guarantees, or publication/artifact metadata changes.

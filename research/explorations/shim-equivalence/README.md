# shim-equivalence — prim_count representation-only shim equivalence (T-013 probe3)

Exploration probe for the v2 acceptance criterion (2c) shim/equivalence:
read-only pin the existing `prim_fifo_secure` shim and pinned upstream
OpenTitan sources, validate representation-only transform checks, and run
small `prim_count` equivalence proofs with Yosys 0.71+164, SBY and EQY.

## Scope

- **Claim**: `prim_count` shim vs pinned upstream `prim_count.sv` for the
  tested small parameter instances (`Width=2`, `ResetValue=0/1`; `Width=3`,
  `ResetValue=2`; default `PossibleActions=4'hF`).
- **Transform checks** (text/local checks with sabotage controls):
  `prim_count_pkg` enum -> 4-bit localparams; `prim_flop` byte-identical
  rename of `prim_generic_flop`; `prim_count` import removal, parameter type,
  flattened arrays/indexed part-selects.
- **Formal flows**:
  - Yosys `equiv_make` + `equiv_simple` + `equiv_induct` + `equiv_status -assert`
    (after `async2sync`).
  - SBY bounded miter (`mode bmc`, depth 12, `smtbmc bitwuzla`) with initial
    reset assumption on the original interfaces.
  - SBY unbounded `mode prove` (k-induction) with verification-only copies that
    add identical `dbg_state_o = {err_q, cnt_q}` observation outputs so state
    equality is inductive.
  - EQY `strategy simple` (`use sat`, depth 10) on compiled JSON.
- **Sabotage controls**: broken `prim_count` shim variants must be rejected by
  both Yosys equiv and SBY BMC (counterexample recorded where produced).
- **Negative results / tool constraints** are recorded in
  `results.json:diagnostics`: built-in Yosys 0.71 `read_verilog -sv` cannot
  parse upstream enum/import syntax (uses `yosys-slang` plugin `read_slang`);
  `async2sync` is needed for async FF cells in equiv flow; SBY `prove` without
  state observation fails induction after basecase passes.

## Inputs and provenance

- `inputs/upstream/`: pinned OpenTitan commit
  `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` snapshots (prim_count.sv,
  prim_count_pkg.sv, prim_generic_flop.sv, prim_assert*.sv*, prim_flop_macros.sv,
  LICENSE) with `PROVENANCE.md`; verified at run time against
  `external/opentitan/sources*.json` SHA-256 pins.
- Existing shim files are read from
  `research/tasks/prim-fifo-secure/probe/shim/` and checked against the pinned
  manifest and promoted copies; they are not modified.

## Tools

The probe uses a preinstalled YosysHQ oss-cad-suite located under
`/tmp/opencode/ocs-second/oss-cad-suite/bin` (volatile, not committed):
Yosys 0.71+164 (git sha1 9e75a4385), SBY v0.71-7-gb21f778, EQY
v0.71-3-gd35005d, `yosys-slang` plugin / slang 12.1.0+42710c788, bitwuzla
0.9.1, z3 4.15.5, yosys-abc (UC Berkeley ABC 1.01; present, not directly
invoked). `equiv_probe.py` locates tools from `--tools-bin`,
`OSS_CAD_SUITE_BIN`, `PATH`, or the documented local fallback, verifies exact
version strings, and records versions/acquisition in `manifest.json`. To
re-provision, extract an oss-cad-suite build with those tool versions and the
`yosys-slang` plugin (or pass `--tools-bin`).

## Files and reproduce

- `run.py` — single entry runner (probe → report → manifest; non-zero on
  failure).
- `equiv_probe.py` — input/transform checks and Yosys/SBY/EQY runs.
- `make_report.py` — renders `REPORT.md` from `results.json`.
- `harness/miter_plain.sv`, `harness/miter_dbg.sv` — miter templates.
- `inputs/upstream/` — pinned upstream snapshots + license/provenance.
- Generated: `results.json`, `REPORT.md`, `manifest.json`, `logs/` (tool
  logs/CEX VCDs; excluded from determinism due wall times/temp paths),
  `run.log`, step logs.

From the repository root:

```bash
python3 research/explorations/shim-equivalence/run.py
```

Fixed placeholder seed `0` (deterministic formal runs; no randomness).
`results.json`, `REPORT.md`, `README.md`, and `manifest.json` contain no
timestamps/absolute repo paths and are byte-identical across reruns/checkouts
on the same Python/platform and tool versions.

## Controls / non-claims

Controls: tool versions + `read_slang` plugin available, pinned input and
snapshot consistency, transform checks + transform sabotage, all equivalence
runs pass across 3 configs × 4 flows, semantic sabotage detected by Yosys+SBY,
negative diagnostics recorded, existing `prim-fifo-secure` crosscheck,
`audit_stats.py --check` and `claims.py check` regressions pass. Outcome
statuses pass/CEX/unproven/inconclusive/unsupported/timeout are separated and
only `pass` counts as equivalence success (timeout/inconclusive are non-pass);
CEX VCDs/logs are saved under `logs/`. Any failure is recorded in
`results.json:failures` and makes `run.py` exit non-zero. Bounded claims are
limited to SBY BMC depth 12 and EQY sat depth 10.

Non-claims: this is a 2-state formal exploration of `prim_count` only for the
listed parameter instances; no full `prim_fifo_sync` proof, no parameter-wide
claim, no X/4-state/timing/metastability/synthesis/gate-level/physical/security
guarantee, assertions (`INC_ASSERT`) are preprocessed out, and no publication
or artifact metadata change is made.

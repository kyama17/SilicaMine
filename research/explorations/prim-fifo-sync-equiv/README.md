# prim-fifo-sync-equiv — upstream vs adapted prim_fifo_sync equivalence (T-025)

Extension of the T-013 probe3 `prim_count` shim equivalence to the full
OpenTitan `prim_fifo_sync` closure at `Depth=2, Width=8, Pass=0,
OutputZeroIfEmpty=1, NeverClears=0`, for both `Secure=0` and `Secure=1`.

## What is compared

- **Gold**: pinned upstream OpenTitan (`d1ab82dc...`) `prim_fifo_sync.sv`
  (unpatched, 2-D storage), `prim_fifo_sync_cnt.sv`, `prim_util_pkg.sv`;
  Secure=1 additionally uses upstream `prim_count.sv` / `prim_count_pkg.sv`
  and the representation-only `prim_flop.sv` shim as the neutral flop.
- **Gate**: scratch copy of `prim_fifo_sync.sv` with the single storage-flatten
  hunk from `external/opentitan/patches/prim_fifo_sync.patch` applied (three
  changed lines, patched SHA-256 `05b8d016...`), the existing
  `prim_util_pkg.sv` vbits assignment shim, and (for Secure=1) the existing
  `prim_count` / `prim_count_pkg` / `prim_flop` shims.
- Existing tasks, shims, patches, JSON and Lean files are read-only and
  SHA-256 pinned; source-manifest and promoted-shim consistency are checked.
  All transformations are applied in a temporary work directory.

## Flows and semantics

- **Yosys 0.71 `read_slang`** compiles gold/gate; **Yosys equiv**
  (`equiv_make`/`equiv_simple`/`equiv_induct`/`equiv_status -assert` after
  `async2sync`) proves sequential equivalence where all cells are proven.
- **SBY** (`smtbmc bitwuzla`): miter compares all 6 outputs with initial reset
  assumed at cycle 0 (`f_past_valid=0 -> assume(!rst_ni)`); thereafter all
  inputs including `rst_ni` and `clr_i` are free binary values (clear and
  mid-stream reset covered). BMC depth 8 (primary), cover-witness depth 8, and
  plain prove induction attempt depth 8 (inconclusive here, recorded as
  non-pass). `sby_prove_dbg` uses verification-only gold/gate copies with an
  identical added `dbg_state_o` observation port and proves an inductive
  invariant (non-storage state equality, `depth_o <= 2`, storage equality only
  for occupied slots) under the cycle-0 reset assumption.
- **EQY** `strategy simple` (`use sat`, depth 6) on separately compiled JSONs.
- 2-state formal only: X/Z/4-state behavior is explicitly out of scope;
  `clr_i` is unconstrained binary (0/1), `NeverClears=0`.
- `storage` is reset-less in upstream and only observable through `rdata_o`
  when non-empty (`OutputZeroIfEmpty=1`); the proof observation convention is
  documented in `REPORT.md`/`results.json`.
- The upstream gold is parsed with `yosys-slang` because built-in Yosys 0.71
  rejects upstream `prim_util_pkg` `return` and the unpatched 2-D storage;
  these negative tool results are recorded with logs.

## Transform checks

- Patch output SHA-256 is pinned and checked line-by-line (exactly three
  changed storage lines); a sabotaged patch transform is detected.
- `prim_util_pkg::vbits` return-form -> assignment-form shim is checked
  textually and numerically for relevant values; a sabotaged expression is
  detected. Only `vbits` is used by this closure.
- Secure=1 representation-only checks for `prim_count_pkg` enum -> 4-bit
  localparams, `prim_flop` rename-only reconstruction of upstream
  `prim_generic_flop`, and `prim_count` active-logic tokens, each with a
  sabotage check.

## Sabotage / CEX / witnesses

Semantic sabotage controls cover storage read pointer, storage write pointer,
storage write data, write-pointer increment control (both Secure=0/1), and
Secure=1 `prim_count` err comparator and `prim_flop` ARST polarity. Each must
be rejected by Yosys equiv and SBY BMC; CEX JSON and SBY trace VCD are saved
under `cex/` and pinned in `manifest.json:outputs`. Golden cover-witness
JSON/VCDs are saved under `witnesses/`. Logs and `run.log` stay under excluded
diagnostic outputs.

## Tools and reproduction

- Preferred permanent tool path `~/.local/opt/oss-cad-suite/bin`:
  Yosys 0.71+164 (git 9e75a4385), SBY v0.71-7-gb21f778, EQY v0.71-3-gd35005d,
  yosys-slang/slang 12.1.0+42710c788, bitwuzla 0.9.1.
- Fallback `/tmp/opencode/ocs-second/oss-cad-suite/bin` is used only if the
  permanent path is unavailable; `--tools-bin` / `OSS_CAD_SUITE_BIN` override.
  Versions and acquisition/re-provisioning notes are recorded in
  `manifest.json:tool_provenance`.
- Reproduce from repository root:

  ```bash
  python3 research/explorations/prim-fifo-sync-equiv/run.py
  ```

- Fixed placeholder seed `0`; stdlib only. `results.json`, `REPORT.md`,
  `README.md`, `manifest.json`, `cex/*` and `witnesses/*` contain no timestamps
  or absolute repo paths and are byte-identical across reruns/checkouts on the
  same Python/platform/tool versions (`logs/`, `run.log`, `fifo_equiv_probe.log`
  and `report.log` excluded).

## Controls and non-claims

Controls include tool version match (primary and fallback), pinned inputs,
source-manifest/promoted-shim consistency, transform checks and transform
sabotage, golden Yosys equiv/SBY BMC/cover witness/SBY prove_dbg/EQY pass,
semantic sabotage detected with saved CEX/VCD, CEX/witness artifact existence,
status-policy non-pass rejection, existing probe3 artifact integrity and rerun,
and regressions (`prim-fifo-secure` 92 checks, `sync-fifo-rtl`,
`rtl-arbiter` crosschecks, `audit_stats.py --check`, `claims.py check`).

Not claimed: other parameter/width/depth configurations (including Depth=0/1),
full SystemVerilog semantics, X/4-state/Z behavior, timing/glitch/metastability,
synthesis/gate-level equivalence, physical/security guarantees, new RTL
vulnerabilities, or publication/artifact metadata changes.

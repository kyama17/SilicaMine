# OpenTitan external RTL (Apache-2.0)

This directory pins **two** adapted OpenTitan closures.  The first section is
the FIFO link (issue #46); the second is the stateful arbiter link (issue #50).


This directory pins **one external RTL closure** and the documented Yosys
compatibility shim used to elaborate it.  The upstream tree is *not* a git
submodule because OpenTitan is large; a fetch script materialises exactly the
pinned blobs and verifies their SHA-256.  The patch is applied at build time,
so the upstream files stay unmodified on disk.

| | |
| --- | --- |
| Upstream | [`lowRISC/opentitan`](https://github.com/lowRISC/opentitan) |
| Pin | commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` (2025-05-19) |
| Commit subject | *Add a NeverClears parameter to prim_fifo_sync(\_cnt)* |
| License | **Apache-2.0** (`LICENSE` here, copied from the pinned commit) |
| Instance | `Depth = 2`, `Width = 8`, `Pass = 0`, `OutputZeroIfEmpty = 1`, `Secure = 0`, `NeverClears = 0` |
| Reference JSON | `research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json` |
| JSON SHA-256 | `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6` |
| Yosys | `0.71+164` (git `9e75a4385`), `oss-cad-suite` `2026-12-01` |

The existing `external/nand_controller` submodule and the Yosys 0.33 JSON
images are untouched.  Yosys 0.33 and 0.71 coexist: the old `--check` gates
stay byte-identical, and this image is pinned to 0.71.

## Why a commit, not a release tag

The last production tag, `Earlgrey-PROD-M6` (2024-10-17), predates the
`NeverClears` parameter.  Its `prim_fifo_sync_cnt.sv` is a different file and,
with the same shim, flattens to **53** cells instead of the **49** cells that
the claimed image has.  The pinned commit is the first one with the
`NeverClears` parameter and is the exact source of the 49-cell image; it is
immutable and is not `master` (which has moved on).  `sources.json` records the
git blob of every file as well as its SHA-256.

## Files

| Upstream path | Role | Modified? |
| --- | --- | --- |
| `hw/ip/prim/rtl/prim_fifo_sync.sv` | top module | **patch** `prim_fifo_sync.patch` |
| `hw/ip/prim/rtl/prim_fifo_sync_cnt.sv` | pointer/count submodule | no |
| `hw/ip/prim/rtl/prim_util_pkg.sv` | `vbits` | **replaced** by `shim/prim_util_pkg.sv` |
| `hw/ip/prim/rtl/prim_assert.sv` | assertion macros | no |
| `hw/ip/prim/rtl/prim_assert_dummy_macros.svh` | assertion macros | no |
| `hw/ip/prim/rtl/prim_assert_sec_cm.svh` | assertion macros | no |
| `hw/ip/prim/rtl/prim_assert_standard_macros.svh` | assertion macros | no |
| `hw/ip/prim/rtl/prim_assert_yosys_macros.svh` | assertion macros | no |
| `hw/ip/prim/rtl/prim_fifo_assert.svh` | FIFO assertions | no |
| `hw/ip/prim/rtl/prim_flop_macros.sv` | macros | no |

`prim_flop.sv` and `prim_count.sv` are not fetched: they are only reached when
`Secure = 1`.

## What is checked in, what is generated

Checked in:

* `sources.json` — commit, per-file git blob, SHA-256, byte count, license;
* `LICENSE` — Apache-2.0 text from the pinned commit;
* `patches/prim_fifo_sync.patch` — the storage-flattening patch;
* `shim/prim_util_pkg.sv` — the `vbits` replacement;
* `fetch.sh`, `build.sh` — materialisation and reproduction;
* `research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json` — the reference
  image (used by the Lean emitter; CI does not need Yosys).

Generated / git-ignored:

* `upstream/` — fetched, unmodified upstream files;
* `build/` — the patched copy and the locally rebuilt JSON.

## Shim contract

The claim is about the **adapted** netlist, not a byte-identical upstream
compile.  The adaptation is exactly this, and nothing else:

1. **`prim_util_pkg::vbits`** — upstream uses `return (value == 1) ? 1 :
   $clog2(value);`; Yosys 0.71 does not parse `return` in a function.  The shim
   is a minimal package with only `vbits`, in assignment form:
   `vbits = (value == 1) ? 1 : $clog2(value);`.  At `Depth = 2` the calls are
   `vbits(2) = 1` and `vbits(3) = 2`; no other function of the package is used.
2. **`storage` flattening** — upstream declares
   `logic [Depth-1:0][Width-1:0] storage` and indexes it as `storage[ptr]`;
   Yosys 0.71 fails with *Failed to detect width of signal access*.  The patch
   changes it to `logic [Depth*Width-1:0] storage` and uses
   `storage[ptr*Width +: Width]` for both the read and the write.  At
   `Depth = 2, Width = 8` the addresses are 0 and 8, i.e. the same two 8-bit
   words.
3. **No other source change** — `prim_fifo_sync_cnt.sv`, the assertion
   includes and the macros are byte-identical to the pinned commit.
4. **`clr_i` is tied to 0** in the Lean step; `rst_ni` is handled by a separate
   reset lemma; `under_rst` is a real state bit and is kept.
5. **`Secure = 0`** means `prim_count` / `prim_flop` are not elaborated;
   `err_o` is the constant 0.
6. **`NeverClears = 0`** keeps the `clr_i` path; the parameter only affects the
   secure `prim_count` configuration and an assertion at this commit.

Every fetched `.sv`/`.svh` file starts with the upstream Apache-2.0 header
(`// Copyright lowRISC contributors (OpenTitan project).` and
`// SPDX-License-Identifier: Apache-2.0`); the license text is the `LICENSE`
file in this directory.  The shim and the patch are part of the trusted base
and are named in the task's `contract.json` non-claims.

## Build

```bash
# Yosys 0.71+164 from oss-cad-suite 2026-12-01
YOSYS=/path/to/oss-cad-suite/bin/yosys ./external/opentitan/build.sh

# refresh the reference JSON (only after an intentional pin change)
YOSYS=... ./external/opentitan/build.sh --update
```

`build.sh` fetches the pinned files if needed, applies the patch in
`build/upstream`, reproduces the relative layout
(`prim_fifo_sync.sv` at the root, the rest under `upstream/`, the shim under
`shim/`) and runs

```text
read_verilog -sv -I upstream -I shim shim/prim_util_pkg.sv \
  upstream/prim_fifo_sync_cnt.sv prim_fifo_sync.sv
chparam -set Depth 2 -set Width 8 -set Pass 0 -set OutputZeroIfEmpty 1 \
  -set Secure 0 -set NeverClears 0 prim_fifo_sync
hierarchy -top prim_fifo_sync
proc; opt_clean; flatten; delete t:$scopeinfo; opt_clean
write_json ...
```

The result is a single module with **49 cells** (the unflattened top has 49
cells plus one submodule; `flatten` removes the hierarchy and
`delete t:$scopeinfo` removes the generate-scope marker).  `build.sh` refuses
a JSON whose SHA-256 differs from the pinned value.

---

## `prim_arbiter_ppc` (stateful external block, issue #50)

A second closure from the **same pinned commit**, adapted through a
documented shim.  Upstream is read-only; only a patch, the shim files, a
fetch manifest and this attribution are checked in.

| | |
| --- | --- |
| Upstream | [`lowRISC/opentitan`](https://github.com/lowRISC/opentitan) |
| Pin | commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` (2025-05-19) |
| License | **Apache-2.0** (`LICENSE` here, from the pinned commit) |
| Instance | `N = 4`, `DW = 32` (upstream default), `EnDataPort = 0` |
| Reference JSON | `research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json` |
| JSON SHA-256 | `ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c` |
| Image | 18 cells: `$adff` 1, `$and` 1, `$logic_and` 2, `$logic_not` 1, `$mux` 7, `$or` 3, `$reduce_or` 2, `$xor` 1 |
| Yosys | `0.71+164` (git `9e75a4385`), `oss-cad-suite` `2026-12-01` |

### Numbered shim contract

1. `prim_arbiter_ppc.sv` port `input [DW-1:0] data_i [N]` (unpacked; syntax
   error in Yosys 0.71 at line 44) -> `input [DW-1:0] data_i` (packed).
2. `gen_nodatapath`: `logic [DW-1:0] unused_data [N]` -> packed
   `logic [DW-1:0] unused_data`.
3. `prim_util_pkg.sv` is replaced by a minimal assignment-form `vbits`
   stub, **read first**: `vbits = (value == 1) ? 1 : $clog2(value);`
   (the upstream `return` form does not parse in Yosys 0.71; the argument is
   written without `input`, exactly as in the pinned shim).
4. Assertion macros stay untouched: `-D SYNTHESIS`, `-D YOSYS` and undefined
   mode give byte-identical JSON in Yosys 0.71; no detach is needed.
5. `prim_leading_one_ppc.sv` is byte-identical to upstream and is read after
   the shim package.
6. `chparam -set N 4 -set EnDataPort 0 prim_arbiter_ppc`.  `DW` is left at
   its upstream default 32; `DW=8` is a different image.

The three patched files sit flat under `shimA/` in the build directory;
`-I hw/ip/prim/rtl` supplies `prim_assert.sv` and the macros.  Yosys records
these relative names in each cell's `src`, so the **directory name `shimA/`
is part of the byte pin**.  The checked-in copies live under
`shim/prim-arbiter-ppc/` with SHA-256:
`prim_arbiter_ppc.sv` `f3fb3fb0…331a39a`, `prim_util_pkg.sv`
`588a3935…9e56`, `prim_leading_one_ppc.sv` `5fd9c8bc…106c9`; upstream
`prim_arbiter_ppc.sv` is `19ab16fc…29f802`.

### Build

```bash
YOSYS=/tmp/opencode/oss/oss-cad-suite/bin/yosys \
  ./external/opentitan/build-prim-arbiter-ppc.sh
```

`fetch-prim-arbiter-ppc.sh` materialises the pinned upstream closure into the
git-ignored `upstream/` directory and verifies every SHA-256; `build-…sh`
patches a copy, reproduces the `shimA/` layout, runs the pinned Yosys command,
and refuses a JSON that differs from the 18-cell SHA above.  CI does not run
Yosys: it consumes the checked-in JSON through
`scripts/yosys_to_lean.py --prim-arbiter-ppc-n4 --check`.

The claim is about the **adapted** netlist, not byte-identical upstream
compilation: unmodified RTL does not parse in Yosys 0.71.  See
`research/tasks/prim-arbiter-curiosity/notes.md` for the full Stage 3 record.

---

## `prim_fifo_sync` `Secure=1` multi-module secure-counter closure (issue #148)

A third closure from the same pinned commit, extending the #46 FIFO closure
with the upstream secure-counter modules reached only when `Secure=1`.

| | |
| --- | --- |
| Upstream | [`lowRISC/opentitan`](https://github.com/lowRISC/opentitan) |
| Pin | commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` (2025-05-19) |
| License | **Apache-2.0** (`LICENSE` here) |
| Instance | `Depth = 2`, `Width = 8`, `Pass = 0`, `OutputZeroIfEmpty = 1`, `Secure = 1`, `NeverClears = 0` |
| Reference JSON | `research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json` |
| JSON SHA-256 | `83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20` |
| Image | 140 cells: seven `$adff` (4 counter flops, 2 error regs, `under_rst`) + one 16-bit reset-less `$dff` storage |
| Yosys | `0.71+164` (git `9e75a4385`) |

Added unmodified upstream files (also pinned in
`sources-prim-fifo-secure.json`; the #46 closure and `prim_fifo_sync.patch`
are reused from `sources.json`):

| Upstream path | SHA-256 | bytes |
| --- | --- | --- |
| `hw/ip/prim/rtl/prim_count.sv` | `ca250480…` | 12,206 |
| `hw/ip/prim/rtl/prim_count_pkg.sv` | `8e465ed2…` | 595 |
| `hw/ip/prim_generic/rtl/prim_generic_flop.sv` | `aee23ae2…` | 620 |

Representation-only shims under `shim/prim-fifo-secure/` (probe snapshots in
`research/tasks/prim-fifo-secure/probe/shim/` are identical):

1. `prim_count_pkg.sv` (`aa36f776…`): upstream `action_e` enum typedef is
   represented by `action_mask_t` plus the same 4-bit localparam values
   `Clr=4'h1`, `Set=4'h2`, `Incr=4'h4`, `Decr=4'h8` (Yosys 0.71 rejects enum
   typedef); `action_e` is unused in the closure.
2. `prim_flop.sv` (`6645d657…`): generic flop module renamed
   `prim_generic_flop` -> `prim_flop`; reverse renaming reconstructs the
   upstream `aee23ae2…` byte image (the pinned commit has no
   `prim/rtl/prim_flop.sv`).
3. `prim_count.sv` (`c3865b4c…`): module-header `import prim_count_pkg::*;`
   removed (active code uses no package constant; assertion code is behind
   undefined `INC_ASSERT`), `PossibleActions` typed
   `logic [3:0] = 4'hF` (same 4-bit all-ones default), and the 2-D packed
   arrays flattened to flat vectors with indexed part-selects
   `[k*Width +: Width]`; active logic constants/expressions are unchanged.
4. `shim/prim_util_pkg.sv` (`121c9e80…`): existing #46 `vbits` shim reused.

Reproduce with:

```bash
YOSYS=/path/to/oss-cad-suite/bin/yosys ./external/opentitan/build-prim-fifo-secure.sh
```

`fetch-prim-fifo-secure.sh` fetches the three added upstream files with SHA
checks (after `fetch.sh` for the base closure); `build-prim-fifo-secure.sh`
applies the #46 patch to a copy, reproduces the `work/` layout, runs the
pinned Yosys pipeline and refuses a JSON whose SHA or 140-cell count differs.
The claim is about the **adapted** image with `clr_i=0` fixed; the
mid-stream reset storage-write caveat is outside scope and documented in
`research/tasks/prim-fifo-secure/notes.md`.  CI does not run Yosys; the
independent crosscheck `scripts/crosscheck/prim-fifo-secure.py` validates the
checked-in JSON and shim transform scope.

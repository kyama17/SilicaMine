# External RTL references: policy and inventory

The Lean proofs are about models.  To keep the models honest we read, but do
not modify, selected open-source RTL.  External RTL is kept as a **git
submodule** under `external/`, pinned to an exact commit, with its own license.

## Inventory

| Directory | Upstream | License | Language | Role |
| --- | --- | --- | --- | --- |
| `external/nand_controller` | [`thesourcerer8/nand_controller`](https://github.com/thesourcerer8/nand_controller) | LGPL-2.1 | SystemVerilog | ONFI command FSM / timing reference |
| `external/opentitan` | [`lowRISC/opentitan`](https://github.com/lowRISC/opentitan) `prim_fifo_sync` | Apache-2.0 | SystemVerilog | permissive external FIFO; pinned commit + build-time patch + `prim_util_pkg` shim |
| (not vendored) | OpenTitan `flash_ctrl` | Apache-2.0 | SystemVerilog | alternative storage controller with ECC/FIFO; embedded flash, not NAND |

## Rules

1. **Unmodified**: external trees are read-only.  A local experiment forks into
   a scratch worktree and records the deviation; a modified copy is never
   committed under `external/`.  `opentitan/` follows this rule by storing only
   a fetch manifest, a patch and a shim; the patched tree is built under
   `opentitan/build/` and is git-ignored.
2. **License hygiene**: the upstream `LICENSE` is kept in the submodule and the
   attribution is in `external/README.md`.  LGPL/GPL code is not mixed into
   `SilicaMine/`.
3. **Separate work**: the Lean model is an independent formalization under
   `SilicaMine/`; the RTL is a reference, not a build input.
4. **Co-simulation** is evidence about transcription, not a proof; the trusted
   boundary is stated in the relevant paper/task.

## Initialization

```bash
git submodule update --init --recursive
```

## Why not vendor a NAND controller directly?

The available ONFI controllers are LGPL-2.1 or GPL-3.0, and the best-maintained
permissive storage controller (OpenTitan `flash_ctrl`) is an embedded-flash
controller rather than ONFI.  A pinned submodule keeps the reference exact and
the license clear without mixing copyleft RTL into the Lean artifact.

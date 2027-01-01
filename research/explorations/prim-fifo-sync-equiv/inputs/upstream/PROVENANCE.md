# Pinned upstream snapshot (OpenTitan) for prim_fifo_sync equivalence probe

Read-only snapshots of `lowRISC/opentitan` at commit
`d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`, verified against
`external/opentitan/sources.json` and
`external/opentitan/sources-prim-fifo-secure.json` SHA-256 pins.

Mapping:
- `prim_fifo_sync.sv`, `prim_fifo_sync_cnt.sv`, `prim_util_pkg.sv`,
  `prim_assert*.sv*`, `prim_fifo_assert.svh`, `prim_flop_macros.sv`:
  `hw/ip/prim/rtl/` base closure (prim_fifo_sync.sv is UNPATCHED here; the
  storage-flattening patch is applied only to a scratch copy).
- `prim_count.sv`, `prim_count_pkg.sv`: `hw/ip/prim/rtl/` (Secure=1 closure).
- `prim_generic_flop.sv`: `hw/ip/prim_generic/rtl/` (pinned Secure=1 file).
- `LICENSE`: Apache-2.0 from the pinned commit.

No network access is required at run time.

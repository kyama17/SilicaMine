# Pinned upstream snapshot (OpenTitan)

These files are read-only snapshots of `lowRISC/opentitan` at commit
`d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`, fetched from
`https://raw.githubusercontent.com/lowRISC/opentitan/d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e/<path>`
and verified against the SHA-256 pins in the repository's
`external/opentitan/sources-prim-fifo-secure.json` (prim_count.sv,
prim_count_pkg.sv, prim_generic_flop.sv) and `external/opentitan/sources.json`
(prim_assert*.sv*, prim_flop_macros.sv, LICENSE).

License: Apache-2.0 (see `LICENSE` in this directory, copied from the pinned
commit / `external/opentitan/LICENSE`).

Mapping:

- `prim_count.sv` <- `hw/ip/prim/rtl/prim_count.sv`
- `prim_count_pkg.sv` <- `hw/ip/prim/rtl/prim_count_pkg.sv`
- `prim_generic_flop.sv` <- `hw/ip/prim_generic/rtl/prim_generic_flop.sv`
- `prim_assert.sv`, `prim_assert_*_macros.svh`, `prim_flop_macros.sv` <-
  `hw/ip/prim/rtl/`
- `LICENSE` <- `LICENSE`

The runner re-checks every snapshot against the repository manifests and
records path/size/SHA-256 in `manifest.json`; no network access is needed at
run time.

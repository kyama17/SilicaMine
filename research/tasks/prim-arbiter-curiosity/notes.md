# Stage 3 notes — `prim-arbiter-curiosity` (issue #50)

## Source pin and shim

- Upstream: `lowRISC/opentitan` commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`
  (Apache-2.0; `external/opentitan/LICENSE`).  Upstream files are fetched
  unmodified and verified against `sources-prim-arbiter-ppc.json`; the patch
  is applied to a build-time copy only.
- `external/opentitan/patches/prim_arbiter_ppc.patch` is the complete source
  change: two unpacked declarations packed (`data_i`, `unused_data`).  The
  assertion macros, `prim_assert.sv`, the includes and
  `prim_leading_one_ppc.sv` are byte-identical to upstream.  The three
  shim files are checked in under `external/opentitan/shim/prim-arbiter-ppc/`
  with the contract's SHA-256 values; their flat build-time copy must be
  named `shimA/` (the name occurs in every cell's `src` attribute).
- `prim_util_pkg.sv` is the assignment-form `vbits` stub read FIRST.  `N=4`,
  `DW=32` (upstream default, not overridden), `EnDataPort=0`.

## Reproduction (byte-for-byte)

```bash
export PATH="$HOME/.elan/bin:$PATH"
YOSYS=/tmp/opencode/oss/oss-cad-suite/bin/yosys \
  ./external/opentitan/build-prim-arbiter-ppc.sh
```

`Yosys 0.71+164 (git sha1 9e75a4385, Release, Clang 21.1.8)`.  The script
reproduces the `shimA/` layout, applies the patch to a copy, runs the exact
contract pipeline, and refuses a SHA mismatch:

```text
read_verilog -sv -I hw/ip/prim/rtl shimA/prim_util_pkg.sv \
  shimA/prim_leading_one_ppc.sv shimA/prim_arbiter_ppc.sv;
chparam -set N 4 -set EnDataPort 0 prim_arbiter_ppc;
hierarchy -top prim_arbiter_ppc;
proc; opt_clean; flatten; delete t:$scopeinfo; opt_clean;
write_json research/tasks/prim-arbiter-curiosity/data/prim_arbiter_ppc_n4_edp0.json
```

Image: **18 cells** (`$adff` 1, `$and` 1, `$logic_and` 2, `$logic_not` 1,
`$mux` 7, `$or` 3, `$reduce_or` 2, `$xor` 1), SHA-256
`ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c`.
Omitting `delete t:$scopeinfo; opt_clean` yields 19 cells; `DW=8` changes the
port widths.  Both are refused by the emitter's pin checks.

## Generated model and proof shape

`python3 scripts/yosys_to_lean.py --prim-arbiter-ppc-n4` emits
`SilicaMine/Spec/Gen/PrimArbiterPpcN4.lean`; `--check` is byte-identical.
The emitter simulates every one of the 18 cells under all 16 masks x 16
requests x 2 ready values (56,320 bit checks, including the named nets and
the register D cone) before accepting its closed forms.  `GState` has exactly
one field `mask : BitVec 4`.  No hand edits, no blackbox, no `native_decide`.

Link: `SilicaMine.Spec.YosysPrimArbiterPpc` with `gStep`, `gOut`, `gInit`,
`maskTopInv`, `onehot0`, the headline and six support theorems.  All are
one-step facts over the 16 x 16 x 2 space, discharged with `decide +revert`
(no `bv_decide` needed, no multi-cycle invariant, no pono call).

**F1 measurement (frozen falsifier):** `n_one_step = 7`, `n_stuck = 0`
(headline + 6 support theorems, including the mutant killer).  F1 fires:
we do **not** claim IC3 necessity; pono stays an unintegrated, untrusted
future-phase option.  `primArbiterPpc_trace` is a stretch goal, not a gate.

## Contract clarifications found at Stage 3 (no theorem was weakened)

The frozen prose examples for `acceptance.vacuity_content` items (2) and (3)
and the `mut_idx_gnt_mismatch` witness contain three numeric slips.  The
pinned RTL (`prim_leading_one_ppc.sv`: `ppc_out[i] = ppc_out[i-1] | in_i[i]`)
gives the *inclusive* prefix OR; the emitter's 56,320 cell checks and the
independent Python cross-check agree:

| Item | Contract prose | Pin-verified value |
| --- | --- | --- |
| (2) `mask=1000, req=0011, ready=true` | `mask'=0110` | `ppc_out=1111`, `mask'=1110` |
| (3) `mask=1000, req=0011, ready=false` | `mask'=0011` | `mask'=1111=ppc_out`; next `idx` still 0 |
| `mut_idx_gnt_mismatch` MSB idx for `ppc_out=1111` | `1` | `3` (both kill the theorem: `gnt=0001`) |

The killing conclusion is unchanged for all three mutants.  `mask'=1110`
also makes the G0 "mask onehot0" kill witness explicit and the top-closed
mask invariant correct.  No `contract.json` definition, theorem statement or
acceptance threshold was changed.

A second clarification: the frozen `primArbiterPpc_mask_wrap_killed`
signature omits `hreq : req ≠ 0`, but at `req=0` both steps hold the mask, so
the disequality is false there.  The theorem is stated with `hreq` and the
contract's witness `req=1000` instantiates it.

## Audit

- `audit/vacuity.lean`: five concrete states, all non-trivial; the headline
  instantiates at the post-reset and normal-grant states.
- `audit/mutants/mutant_mask_wrap.lean`, `mutant_lock_dropped.lean`,
  `mutant_idx_gnt_mismatch.lean`: each must FAIL `lake env lean`; 3/3 killed.
  The two `indep_*` mutants are reserved for the Stage 4 reviewer.
- `scripts/crosscheck/prim-arbiter-curiosity.py` (alias
  `prim-arbiter-ppc.py` for the contract path): 740 checks, standard library
  only, final JSON line, PASS.  It shares no code with the Lean link.

## Non-claims

Adapted netlist, not byte-identical upstream; no `EnDataPort=1` datapath, no
N=8/symbolic N, no assertions, no synthesis/timing, no Yosys change.  Yosys
0.71 and its JSON are trusted; the kernel is the sole acceptance gate.
pono/IC3 and `model_reduce` are future phases (F1/F2/F3); no Apache code is
vendored into `SilicaMine/`.

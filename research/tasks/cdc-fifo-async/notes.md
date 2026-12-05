# Stage 3 notes — `cdc-fifo-async` (issue #58)

## Pin reproduction

The 59-cell image is reproduced byte-for-byte by the checked-in script:

```
YOSYS=/tmp/opencode/oss/oss-cad-suite/bin/yosys \
  bash external/opentitan/build-prim-fifo-async.sh
```

Exact Yosys pipeline (also recorded in the emitted Lean header):

```
read_verilog -sv -I upstream -I shim shim/prim_util_pkg.sv \
  shim/prim_flop_2sync.sv upstream/prim_fifo_async.sv;
chparam -set Depth 4 -set Width 8 -set OutputZeroIfEmpty 0 \
  -set OutputZeroIfInvalid 0 prim_fifo_async;
hierarchy -top prim_fifo_async; proc; opt_clean; flatten;
delete t:$scopeinfo; opt_clean; write_json <out>
```

SHA-256 `290a762bae2606e2605c7f2bc39c7c5d3b1a7bb4ee048215b320dd9710025d08`,
59 cells (`$add` 4, `$adff` 9, `$and` 2, `$eq` 5, `$memrd` 1, `$memwr_v2` 1,
`$mux` 17, `$not` 4, `$sub` 12, `$xor` 4). The relative directory names
`shim/` and `upstream/` are part of the pin because Yosys records them in each
cell's `src` attribute. The shim file SHA is
`8b4b63687b7cf5190ddf01846f783dd959d734c7e92fa1059bc98ee8ab3704cd`.

## Falsifier verdicts (measured at G3)

- **F1 partially fired.** Round-trip (8 inputs), one-bit Gray steps (8 inputs)
  and `resolve_holds_old_or_new` (8×8×8 = 512 cases) close by plain `decide`;
  no proof-method necessity is claimed. `resolve` stays as an explicit premise.
- **F2 not fired (measured).** `scripts/crosscheck/cdc-fifo-async.py` replays a
  clean deterministic two-clock schedule: only `3`/`4` are observed at the
  `3→4` wrap, so the binary-pointer mutant survives. Under `resolve`,
  `resolve 3 4 1 = 2` is a ghost and 6 of 8 masks are ghosts. The
  differentiation claim is retained and the measurement is in the JSON report.
- **F3 hard reject honoured.** No analog/MTBF wording, no `native_decide`, no
  new axiom, no weakened `hamming ≤ 1` / `stale k ≤ 2` premise.

## Audit numbers

`audit/vacuity.lean` exits 0; 4/4 mutants killed (3 implementer + 1
contract-only `indep_*` stand-in for Stage 4); crosscheck 605 checks with
sabotage detected; axiom prints inside
`[propext, Classical.choice, Quot.sound]`.

## Scope

The claim is about the shim-adapted netlist, not byte-identical upstream RTL.
No synthesis, timing, X/Z semantics, CDC support claims about other tools,
arXiv version bump or Zenodo release.

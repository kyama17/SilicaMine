# Stage 3 notes: `opentitan-fifo` (issue #46)

External permissive RTL: OpenTitan `prim_fifo_sync` (Depth = 2, Width = 8,
Pass = 0, Secure = 0, NeverClears = 0) → `Protocol.SyncFifo` at `N = 1`.

- **Claim**: `primFifo_one_step` (see `contract.json`), a REFORMALIZATION.
  The claim is about the **adapted** netlist, not a byte-identical upstream
  compile, and the FIFO mathematics is the already-mined `proto_sync_fifo`.
- **Branch**: `task/opentitan-fifo`; base `main` at `78b6824`.

---

## 1. Tool pins (as measured)

| | |
| --- | --- |
| Yosys 0.71 | `/tmp/opencode/oss/oss-cad-suite/bin/yosys` |
| Version | `Yosys 0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8)` |
| Distribution | `oss-cad-suite` 2026-12-01, tarball SHA-256 `0c8a46ef…` |
| Yosys 0.33 | `/tmp/opencode/yosys/bin/yosys`, `Yosys 0.33 (git sha1 2584903a060)` |

The 0.71 path and version are environment pins, not repository dependencies.
Every pre-existing JSON stays on Yosys 0.33; this task adds one image on 0.71
with its own SHA-256 and check.  The two toolchains coexist.

## 2. Reproduction (B0)

```bash
YOSYS=/tmp/opencode/oss/oss-cad-suite/bin/yosys ./external/opentitan/build.sh
# fetch.sh materialises the ten pinned files (git blob + SHA-256),
# applies external/opentitan/patches/prim_fifo_sync.patch,
# replaces prim_util_pkg.sv with external/opentitan/shim/prim_util_pkg.sv, and
# reproduces research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json
```

Measured from a fresh `fetch.sh`: `sha256 7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`,
49 cells (`$add` 5, `$adff` 3, `$and` 7, `$dff` 1, `$eq` 3, `$mul` 2, `$mux`
11, `$neg` 2, `$not` 9, `$or` 1, `$shift` 2, `$shiftx` 1, `$sub` 2).

The exact pipeline is recorded in `contract.json.yosys_pin.pipeline` and in the
header of the generated module.  The relative layout is part of the pin:
the patched `prim_fifo_sync.sv` at the working-directory root, the rest of the
RTL flat under `upstream/`, the shim under `shim/` (Yosys records those names
in each cell's `src` attribute).

**Shim (exactly six items, all checked in).**  (1) `prim_util_pkg` replaced by
a `vbits`-only stub in assignment form (Yosys 0.71 rejects the upstream
`return`); at `Depth = 2` the calls are `vbits(2) = 1`, `vbits(3) = 2`.
(2) `storage` flattened from `[Depth-1:0][Width-1:0]` to `[Depth*Width-1:0]`
and `storage[ptr]` → `storage[ptr*Width +: Width]` (Yosys 0.71 fails to detect
the width of the packed 2-D array); addresses are 0 and 8.  (3) No other source
change.  (4) `clr_i = 0` in the model.  (5) `Secure = 0` (no `prim_count` /
`prim_flop`, `err_o = 0`).  (6) `NeverClears = 0`.  Upstream files are
unmodified on disk; the patch is applied in the git-ignored `build/` tree.

## 3. Emitter (B1/B2)

```bash
python3 scripts/yosys_to_lean.py --prim-fifo-d2          # write the module
python3 scripts/yosys_to_lean.py --prim-fifo-d2 --check  # CI: empty diff
```

`PrimFifoD2Image` identifies the three `$adff` registers and the 16-bit `$dff`
storage by net name (P2), checks the ARST values (0/0/1), and then evaluates
**all 49 cells** under each of the 128 concrete control assignments
(`4 wptr × 4 rptr × 2 under_rst × 2 wvalid × 2 rready`, with `clr_i = 0`).
`wdata_i` and the storage Q bits stay symbolic: under a concrete control every
remaining bit must be a constant, one `wdata_i` bit or one storage bit.  The
checks are P3–P8; the 16-bit write cone is compared with
`if push then update mem (wptr % 2) inData else mem`, the read cone with
`empty ? 0 : mem (rptr % 2)`.  Any unsupported cell, non-selective payload
dependency, port/register/census mismatch or changed SHA-256 exits 2 with no
output file.  The output is byte-deterministic (`--check`).

Regression: after the additive extension, `--check` (skid), `--check-family`
(yosys-param), `--depth 2/3/4`, `--arbiter` and `--prim-fifo-d2` are all
byte-identical, so the 0.33 paths are unchanged.

## 4. Proof (B3–B8)

`SilicaMine/Spec/YosysPrimFifo.lean`, namespace `SilicaMine.Spec`.  The frozen
headline is a **state** equality (the issue's `fifoStep 1 (toRtl s)` is not
well-typed: `fifoStep` acts on `List`), with `primFifo_abs_step` as the abstract
corollary.  `primFifoInv` is needed: `underRst = true` blocks the netlist write
but not `fifoStep`, and `wptr = rptr + 3 (mod 4)` is representable but
unreachable.

Proof shape: 48 cases = 12 reachable pointer pairs × 4 input bit pairs, with
`mem` and `inData` symbolic; the invalid pointer pair is eliminated by the
invariant.  No `decide` on the full state (2^21 states — infeasible and wrong
on the invalid pair), no `bv_decide`, no `native_decide`, no custom axiom.
`#print axioms` on the headline, trace, data integrity and back-pressure
theorems: `[propext, Classical.choice, Quot.sound]`.

20 theorems, 26 declarations.  Five content theorems and two step-list
correspondences transfer from `Protocol.SyncFifo`.

## 5. Audit (B9/G4)

`python3 scripts/audit_runner.py research/tasks/opentitan-fifo` → **PASS**
(vacuity OK, 3/3 mutants killed; no crosscheck script, by instruction; the
Stage-4 reviewer adds `indep_*.lean`).

- Vacuity (`audit/vacuity.lean`): empty, full, a both-handshake state at
  occupancy 1, a wrapping state (`wptr = 0, rptr = 3`), and the two
  non-invariant witnesses.  The last two also show the one-step equality is
  false outside `primFifoInv` (count 0 vs 2).
- Mutants (each refuted by `decide`):
  - `mutant_pass.lean` — `Pass = 1` pass-through output; killed at the empty
    state with `inValid = true` (`outValid` true vs false).
  - `mutant_full.lean` — `full` confused with `empty`; killed at the empty
    state (`inReady` false vs true).
  - `mutant_wrap.lean` — the write pointer does not advance on push; killed at
    the empty state with `inValid = true` (count 0 vs 1).
- `OutputZeroIfEmpty` is **not** a mutant: when empty, `outData = none`
  regardless of the raw `rdata_o`, so a flipped parameter is unobservable
  through `FifoOutput`.  The emitter still refuses a non-zero empty read (P6).

## 6. Contract clarifications (no theorem weakened)

1. **Vacuity item (3)** asks for a *full-state* push and pop with both
   handshakes.  In this block `wready_o = ~full_o & ~under_rst`, so a full FIFO
   cannot accept a beat while popping.  The both-handshake witness is taken at
   occupancy 1 (`wptr = 1, rptr = 0`); the full state is exercised separately.
   Corrected witness, not a weakened one.
2. **`rvalid_o` vs `outValid`.**  For `Pass = 0` the netlist's `rvalid_o` is
   `~empty`, not gated by `under_rst`; the frozen `outValid` is
   `!empty && !underRst`.  They agree on every state with `underRst = false`
   (i.e. on `primFifoInv`) and differ only on the unreachable
   `underRst = true && !empty` states.  The emitter checks
   `rvalid_o == ~empty` on all 128 assignments and the model formula on the
   invariant half; `primFifo_out` assumes `primFifoInv`, so nothing is
   weakened.
3. **Reset holds the memory.**  The storage `$dff` has no reset; the generated
   step holds `mem` when `rst_n` is low and the write cone is checked on the
   reset-deasserted branch.  A physical write during an asserted reset from a
   live state is outside the claimed trajectory and is a non-claim.

## 7. Non-claims

The adapted image, not byte-identical upstream; `Pass = 1`, `Secure = 1`,
`NeverClears = 1`, `clr_i = 1`, symbolic `Depth`/`Width`, the first
`under_rst` cycle and the raw `full_o`/`depth_o`/`err_o` outputs are out of
scope; Yosys 0.71+164, its JSON serialisation and the emitter's recognition
rules P1–P9 are part of the trusted base; the kernel proves the image of the
checked-in JSON, not the translator or the patch; two Yosys versions are pinned
and both are trusted; the memory zero is the `init`/`gPost` convention; the
abstract FIFO theorems are not new; no synthesis, timing, X/Z or
SystemVerilog-conformance claim.

# Stage 3 notes — `prim-fifo-secure` (issue #148)

- **Classification**: `REFORMALIZATION` / artifact-library extension.  No
  mathematical novelty, no publication or metadata changes.
- **Additive module**: `SilicaMine/Spec/PrimFifoSecure.lean` (namespace
  `SilicaMine.Spec`, `SecureFifo*` / `secureFifo*` / `PrimFifoSecure*` /
  `primFifoSecure*` prefix).  No frozen definition, theorem, generated model
  or pinned JSON is edited.  Append-only anchors: one `import` line in
  `SilicaMine.lean` and four `#print axioms` lines in
  `scripts/check_axioms.lean`.

## Pinned closure and shim trust boundary

The pinned 140-cell adapted Secure=1 image is
`research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json`
(SHA-256 `83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20`),
reproduced byte-identically by `external/opentitan/build-prim-fifo-secure.sh`
under Yosys 0.71+164 from commit
`d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` with the #46 closure/patch and the
three added upstream files pinned in
`external/opentitan/sources-prim-fifo-secure.json`.

Promoted representation-only shims live under
`external/opentitan/shim/prim-fifo-secure/` (plus the reused
`shim/prim_util_pkg.sv`) and are byte-identical to the frozen probe snapshots
under `research/tasks/prim-fifo-secure/probe/shim/`.  Their scope is limited
to: enum-to-localparam exact action values, generic-flop module rename, and
`prim_count` header import removal / `logic [3:0] PossibleActions = 4'hF` /
2-D packed array flattening to indexed part-selects.  Active logic
constants/expressions are unchanged; `scripts/crosscheck/prim-fifo-secure.py`
checks the pins, exact localparam map, reverse-rename reconstructed upstream
SHA, active logic token preservation, and saboteur detection.

## Results

- `primFifoSecure_pin_binding`: JSON path/SHA, Yosys 0.71+164, 140 cells,
  16-bit storage, and the seven `$adff` + one 16-bit `$dff` register cell
  names are bound in `primFifoSecurePin`.
- `secureFifo_err_zero_of_reachable`: under `secureFifoReachableInv` (both
  pointer primary+secondary sums = 3, both registered error bits false),
  reset and deasserted steps preserve the complement sums and error-free
  state; top `secureFifoErr = wErr || rErr` stays false.
- `secureFifo_one_step_projection`: unconditional one-step projection from
  `secureFifoToGState` (primary pointers, `underRst`, storage) to frozen
  `Gen.PrimFifoD2.step`.
- `secureFifo_secure_bridge`: combines projection, error-free, and invariant
  preservation for every reachable-invariant state and every reset/input.
- G4: vacuity exit 0; 6/6 implementer mutants killed; independent stdlib
  crosscheck PASS with 92 checks (140-cell census/register pins, shim scope,
  exact 140-cell evaluator over reset/exhaustive/3000 random steps, 600
  random rst/clr invariant steps, 11 sabotage variants detected).
- Axioms: `#print axioms` for the four theorems stays within
  `[propext, Classical.choice, Quot.sound]`; no `sorry`/`admit`/custom
  axiom/`native_decide`/`bv_decide`.

## Scope and non-claims

Adapted Secure=1 image only (`Depth=2, Width=8, Pass=0, OutputZeroIfEmpty=1,
Secure=1, NeverClears=0`); not a byte-identical upstream compile.  Yosys JSON
serialization and the documented representation-only shims are trusted base
and independently crosschecked.  The hand model is a two-state transcription;
its fidelity to the pinned JSON is checked by the independent crosscheck, not
by a kernel proof of Verilog semantics.  `clr_i = 0` is fixed; the projection
is intended for the reset-deasserted trajectory after cycle-0 reset.  The
mid-stream reset storage-write caveat (asserting `rst_ni=0` with an active
`wvalid_i` from a non-`under_rst` state can update the reset-less `$dff`
storage while the model/`Gen.step` holds it) is outside scope and is only
documented/observed by the crosscheck.  No physical fault-injection
completeness/security guarantee, no full Verilog/SystemVerilog semantics, no
synthesis/timing, no mathematical novelty, no publication.  Registry/paper/
corpus-index integration is deferred (same as #146/#147) pending a separate
paper integration issue.

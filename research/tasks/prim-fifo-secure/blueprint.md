# Blueprint — `prim-fifo-secure` (issue #148)

Status: Stage 2 (G0–G2 documents + typecheck sketch). Classification:
**REFORMALIZATION / artifact-library extension** of #46 `Gen.PrimFifoD2` /
`YosysPrimFifo` and the Stage 0 Secure=1 probe; no mathematical novelty claimed.

## Public claim

For the pinned adapted OpenTitan `prim_fifo_sync` `Secure=1` image
(`Depth=2, Width=8, Pass=0, OutputZeroIfEmpty=1, Secure=1, NeverClears=0`,
Yosys 0.71+164, commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e`; 140-cell
JSON SHA-256 `83308703b02132d655dc5aecdfe0c522047c6e73f44a8bbcca411096be0fdd20`),
in a new additive module `SilicaMine.Spec.PrimFifoSecure` only:

1. Bind the pinned JSON path/SHA/Yosys version/140 cells/7 `$adff` + 16-bit
   `$dff` register names and widths via `PrimFifoSecurePin` /
   `primFifoSecure_pin_binding`.
2. Define hand model `SecureFifoState` with primary/secondary 2-bit counters
   (`wptrPri/wptrSec/rptrPri/rptrSec`), two registered error bits
   (`wErr/rErr`), `underRst`, and reset-less storage `mem : Fin 2 → BitVec 8`;
   `secureFifoErr s := s.wErr || s.rErr`; complement invariant
   `secureFifoSumInv` (each primary+secondary sum = 3) and reachable invariant
   `secureFifoReachableInv` (sum invariant ∧ wErr=false ∧ rErr=false).
3. Define `secureNextCount` matching `prim_count` (`Width=2`, `Clr|Set|Incr`)
   wrap-set primary update and complementary secondary update, and
   `secureFifoStep` (`clr_i=0`) whose reset branch mirrors `$adff` ARST
   (primary 00, secondary 11, err 0, under_rst 1) with storage hold, and whose
   deasserted branch matches primary/secondary counters, registered error
   timing, `under_rst` clear, and push/pop storage update.
4. Define projection `secureFifoToGState (s) : Gen.PrimFifoD2.GState` keeping
   `wptrPri/rptrPri/underRst/mem`.
5. Prove headline `secureFifo_secure_bridge`: from any reachable-invariant
   state and any `rst_n` / `FifoInput`, one-step projection equals
   `Gen.PrimFifoD2.step (secureFifoToGState s) rst_n i`, `secureFifoErr` is
   false, and `secureFifoReachableInv` is preserved. Supporting:
   `secureFifo_err_zero_of_reachable`, `secureFifo_one_step_projection`,
   `primFifoSecure_pin_binding`.

Scope/non-claims: adapted image, `clr_i=0` fixed, reset-deasserted trajectory
after cycle-0 reset (mid-stream reset storage write caveat outside scope); hand
model fidelity and representation-only shim scope are mandatory independent
crosscheck objects; no physical fault-injection completeness/security, no full
Verilog semantics, no synthesis/timing, no mathematical novelty, no publication.

## Pinned closure and shim scope (Stage 0 probe evidence)

Upstream commit `d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e` (Apache-2.0), added
unmodified files:

| Upstream path | SHA-256 | bytes |
| --- | --- | --- |
| `hw/ip/prim/rtl/prim_count.sv` | `ca250480…` | 12,206 |
| `hw/ip/prim/rtl/prim_count_pkg.sv` | `8e465ed2…` | 595 |
| `hw/ip/prim_generic/rtl/prim_generic_flop.sv` | `aee23ae2…` | 620 |

Probe shims (snapshot `research/tasks/prim-fifo-secure/probe/shim/`) are
representation-only:
- `prim_count_pkg.sv` (SHA `aa36f776…`): enum typedef → same 4-bit localparams.
- `prim_flop.sv` (SHA `6645d657…`): generic flop module rename.
- `prim_count.sv` (SHA `c3865b4c…`): header package import removed (Yosys 0.71),
  `PossibleActions` `logic [3:0] = 4'hF`, 2-D packed arrays flattened to flat
  vectors with indexed part-selects.
- `prim_util_pkg.sv`: existing #46 vbits shim (SHA `121c9e80…`) reused.

Yosys pipeline: `read_verilog -sv -I upstream -I shim` with those shims,
`chparam Depth=2 Width=8 Pass=0 OutputZeroIfEmpty=1 Secure=1 NeverClears=0`,
`hierarchy -top prim_fifo_sync; proc; opt_clean; flatten; delete t:$scopeinfo;
opt_clean; write_json`. Two runs byte-identical; JSON checked in at
`research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json`.

## Frozen substrate and anchors

| Path | SHA-256 | Role |
| --- | --- | --- |
| `SilicaMine/Spec/Gen/PrimFifoD2.lean` | `a1f47241…` | frozen Secure=0 generated model; imported only |
| `SilicaMine/Protocol/SyncFifo.lean` | `009f7b1c…` | FifoInput/FifoOutput |
| `SilicaMine/Spec/RtlSyncFifo.lean` | `36c798a6…` | transitive dependency |
| `SilicaMine.lean` / `scripts/check_axioms.lean` | `466f8f4b…` / `a80ed815…` | append-only anchors at Stage 3/G5 only |
| `research/tasks/prim-fifo-secure/data/prim_fifo_secure_d2_w8.json` | `83308703…` | pinned 140-cell JSON, read-only |

## Dependency DAG

```
pinned JSON + shims/upstream pin (Stage 0 probe)
  ├─ S1 PrimFifoSecurePin + primFifoSecure_pin_binding
  ├─ S2 SecureFifoState / secureFifoErr / SumInv / ReachableInv / secureNextCount / secureFifoStep / toGState
  ├─ S3 secureFifo_err_zero_of_reachable (sum+err preservation)
  ├─ S4 secureFifo_one_step_projection (hand model vs Gen.PrimFifoD2.step)
  ├─ S5 headline secureFifo_secure_bridge (S3 ∧ S4)
  ├─ S6 vacuity + 6 implementer mutants + ≥1 reviewer independent mutant
  ├─ S7 stdlib exact crosscheck: JSON SHA/census/register map + shim scope/meaning-preservation +
  │      full netlist evaluator vs hand model/Gen projection + sabotage variants
  └─ S8 G4/G5 integration (append-only SilicaMine.lean/check_axioms, verify.sh)
```

## Gate plan

- **G0**: files in `research/tasks/prim-fifo-secure/`; contract lint PASS;
  Skeleton `lake env lean` exit 0 with expected `sorry` warnings only.
- **G2/G3**: new additive `SilicaMine/Spec/PrimFifoSecure.lean`; proofs closed;
  no `sorry`/`admit`/custom axiom/`native_decide`/`bv_decide`; imports frozen
  Gen/PrimFifoD2 + Protocol/SyncFifo only; no frozen edit.
- **G4**:
  - vacuity: post-reset concrete state (0/3/0/3, err false, underRst true,
    arbitrary all-.x storage); push step primary 0→1, secondary 3→2, sum=3;
    reset ARST + storage hold; one-step projection; pin binding; caveat
    documented not asserted.
  - 6 implementer mutants + ≥1 reviewer independent mutant all killed.
  - `scripts/crosscheck/prim-fifo-secure.py`: pinned JSON SHA/census/register
    pins + shim files SHA/representation-only transform checks + exact
    evaluation of 140-cell JSON vs Lean hand model/Gen projection on clean
    streams/reset/all-.x storage + 500-step invariant + sabotage variants
    (primary no-incr, secondary constant, err wrong, reset ARST, storage clear,
    push wrong lane, JSON/shim mismatch); `Checker.finish()` JSON report.
  - axiom whitelist `[propext, Classical.choice, Quot.sound]`.
- **G5**: `bash scripts/verify.sh` exit 0; append-only anchors; no external
  publication/metadata changes.

## Falsifiers / kill criteria (frozen in contract)

1. Shim meaning-preservation failure / non-representation-only active logic change.
2. Clean Yosys 0.71 closure cannot reproduce 140-cell JSON SHA byte-identically.
3. `secureFifo_err_zero_of_reachable` / `secureFifo_one_step_projection` false
   or concrete non-vacuous witness missing.
4. Wrapper/re-skin of #46 Gen.PrimFifoD2 / generic arithmetic without new 7-cell
   secure-counter invariant or pinned JSON dependence; known-initial-state /
   `simp` wrapper.
5. Scope overclaim: physical fault-injection completeness/security, full
   Verilog/synthesis/timing, mid-stream reset write, clr_i nonzero, math novelty.
6. Vacuity/mutant/crosscheck/axiom gate failure, frozen edit, native_decide/custom
   axiom/sorry.

## Non-claims

Adapted Secure=1 image only; no byte-identical upstream compile; Yosys JSON
serialization and documented shims are trusted base and crosschecked; hand
model fidelity is verified by independent crosscheck; `clr_i=0`; mid-stream
reset storage-write caveat outside scope; no physical fault coverage/security
guarantee; no full Verilog/X semantics or synthesis/timing; no mathematical
novelty; no publication without explicit approval.

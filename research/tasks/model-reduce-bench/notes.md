# Stage-3 notes: `model-reduce-bench` (issue #52)

## Tool (TCB argument)

`SilicaMine/Core/ModelReduce.lean` implements `model_reduce` and `cone_eq`.
`model_reduce` is projection-first: a structure is unfolded only at an
`Expr.proj` / projection-function head, the requested field is extracted, and
a chain of nested `let`s is collected into an array and substituted once with
`Expr.instantiateRev`.  Reduced subexpressions are cached in a goal-local
`IO.Ref (Std.HashMap Expr Expr)`.  The reduced type is installed by
`MVarId.replaceTargetDefEq`, so the **kernel** rechecks definitional equality;
the tactic is outside the TCB.  No `axiom`, `sorry`, `admit`, `native_decide`,
`unsafe` cast or imported ASIClib code.  `cells_simp` is unavailable (ASIClib
only); the terminal is `with_reducible rfl` → `simp [hw_simp]` (task-local
simplifier configured in the link module, generated defs tagged there) → kernel `decide +revert` (the
F3 fallback: `bv_decide` emits an extra `_native.bv_decide.ax_1_5` axiom here);
`Nat.fold` is unfolded only when a `$pmux` marker is present
(inert for all three images).

## Emitter and pins

Two additive modes of `scripts/yosys_to_lean.py`:
`--prim-arbiter-ppc-n4-edp1-dw8` (22 cells, 16x16x2x6 assignments, 190,464
bit checks) and `--prim-arbiter-ppc-n8-edp0` (26 cells, 256x256x2 assignments,
19,922,944 bit checks).  Both refuse on SHA, census, port, net-name, cell-type,
reset, AST/cell or closed-form mismatch and write no file on refusal.
The baseline `--prim-arbiter-ppc-n4` re-emission is byte-identical (SHA
`ad9c1233…64d1c`), and the existing seven theorems are untouched.  The old
Yosys 0.33 paths are not touched.  Both new JSONs are checked in under `data/`
with the full SHAs from the probe files.

## STUCK: frozen full-word EDP=1 datapath law

The frozen first lemma asserts `data_o = data_i[idx] : BitVec 8`, i.e. a
full 8-bit word per requester.  The pinned shim (`shimA/prim_arbiter_ppc.sv`,
line 44) declares `input [DW-1:0] data_i`, not an unpacked `[N]` array, so
`data_i[i]` is a *single bit*.  In the pinned 22-cell JSON, `data_i` has only
8 bits, the four data muxes select bits 9/10/11/12 for lanes 0/1/2/3, and
`data_o[7:1]` are constant zero.  With `data[0]=0x0f`, `data[1]=0xf0`,
`req=0011`, `ready=true` the netlist gives `idx=0` and `data_o=0x01`, not
`0x0f`.  The frozen law is therefore false of the pinned artifact and cannot
be proved without changing the shim/JSON pin (a new G0).  Per the contract's
escalation rule this is reported as `STUCK` with concrete evidence; the
fallback N=8 `mask_top_step` law was proved, and the EDP=1 datapath theorem
`primArbiterPpcData_eq` retains the frozen signature but states the faithful
zero-extended bit law (`&&& 1`).  No theorem statement was silently changed.

## Regression laws

Nine kernel-checked theorems, in the facade `SilicaMine/Spec/YosysPrimArbiterPpcLarge.lean`
and its submodules `YosysPrimArbiterPpcEdp1Link` (five), `YosysPrimArbiterPpcN8Base`
(shared aliases/predicates) and four one-theorem N=8 modules.  The split is
required because one combined module OOM-killed on the 7.6 GiB host:
five at N=4/EDP=1/DW=8 (data, mask top-step, gnt onehot0, idx/gnt agreement,
backpressure lock) and four at N=8/EDP=0/DW=32 (mask top-step, gnt onehot0,
idx/gnt agreement, backpressure lock).  `maskTopInv4/8` and `onehot0_4/8`
keep the inherited #50 Fin-quantifier shapes; bit-trick equivalences are
proved once by `decide +revert` so the kernel decision procedure sees only
fixed-width bit operations in the step laws.
All declarations are axiom-clean (see `scripts/check_axioms.lean`).

## Audit / benchmark

`audit/vacuity.lean` holds five concrete witnesses; `audit/mutants/` holds the
three implementer mutants (data mux wrong index, N=8 mask wrap, N=8 idx/gnt
mismatch), all of which must fail.  Two `indep_*` mutants are reserved for the
fresh Stage-4 reviewer.  `scripts/crosscheck/model-reduce-bench.py`
independently evaluates the cell cones in exact Python arithmetic and includes
a sabotage run.  The A/B harness is `bench/run_ab.py` with the two arm files
in `bench/`; raw data is in `data/timing-raw.jsonl`.  F2 **fired**: minimum user time 85.46 s (`simp+decide`) vs 87.49 s
(`model_reduce+cone_eq`), ratio 0.977, no gain; min RSS essentially equal
(4,824,076 vs 4,825,236 KB).  The contribution is therefore an
**implementation cleanup** (実装上の整理), not a faster tactic; see
`notes/benchmark.md` and the six raw records in `data/timing-raw.jsonl`.

## Non-claims

No ASIClib code vendored, no Apache-2.0 text in `SilicaMine/`, no pono, no
`sorry`/`admit`/`native_decide`, no symbolic N, no 34-cell both-on image, no
general simplifier or completeness claim for `model_reduce`, and no claim that
it is faster.  The numbers in the benchmark are local evidence only.

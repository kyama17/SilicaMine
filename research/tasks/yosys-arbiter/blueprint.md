# Blueprint: `yosys-arbiter` (generated `rr_arbiter`, `N_REQ = 4`, bit-level cells)

## Goal

Extend `scripts/yosys_to_lean.py` with the six bit-level cells
`$mod/$shiftx/$shift/$neg/$or/$logic_and`, widen the 4-bit `$not/$and` and the
signed `$add/$sub/$eq` patterns, emit **one** Lean module from the checked-in
Yosys 0.33 JSON of `rtl/rr_arbiter.sv` at `N_REQ = 4`, and prove in the kernel,
for every generated state and every `ArbInput`, that the emitted transition is
the independently hand-written `rtlArbiterStep` after the decode
`toRtl : GArbState -> RtlArbiterState` — with **no invariant hypothesis** —
then transport the trace theorem and the four RTL corollaries.

The new content is the **generated-model link for a control block with bit-level
shift/mod/neg cells**, the **in-range lemma for `$shiftx`** and the **refusal
boundary** for the new signedness/width combinations. It is not a new arbiter
theorem: the 19 `Protocol.RoundRobinArbiter` theorems are re-instantiated and
the four RTL corollaries are re-derived, not new.

## Non-goals

No `N_REQ != 4`, no symbolic `N_REQ`, no signed `$mod`, no `$sshr`, no variable
shift amount whose range is not proved, no multi-bit `$logic_and`, no 4-state X
semantics of `$shiftx`, no new parser, no `bv_decide`/`native_decide`, no
synthesis/timing claim, no theorem for an arbitrary `grant` word beyond the
1,024-case table.

## Artifacts

| Path | Kind | Contents |
| --- | --- | --- |
| `research/tasks/yosys-arbiter/data/rr_arbiter_n4.json` | input, frozen | 73-cell Yosys 0.33 JSON, sha256 `813fd5f0…` |
| `research/tasks/yosys-arbiter/data/yosys_eval.txt` | input, frozen | the 64-pair `(ptr, req) -> (ptr_d, grant_d)` Yosys `eval` log |
| `research/tasks/yosys-arbiter/probe/ArbGen.lean` | reference, frozen | Stage-1 probe: the exact generated body and the 64/1024-case tables |
| `scripts/yosys_to_lean.py` | tool, frozen at G3 | monomorphic/skid/fifo modes unchanged + the six new cells and widened patterns |
| `SilicaMine/Spec/Gen/ArbiterN4.lean` | generated, no hand edits | `GArbState`, `step`, `out`, `init` |
| `SilicaMine/Spec/YosysArbiter.lean` | bridge, frozen at G3 | `toRtl`, `toOut`, `arbInputOfBits`, `reqWord`, `gStep/gOut/gInit`, `gRun`, the theorems |
| `research/tasks/yosys-arbiter/sketches/Skeleton.lean` | G2 | the frozen theorem signatures, typechecked outside `SilicaMine/` |
| `research/tasks/yosys-arbiter/audit/vacuity.lean` | G4 | `ptr = 3, req = 0`; `ptr = 3, req = 1`; `ptr = 2, req = 8`; reset |
| `research/tasks/yosys-arbiter/audit/mutants/*.lean` | G4 | 3 mutants (must fail) + reviewer `indep_*` |
| `scripts/crosscheck/yosys-arbiter.py` | G4 | independent JSON interpreter + reset cases + sabotage |

The JSON and the eval log are checked in; the reviewer can re-run the
crosscheck and `--check` without Yosys installed.

## Frozen emitted model (the target text)

```lean
structure GArbState where
  ptr : BitVec 2
  grant : BitVec 4

def step (s : GArbState) (rst_n : Bool) (i : BitVec 4) : GArbState :=
  { ptr := if rst_n then <ptr cone> else 0
    grant := if rst_n then <grant cone> else 0 }

def out (s : GArbState) : BitVec 4 := s.grant

def init : GArbState := { ptr := 0, grant := 0 }
```

The `<ptr cone>` and `<grant cone>` are the 73-cell emission, not a hand
transcription. The Stage-1 probe's `rawStep` is the reference body (diff the
fresh `--check` output against `probe/ArbGen.lean` before proving). The six cell
terms are frozen in `contract.json` (`cell_semantics`); the important shapes
are:

```lean
-- $mod
a.umod (4 : BitVec 32)
-- $shiftx
BitVec.setWidth 1 (if b.toInt >= 0 then a >>> b.toNat else a <<< (-b).toNat)
-- $shift
if b.toInt >= 0 then BitVec.zeroExtend 4 (1 : BitVec 1) >>> b.toNat
else BitVec.zeroExtend 4 (1 : BitVec 1) <<< (-b).toNat
-- $neg
-a
-- $or
a ||| b
-- $logic_and
(if (a != 0) && (b != 0) then (1 : BitVec 1) else 0)
-- reused, widened
~~~a          -- 4-bit $not
a &&& b       -- 4-bit $and
```

The link adds `toRtl`, `toOut`, `arbInputOfBits`, `reqWord`, `gStep`, `gOut`,
`gInit`, `gRun`, a local `DecidableEq RtlArbiterState`, and the theorems. The
exact statements are in `contract.json` (`formal.*`).

## Emitter design (extension of `scripts/yosys_to_lean.py`)

The monomorphic skid path and the F1/F3a family paths are byte-frozen. The
arbiter extension is a new module-keyed map (`ArbiterN4`) and a set of cell
renderings gated by the frozen signedness/width patterns.

### E1 — Module map

```
module : rr_arbiter          (N_REQ = 4 only)
state  : ptr_q  -> ptr   (BitVec 2)
         grant  -> grant (BitVec 4)      -- the $adff Q nets
input  : req    -> i     (BitVec 4)
output : grant  -> out   (BitVec 4)
reset  : rst_n (active low), clock: clk
```

Unknown names, a different `N_REQ`, or an extra register are refusals.

### E2 — Six new cells

Add the renderings in `contract.json` (`cell_semantics`). The widths and
signedness are checked per cell; a mismatch is a refusal. `$shiftx` is accepted
only when its amount is a literal in `[0, A_WIDTH)` or an `(e umod c)` cone with
`0 < c <= A_WIDTH`; the emitted term is total but the in-range lemma is the
reason the X branch is dead.

### E3 — Widened `$not/$and` and signed `$add/$sub/$eq`

* `$not` accepts `A_WIDTH = Y_WIDTH` (not only 1 bit); `$and` accepts
  `A_WIDTH = B_WIDTH = Y_WIDTH` (not only a control word).
* `$add` accepts the unsigned `2 + 32 -> 32` and signed `32 + 32 -> 32` forms;
  `$sub` the signed `33 - 32 -> 33` form; `$eq` the signed `32 x 32 -> 1` form.
  The sign extension is explicit (`zeroExtend`/`signExtend`), not left to
  SystemVerilog's implicit rules.
* A data-class port on a comparator/adder is still a refusal only for the
  width-law (`Family`) modes; the monomorphic mode is a fixed 73-cell image.

### E4 — Regression

* `python3 scripts/yosys_to_lean.py --check --out SilicaMine/Spec/Gen/SkidDw1.lean`
  exits 0 and the file is byte-identical (`3317238a…`).
* The F1 and F3a `--check-family` runs still exit 0.
* `lake env lean SilicaMine/Spec/Gen/ArbiterN4.lean` exits 0.

## Lemma DAG (leaf-first)

```
B0  decode/aliases       GArbState, gStep/gOut/gInit, gRun, toRtl, toOut,
                         arbInputOfBits, reqWord, local DecidableEq            [rfl/simp]
 │
B1  index arithmetic     shiftx_in_range, reqWord_getLsbD,
                         rtlArbiterStep_req_congr                             [Nat.mod_lt; getLsbD_ofBoolListLE; 4 index rewrites]
 │
B2  TABLE (the core)     gStep_state  (4 x 16 x 16 = 1024)                    [decide +revert]
 │
B3  HEADLINE             genArb_step                                          [B2 + B1]
 ├── B4a reset           genArb_reset                                        [rfl]
 ├── B4b init            genArb_init                                         [simp]
 └── B4c out             genArb_out                                          [funext + getLsbD_of_ge]
        │
B5  trace                genArb_trace                                        [induction: B3 + B4b]
        │
B6  transfers (optional) genArb_onehot0, genArb_grant_implies_req,
                         genArb_work_conserving, genArb_starvation_free      [one-line rewrites via B5; not new]
```

* **B2 is the first real lemma.** `decide +revert` enumerates `ptr` (4),
  `grant` (16) and `r` (16). Add `set_option maxRecDepth 1000`; do **not** add
  `maxHeartbeats 0` (not needed). The local `DecidableEq RtlArbiterState`
  instance is required because `Spec/RtlArbiter.lean` has no `deriving`.
* **B3** uses `gStep s i = step s true (reqWord i)` and
  `rtlArbiterStep_req_congr` to replace `arbInputOfBits (reqWord i)` by `i`.
* **B4a** must be `step s false r = init`, not `gStep s false r = init` if
  `gStep` hides `rst_n`; keep the generated reset explicit.
* **B5** starts at `init`, so the trace is the reset-deasserted run only.
* **B6** is optional; the four corollaries are re-derivations, not new.

Expected cost: the probe proves B0–B5 in roughly 40 s user (two copies of the
table); a single table is ≈15–20 s. The 1,024-case table is the only heavy step.

## Workstreams for Stage 3

| # | Work | Gate |
| --- | --- | --- |
| W1 | Emitter E1/E2: six new cells + the exact widths/signedness | `--check` on the arbiter JSON emits `ArbiterN4.lean` |
| W2 | Emitter E3/E4: widen `$not/$and`, signed `$add/$sub/$eq`; keep skid/fifo byte-identical | `--check` and both `--check-family` runs exit 0 |
| W3 | Link B0–B5 | `genArb_step`, `gStep_state`, `genArb_reset`, `genArb_init`, `genArb_out`, `genArb_trace` compile; axioms in whitelist |
| W4 | Optional transfers B6 | the four generated-side corollaries compile (not required) |
| W5 | Audit: vacuity (ptr = 3, req = 0; one-hot grant), 3 mutants, crosscheck, independent mutant | `scripts/audit_runner.py research/tasks/yosys-arbiter` passes |
| W6 | Integrate: import in `SilicaMine.lean`, `#print axioms` in `scripts/check_axioms.lean`, `verify.sh` | exit 0 |

### Budget and escalation

`max_rounds = 8`, `max_wall_min = 180`. Escalate (`STUCK: <file> <lemma>
<error>`) if the emitted body differs from the probe's `rawStep` in a way that
is not a definitional equality, if `decide +revert` still fails after
`maxRecDepth 1000`, or if a mutant is not killed after two attempts (check the
`non_mutants` list first).

## Risks and decision points

1. **Emitted body vs probe (R1).** The 73-cell body is large; the probe is the
   reference. Diff before proving. If the emitter's `$shiftx`/`$shift`/`$mod`
   terms are only propositionally equal, add the missing `simp` lemmas; do not
   change the frozen statements.
2. **`DecidableEq` / `maxRecDepth` (R2).** `RtlArbiterState` has no `deriving`;
   add the local instance. `maxRecDepth 1000` is enough; the default fails.
   `maxHeartbeats 0` is not needed.
3. **X path (R3).** Do not claim a `$shiftx` sign/x mutant is killed. The path
   is dead by `shiftx_in_range`; the mutants are non-mutants.
4. **Signedness (R4).** All reachable values are `0..6`; signedness-only
   mutants of `$add/$sub/$eq/$mod` are unobservable. The contract says so.
5. **Widening `$not/$and` (R5).** The skid/fifo regression gates must remain
   byte-identical. If a widened rule changes an existing emission, gate it by
   module/cell type.
6. **`N_REQ = 4` only (R6).** Do not silently generalize; a second `N_REQ` is
   F4.

## Reviewer checklist (Stage 4)

1. `contract.json` lints; `formal.statement` is the statement in the link;
   `s =` then `i`, no width binder; no `inv` in the step theorem.
2. `git diff` of `ArbiterN4.lean` is empty relative to a fresh `--check`;
   `YosysArbiter.lean` has no `sorry`/`admit`/custom `axiom`; `#print axioms`
   is within the whitelist.
3. `frozen_hashes` match; the JSON sha256 is `813fd5f0…`; the eval log is the
   64-pair log.
4. Vacuity: `ptr = 3, req = 0` holds the pointer and clears the grant;
   `ptr = 3, req = 1` gives a one-hot grant and wraps the pointer; the reset
   case gives `(0,0)`.
5. Mutants: the three contract mutants fail; the `indep_*` mutant fails; the
   listed non-mutants are not required to fail.
6. Faithfulness: `gStep` uses `rst_n = true`; `genArb_reset` is about the
   generated `step s false r`; `out` is the 4-bit grant port; `toOut` is the
   interface decode; `$shiftx` is totalized but dead; `N_REQ` is exactly 4.
7. Crosscheck: all 64 `(ptr, req)` pairs and 16 grant words; reset; sabotage
   runs for the three mutants.

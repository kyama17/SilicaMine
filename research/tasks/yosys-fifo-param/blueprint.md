# Blueprint: `yosys-fifo-param` (F3a — generated `sync_fifo`, `DEPTH = 2`, symbolic `DATA_W`)

## Goal

Lift the F1 width-symbolic link from `skid_buffer` to `rtl/sync_fifo.sv` at
**fixed `DEPTH = 2`** (Lean `N = 1`): read the checked-in family of six Yosys
0.33 JSONs (`DATA_W ∈ {1,2,3,5,8,32}`), fit the width law over the family,
emit **one** Lean module at `{W : Nat}`, and prove in the kernel, for every
`W`, every state and every input, that the emitted transition is the
independently hand-written `rtlFifoStep 1` after the decode
`toRtl : GState W → RtlFifoState (BitVec W) 1` — with **no invariant
hypothesis** — then transport the trace theorem for the zero-initialised
memory, and audit the result at `W = 1` and `W = 5`.

The new content is the **generated-model link for a block with a `$dff` memory
array, counter arithmetic and multi-bit control**, plus the **checked array
fold** and the **width-law test on memory**. It is not a new FIFO theorem
(`RtlSyncFifo` is already parametric in `N` and `α`), not a parametric
translator for arbitrary SV (F2), and not symbolic `DEPTH` (F3b).

## Non-goals

No new parser, no SystemVerilog semantics, no `bv_decide`/`native_decide`, no
`decide` at a fixed width, no `Rtl` structure equality via `funext`, no
symbolic `DEPTH`, no `DEPTH = 3` instance in this contract, no synthesis or
timing claim, no claim about bits inside a payload word, no theorem for a run
from a non-zero memory.

## Artifacts

| Path | Kind | Contents |
| --- | --- | --- |
| `research/tasks/yosys-fifo-param/data/manifest.json` | input, frozen | family paths + sha256 + pipeline + the `W = 0` refusal witness + census |
| `research/tasks/yosys-fifo-param/data/fifo_d2_w{1,2,3,5,8,32}.json` | input, frozen | family members (28 cells each, identical structure) |
| `research/tasks/yosys-fifo-param/data/fifo_d2_w0_refused.json` | input, frozen | negative test: the payload law must not fit at `DATA_W = 0` |
| `scripts/yosys_to_lean.py` | tool, frozen at G3 | monomorphic skid mode (unchanged) + F1 family mode + the F3a extension (module-keyed names, `$dff`, arrays, multi-bit control) |
| `SilicaMine/Spec/YosysFifoParam.lean` | generated, no hand edits | `GState`, `step`, `out`, `init` at `{W : Nat}` |
| `SilicaMine/Spec/YosysFifoParamLink.lean` | bridge, frozen at G3 | `toRtl`, aliases `gStep`/`gOut`/`gInit`, `gRun`, the theorems |
| `research/tasks/yosys-fifo-param/sketches/Skeleton.lean` | G2 | the frozen theorem signatures, typechecked outside `SilicaMine/` |
| `research/tasks/yosys-fifo-param/audit/vacuity.lean` | G4 | concrete evaluations at `W = 1` and `W = 5`, non-empty memory |
| `research/tasks/yosys-fifo-param/audit/mutants/*.lean` | G4 | 3 mutants (must fail) + reviewer `indep_*` |
| `scripts/crosscheck/yosys-fifo-param.py` | G4 | independent JSON interpreter + law fit + sabotage |

The family and the generated file are checked in: the reviewer can re-run
`--check-family` and `--check` without Yosys installed.

## Frozen emitted model (the target text)

```lean
structure GState (W : Nat) where
  head : BitVec 1
  tail : BitVec 1
  count : BitVec 2
  mem : Fin (fifoDepth 1) → BitVec W

def step {W : Nat} (s : GState W) (rst_n : Bool) (i : FifoInput (BitVec W)) : GState W :=
  let push := i.inValid && decide (s.count.toNat < 2)
  let pop := i.outReady && decide (0 < s.count.toNat)
  { head := if rst_n then
        (if pop then (if s.head = 1 then 0 else s.head + 1) else s.head) else 0
    tail := if rst_n then
        (if push then (if s.tail = 1 then 0 else s.tail + 1) else s.tail) else 0
    count := if rst_n then
        (if push && !pop then s.count + 1
         else if pop && !push then s.count - 1 else s.count) else 0
    mem := if rst_n && push then
        Function.update s.mem ⟨s.tail.toNat % fifoDepth 1, Nat.mod_lt _ (fifoDepth_pos 1)⟩ i.inData
      else s.mem }

def out {W : Nat} (s : GState W) : FifoOutput (BitVec W) :=
  { outValid := decide (0 < s.count.toNat)
    outData := if 0 < s.count.toNat then
        some (if s.head = 1 then s.mem ⟨1, _⟩ else s.mem ⟨0, _⟩) else none
    inReady := decide (s.count.toNat < 2) }

def init (W : Nat) : GState W :=
  { head := 0, tail := 0, count := 0, mem := fun _ => 0 }
```

The link adds `toRtl`, `gRun` and the theorems. The exact statements are in
`contract.json` (`formal.*`). **Diff the emitted text against this block before
starting the proof**: if the emitter's `$lt`/`$eq`/`$reduce_bool` renderings are
only propositionally equal but not definitionally the probe's terms, the
64-case proof will not close without extra lemmas.

## Emitter design (extension of `scripts/yosys_to_lean.py`)

The F1 tool already has a `Family` mode with L1–L7. F3a adds, behind a
`--module fifo` dispatch (the skid path is byte-frozen):

### E1 — Module-keyed name map

`STATE_MAP`/`INPUT_MAP`/`OUTPUT_MAP` are skid-specific; add a `FIFO_MAP`:

```
state  : head_q → head (BitVec 1), tail_q → tail (BitVec 1), count_q → count (BitVec 2),
         mem[k][DATA_W-1:0] → mem k   (array, k = 0..DEPTH-1)
inputs : in_valid → inValid (Bool), in_data → inData (data), out_ready → outReady (Bool)
outputs: out_valid → outValid, out_data → outData, in_ready → inReady
reset  : rst_n (active low), clock: clk
```

Unknown names are a refusal. `clk` is checked for a single clock domain but is
not otherwise interpreted.

### E2 — `$dff` and the array fold (L8/L9)

* `$dff` has `CLK_POLARITY` and `WIDTH` only. Emit one field per word, no reset.
* Recognize the array by the Q netnames `mem[k][DATA_W-1:0]` (regex in the
  contract), all words of the same class `k·W`, same clock, no reset.
* **Fold only if** each word's D cone is the canonical write pattern
  `if push then (if tail = k then inData else mem[k]) else mem[k]`, up to the
  1-bit equivalence `$eq x 0 ≡ $not x`. The rendered per-word D expression is
  compared with the canonical template after normalising that equivalence; a
  mismatch is a refusal (`L9`).
* Emit `mem : Fin (fifoDepth 1) → BitVec W` and the write
  `Function.update s.mem ⟨s.tail.toNat % 2, _⟩ i.inData` under `rst_n && push`.
* `init` assigns all-zero; this is a convention, and the contract's non-claims
  say so. Do **not** pretend the `$dff` has a reset.

### E3 — Multi-bit control and arithmetic (L11)

Control-class nets of width `c > 1` become `BitVec c`; `c = 1` stays `Bool`.
The canonical renderings are frozen in `translation.produced_terms`:

| cell | rendering |
| --- | --- |
| `$add` / `$sub` | `x + k` / `x - k` at `BitVec c` (zero-extended literal, mod `2^c`) |
| `$lt` | `x.toNat < k` (unsigned; Yosys zero-extends A and B to `Y_WIDTH`) |
| `$eq` | bitwise `(a₀ == b₀) && …` (2-bit A against a 2-bit constant) |
| `$reduce_bool` | `decide (0 < x.toNat)` |
| `$and` / `$not` | `&&` / `!` on `Bool` |

A data-class port on any of these is a refusal (L5). The two `$eq` cells on
`{push, pop}` become `push && !pop` and `pop && !push`.

### E4 — The `x` default (L10)

`$pmux$77.A` is `x` at every width. Accept it only because the select set is
`{head_q, $not head_q}` (complementary literals), and emit
`if head = 1 then mem 1 else mem 0` with the dead default dropped. Any other
`x`/`z` is a refusal. The check is syntactic (one select is the `$not` cell of
the other).

### E5 — Family check and regression

* `--check-family research/tasks/yosys-fifo-param/data/manifest.json`: six
  members, six byte-identical templates, refusal of the `W = 0` witness.
* `--check` on `SilicaMine/Spec/Gen/SkidDw1.lean` and the F1 family check must
  still pass unchanged (byte-identical skid output, sha256 `3317238a…`).

## Lemma DAG (leaf-first)

```
B0  decode/aliases        toRtl, gStep/gOut/gInit, gRun, toRtl_head/tail/count/mem   [rfl]
 │
B1  finite control        bitvec1_cases, bitvec2_cases                               [toNat_eq + interval_cases]
 │
B2  STEP (headline)       yosysFifoParam_step                                        [64 cases + simp + Function.update_apply]
 ├── B3a reset            yosysFifoParam_reset                                       [simp]
 ├── B3b init             yosysFifoParam_init                                        [funext; rfl]
 └── B3c out              yosysFifoParam_out                                         [head cases + mem index]
        │
B4  run/trace             yosysFifoParam_run (induction) → yosysFifoParam_trace     [uses rtlFifo_trace]
        │
B5  transfers (optional)  one_step, output, inv, output_stable, data_integrity,
                          bounded_occupancy, step_queue_eq, inStep_eq, outStep_eq    [re-instantiation of RtlSyncFifo]
```

* **B2 is the first lemma** (the probe's `gStep_toRtl`): `obtain hh | hh :=
  bitvec1_cases s.head <;> … <;> cases i.inValid <;> cases i.outReady`, then
  `rw [RtlFifoState.mk.injEq]` and four field goals; `simp` with the case
  hypotheses, the defs, `fifoDepth`, and `Function.update_apply`. The memory
  field closes by congruence because both sides are `Function.update` at the
  same `Fin 2` index with the same payload; no `BitVec.ext` is needed.
* **B3a** must show the hold: `gStep s false i = {head := 0, tail := 0,
  count := 0, mem := s.mem}` (not `gInit`).
* **B4** uses `rtlFifo_trace`, which internally discharges `rtlFifoInv` for the
  trajectory; no invariant is assumed anywhere.
* **B5** is re-instantiation and is optional for the paper claim; keep it if
  the G4 budget allows, because it makes the generated model usable downstream.

Expected cost: the probe proves B1–B4 in ~14 s; B5 is mechanical.

## Workstreams for Stage 3

| # | Work | Gate |
| --- | --- | --- |
| W1 | Emitter E1/E2 (name map + `$dff` + array fold), emit `YosysFifoParam.lean` | `lake env lean` on the emitted file; text diff vs the frozen block |
| W2 | Emitter E3/E4 (multi-bit control, arithmetic, `x` rule) | `--check-family` exits 0 on the fifo manifest and still on the skid manifest |
| W3 | Link B0–B4 | `yosysFifoParam_step/reset/init/out/run/trace` compile, axioms in whitelist |
| W4 | Link B5 (optional) | the transfer theorems compile |
| W5 | Audit: vacuity (W=1, W=5, non-empty mem), 3 mutants, crosscheck, independent mutant | `scripts/audit_runner.py research/tasks/yosys-fifo-param` passes |
| W6 | Integrate: import in `SilicaMine.lean`, `#print axioms` in `scripts/check_axioms.lean`, `verify.sh` | exit 0 |

### Budget and escalation

`max_rounds = 10`, `max_wall_min = 180`. Escalate (`STUCK: <file> <lemma>
<error>`) if the emitted text differs from the frozen block in a way that is
not a definitional equality, or if a mutant is not killed after two attempts
(the mutation may be a non-mutant — see the contract's `non_mutants`).

## Risks and decision points

1. **Array fold (R1).** The main trust point: the two `$dff` words are folded
   into a `Fin 2` function. Mitigations: the fold is a checked rewrite (L9),
   the raw-JSON crosscheck at W = 1, 2, 5, 8, 32 re-interprets the words
   independently, and the probe's `Function.update` proof is the exact
   obligation. If the fold cannot be checked structurally, **refuse** — do not
   fall back to the two-word state, which would change the frozen statement.
2. **Canonical renderings (R2).** The proof is sensitive to the exact emitted
   term (e.g. `x != 0` vs `decide (0 < x.toNat)`). Freeze and diff.
3. **`x` default (R3).** Dropping the `x` arm is only sound under L10; the
   emitter must check complementarity, not assume it.
4. **Multi-bit control (R4).** Mixing `Bool` (c = 1) and `BitVec c` (c > 1)
   is deliberate; keep the boundary at the cell class, not at the net.
5. **Two widths (R5).** Every audit artifact must exercise `W = 1` and `W ≥ 5`;
   a proof that only works at `W = 5` is a bug.
6. **`W = 0` (R6).** The theorems hold at `W = 0`; the fidelity claim does not.
   The refusal witness is checked in.

## Reviewer checklist (Stage 4)

1. `contract.json` lints; the statement in `formal.statement` is the one in the
   link module; `W` is the first explicit binder; no `inv` in the step theorem.
2. `git diff` of `YosysFifoParam.lean` is empty relative to a fresh
   `--width-symbol` run; `YosysFifoParamLink.lean` has no `sorry`/`admit`/
   custom `axiom`; `#print axioms` is within the whitelist.
3. `frozen_hashes` match; the data manifest matches the six JSONs; the
   `W = 0` witness is refused.
4. Vacuity: concrete `W = 1` and `W = 5` evaluations with a non-empty memory,
   including the reset-holds-memory case.
5. Mutants: the three contract mutants fail; the `indep_*` mutant fails; the
   listed non-mutants are not required to fail.
6. Faithfulness: `gStep_reset` holds the memory (no fake reset); the trace
   theorem is only for `gRun` from `gInit`; the read `x` arm is dead under
   L10; `DEPTH` is exactly 2 (Lean `N = 1`).
```

# Blueprint: `opentitan-fifo` — OpenTitan `prim_fifo_sync` → `Protocol.SyncFifo`

- **Task**: `opentitan-fifo` (issue #46)
- **Gate**: G0 passed (REFORMALIZATION, proceed)
- **Contract**: `research/tasks/opentitan-fifo/contract.json`
- **Headline**: `primFifo_one_step`
- **Budget**: 8 rounds / 240 min; the emitter fold is the critical path

---

## 0. The claim in one line

For the **adapted** 49-cell OpenTitan `prim_fifo_sync` netlist at
`Depth = 2, Width = 8, Pass = 0, Secure = 0, NeverClears = 0`,
the generated transition system decoded by `toRtl` is the hand-written
`RtlFifoState (BitVec 8) 1` transition of `Spec/RtlSyncFifo`, under the
reachability invariant `primFifoInv`, and five `Protocol.SyncFifo` theorems
transfer to it.

The claim is **not** about a byte-identical upstream compile and **not** about
new FIFO mathematics.

---

## 1. Artefacts and where they live

| Artefact | Path | State at G0 |
| --- | --- | --- |
| Source pin manifest | `external/opentitan/sources.json` | checked in |
| Patch | `external/opentitan/patches/prim_fifo_sync.patch` | checked in |
| `prim_util_pkg` shim | `external/opentitan/shim/prim_util_pkg.sv` | checked in |
| Fetch / build | `external/opentitan/fetch.sh`, `build.sh` | checked in; reproduces the JSON |
| Reference JSON | `research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json` | checked in, SHA-256 `7be1fd1f…` |
| Generated model | `SilicaMine/Spec/Gen/PrimFifoD2.lean` | **to create** (emitter) |
| Link | `SilicaMine/Spec/YosysPrimFifo.lean` | **to create** |
| Emitter mode | `scripts/yosys_to_lean.py --prim-fifo-d2` | **to create** |
| Vacuity | `research/tasks/opentitan-fifo/audit/vacuity.lean` | **to create** |
| Mutants | `research/tasks/opentitan-fifo/audit/mutants/*.lean` | **to create** (3 + 2 independent at Stage 4) |
| Cross-check | `scripts/crosscheck/opentitan-fifo.py` | **to create** |
| Skeleton | `research/tasks/opentitan-fifo/sketches/Skeleton.lean` | **to create** (outside `SilicaMine/`) |

The Stage-3 Miner must not edit the frozen files in
`contract.json.definitions_frozen` except the two new Lean modules and the
emitter; the existing `Rtl.lean`, `SyncFifo.lean`, `RtlSyncFifo.lean` and the
external patch/shim/JSON are read-only.

---

## 2. Dependency DAG

```
B0  external pin + build reproduction
      │
B1  emitter --prim-fifo-d2  ──────────────┐
      │                                   │
B2  generated PrimFifoD2.lean             │
      │                                   │
B3  link definitions (toRtl, gStep, gOut, gPost, primFifoInv)
      │
B4  arithmetic/decode lemmas
      │
B5  primFifo_one_step  ──►  primFifo_abs_step
      │
B6  reset / warmup / init / out
      │
B7  primFifoInv_post, primFifoInv_step, primFifo_run, primFifo_trace
      │
B8  five transfers + two step-list correspondences
      │
B9  audit: vacuity, 3 mutants, crosscheck, axiom audit
      │
B10 integration: imports, #print axioms, verify.sh, indexes
```

B1 is the only new tooling and the only hard risk.  B4–B8 are the same proof
shape as `YosysFifoParamLink` with a different decode; the probe already
elaborates them.

---

## 3. B0 — pin and reproduction

**Goal**: `external/opentitan/build.sh` exits 0 and reproduces the checked-in
JSON SHA-256.

**Steps**

1. `YOSYS=<oss-cad-suite-2026-12-01>/bin/yosys ./external/opentitan/build.sh`.
   It fetches the pinned closure, applies the patch, reproduces the relative
   layout (`prim_fifo_sync.sv` at the root, the rest under `upstream/`, the
   shim under `shim/`) and checks the SHA-256.
2. Record the Yosys version and the 49-cell census in the Stage-3 log.
3. Confirm the old 0.33 `--check` gates are untouched:
   `python3 scripts/yosys_to_lean.py --check` for the existing images.

**Exit**: JSON SHA-256 `7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6`.

**Refusal**: any hash or cell-count mismatch stops Stage 3; do not edit the
JSON by hand.

---

## 4. B1 — emitter `--prim-fifo-d2`

**Goal**: a deterministic `SilicaMine/Spec/Gen/PrimFifoD2.lean` from the pinned
JSON, with the same "no blackbox, no guess" policy as the existing modes.

### 4.1 Input checks (P1–P2, P9)

- exactly one module `prim_fifo_sync`; exact 49-cell census
  (`$add 5, $adff 3, $and 7, $dff 1, $eq 3, $mul 2, $mux 11, $neg 2, $not 9,
  $or 1, $shift 2, $shiftx 1, $sub 2`);
- exact SHA-256;
- ports/directions/widths exactly as in the contract;
- `err_o` is the constant 0.

### 4.2 State map (P2)

| Field | Netlist evidence |
| --- | --- |
| `wptr : BitVec 2` | `$adff` WIDTH 2, `ARST_VALUE 0`, Q bits `...wptr_wrap_cnt_q` |
| `rptr : BitVec 2` | `$adff` WIDTH 2, `ARST_VALUE 0`, Q bits `...rptr_wrap_cnt_q` |
| `underRst : Bool` | `$adff` WIDTH 1, `ARST_VALUE 1`, Q bit `...under_rst` |
| `mem : Fin 2 → BitVec 8` | `$dff` WIDTH 16, Q bits `...storage`; bits 0..7 = `mem 0`, 8..15 = `mem 1` |

Bit order is LSB-first, as in the existing `DepthImage` mode.

### 4.3 Cones (P3–P8)

- `push = i.inValid && !full && !underRst`;
- `pop = i.outReady && !empty && !underRst`;
- `full = wptr == rptr + 2`, `empty = wptr == rptr`;
- `wptr' = if push then wptr + 1 else wptr`, `rptr' = if pop then rptr + 1 else rptr`,
  `underRst' = false` (reset deasserted);
- `mem' = if push then Function.update mem ⟨wptr.toNat % 2, _⟩ i.inData else mem`;
- `out = { outValid := !empty && !underRst,
          outData := if !empty && !underRst then some (mem ⟨rptr.toNat % 2, _⟩) else none,
          inReady := !full && !underRst }`.

The write fold is checked by evaluating the 16-bit `$dff` D cone with
`push = false` and with `push = true` and each `wptr % 2 = 0, 1`; the read fold
by evaluating the `rdata_o` cone with `rptr % 2 = 0, 1` and `empty = true`/
`false`.  The `$mul`/`$shift`/`$shiftx`/`$neg`/`$or`/`$and` cells are allowed
**only** inside these cones; any such cell on a control path is a refusal.

### 4.4 Output

Deterministic header (source path, JSON SHA-256, Yosys version, pipeline, cell
census), then:

```lean
namespace SilicaMine.Spec.Gen.PrimFifoD2

structure GState where
  wptr : BitVec 2
  rptr : BitVec 2
  underRst : Bool
  mem : Fin 2 → BitVec 8

def step (s : GState) (rst_n : Bool) (i : FifoInput (BitVec 8)) : GState
def out (s : GState) : FifoOutput (BitVec 8)
def init : GState
```

`init` is the raw ARST state (`wptr = rptr = 0`, `underRst = true`,
`mem = fun _ => 0`); the link defines `gPost` for the post-warm-up state.

**Exit**: `lake env lean SilicaMine/Spec/Gen/PrimFifoD2.lean` exits 0;
`--check` is byte-identical on a rerun.

**Fallback / kill**: if the write/read fold cannot be checked within the
budget, stop and report.  Do **not** hand-write the storage model or drop the
address cones without a check; that would turn the claim into "our own model".
Do not extend the accepted-cell set beyond what the cones need.

---

## 5. B2 — generated module and metadata

1. Emit and typecheck `PrimFifoD2.lean`.
2. Record the JSON SHA-256, the cell census and the generated-module SHA-256 in
   the contract's `definitions_frozen` (replace the "to be created" entries).
3. Add a `--check` fixture: rerun the emitter into a temp file and require an
   empty diff.

---

## 6. B3 — link definitions

File `SilicaMine/Spec/YosysPrimFifo.lean`, namespace `SilicaMine.Spec`:

```lean
abbrev gStep (s : GState) (rst_n : Bool) (i : FifoInput (BitVec 8)) : GState :=
  Gen.PrimFifoD2.step s rst_n i
abbrev gOut (s : GState) : FifoOutput (BitVec 8) := Gen.PrimFifoD2.out s
abbrev gInit : GState := Gen.PrimFifoD2.init

def gPost : GState := { wptr := 0, rptr := 0, underRst := false, mem := fun _ => 0 }

def toRtl (s : GState) : RtlFifoState (BitVec 8) 1 where
  head := s.rptr.toNat % 2
  tail := s.wptr.toNat % 2
  count := if s.wptr = s.rptr then 0
           else if s.wptr = s.rptr + 2 then 2
           else 1
  mem := s.mem

def primFifoInv (s : GState) : Prop :=
  s.underRst = false ∧
  (s.wptr = s.rptr ∨ s.wptr = s.rptr + 1 ∨ s.wptr = s.rptr + 2)
```

`gRun` starts at `gPost`:

```lean
def gRun (inp : Nat → FifoInput (BitVec 8)) : Nat → GState
  | 0 => gPost
  | t + 1 => gStep (gRun inp t) true (inp t)
```

---

## 7. B4 — arithmetic and decode lemmas

| Lemma | Statement | Proof hint |
| --- | --- | --- |
| `Inv_toRtlInv` | `primFifoInv s → rtlFifoInv 1 (toRtl s)` | case split the three disjuncts; `Nat.mod_mod`, `Nat.add_mod`, `omega`; `head/tail < 2` by `Nat.mod_lt` |
| `count_eq_zero` | `s.wptr = s.rptr → toRtl s |>.count = 0` | `simp [toRtl]` |
| `count_eq_two` | `s.wptr = s.rptr + 2 → count = 2` | `simp [toRtl]`; `bv_omega` for the negated branches |
| `count_eq_one` | valid and neither → `count = 1` | `simp [toRtl]` |
| `full_iff` | `full s = true ↔ s.wptr = s.rptr + 2` | `simp [full]` |
| `empty_iff` | `empty s = true ↔ s.wptr = s.rptr` | `simp [empty]` |
| `ptr_add_one_toNat` | `(p + 1 : BitVec 2).toNat = (p.toNat + 1) % 4` | `BitVec.toNat_add`, `omega` |
| `ptr_mod_two` | `(p + 2 : BitVec 2).toNat % 2 = p.toNat % 2` | `Nat.add_mod`, `Nat.mod_mod` |

The probe uses `fin_cases` on the 4×4 pointers instead of these lemmas for the
step proof; the lemmas are useful for the output and invariant proofs.  Either
route is acceptable if the headline stays `simp`-closed.

---

## 8. B5 — the headline

```lean
theorem primFifo_one_step (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) :
    toRtl (gStep s true i) = rtlFifoStep 1 (toRtl s) i := by
  obtain ⟨hw, hr, hu, hm⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  obtain ⟨hunder, hcase⟩ := h
  obtain ⟨vw⟩ := hw
  obtain ⟨vr⟩ := hr
  fin_cases vw <;> fin_cases vr <;>
    simp_all [gStep, toRtl, primFifoInv, count, full, empty, rtlFifoStep,
      rtlFifoPush, rtlFifoPop, rtlFifoWrap, fifoDepth] <;>
    cases iv <;> cases ory <;> simp_all <;> rfl
```

This is the probe's proof.  The `hcase` disjunction eliminates the invalid
pointer pair; the payload is the same `id` leaf on both sides; the memory
field closes by congruence.  If the emitted names differ, adapt the `simp`
set, **not** the theorem statement.

Then:

```lean
theorem primFifo_abs_step ... :
    rtlFifoAbs 1 (toRtl (gStep s true i)) =
      fifoStep 1 (rtlFifoAbs 1 (toRtl s)) i := by
  rw [primFifo_one_step s i h]
  exact rtlFifo_one_step 1 (toRtl s) i (Inv_toRtlInv s h)
```

**Exit**: `#print axioms primFifo_one_step` ⊆
`[propext, Classical.choice, Quot.sound]`; no `sorry`/`admit`; no `decide` on
the full state.

---

## 9. B6 — reset, warm-up, init, output

| Theorem | Shape | Proof |
| --- | --- | --- |
| `primFifo_reset` | `gStep s false i = {wptr := 0, rptr := 0, underRst := true, mem := s.mem}` | `rfl` (the generated step's reset branch) |
| `primFifo_warmup` | `gStep {wptr := 0, rptr := 0, underRst := true, mem := m} true i = {wptr := 0, rptr := 0, underRst := false, mem := m}` | `simp [gStep, full, empty]` |
| `primFifo_init` | `toRtl gPost = rtlFifoInit 1` | `rfl` (the `mem` convention is `default = 0` for `BitVec 8`) |
| `primFifo_out` | `primFifoInv s → gOut s = rtlFifoOut 1 (toRtl s) i` | 4×4 pointer cases; `simp [gOut, toRtl, rtlFifoOut, fifoDepth]` |

`primFifo_out` is the only output theorem; `full_o`/`depth_o`/`err_o` are not
exposed by `FifoOutput`.  `OutputZeroIfEmpty` is checked at the emitter (P6),
not by a theorem.

---

## 10. B7 — invariant preservation, run, trace

```lean
theorem primFifoInv_post : primFifoInv gPost
theorem primFifoInv_step (s : GState) (i : FifoInput (BitVec 8))
    (h : primFifoInv s) : primFifoInv (gStep s true i)
theorem primFifo_inv (inp) (t) : rtlFifoInv 1 (toRtl (gRun inp t))
theorem primFifo_run (inp) (t) : toRtl (gRun inp t) = rtlFifoRun 1 inp t
theorem primFifo_trace (inp) (t) :
    rtlFifoAbs 1 (toRtl (gRun inp t)) = (fifoCircuit 1 (BitVec 8)).run inp t
```

`primFifoInv_step` is the same 4×4 pointer / input case split as the headline;
the three disjuncts shift by `+1` on push/pop.  `primFifo_run` is induction
using `primFifo_one_step`; `primFifo_trace` rewrites with `primFifo_run` and
uses `rtlFifo_trace`.

The trace starts at `gPost`, not at the raw ARST state.  `primFifo_warmup`
covers the first `under_rst` cycle; no trace equality is claimed for it.

---

## 11. B8 — transfers

Mirror `YosysFifoParamLink`:

| Theorem | Proof |
| --- | --- |
| `primFifo_inv` | `primFifo_run` + `rtlFifo_inv_holds` |
| `primFifo_output` | `primFifo_out` + `primFifo_run` + `rtlFifo_obs_eq` |
| `primFifo_inStep_eq` | `rtlFifoInStep_eq` |
| `primFifo_outStep_eq` | `rtlFifoOutStep_eq` |
| `primFifo_step_queue_eq` | `primFifo_one_step` + `rtlFifo_step_queue_eq` |
| `primFifo_output_stable` | `rtlFifoStep_output_stable` + the output equalities |
| `primFifo_data_integrity` | `primFifo_run` + `rtlFifo_data_integrity` |
| `primFifo_bounded_occupancy` | `primFifo_run` + `rtlFifo_bounded_occupancy` |

The proof of `primFifo_output_stable` needs the rewritten output at `t+1`
(the probe shows the pattern: rewrite `gOut` at `gStep`, then
`primFifo_one_step`).  Do not assume `primFifoInv` at `t+1` separately; use
`primFifoInv_step`.

**Exit**: all eight compile, no `sorry`, axioms within the whitelist.

---

## 12. B9 — audit

### 12.1 Vacuity (`audit/vacuity.lean`)

- empty and full states from the contract;
- a non-trivial full-state push+pop;
- a wrapping state `wptr = 0, rptr = 3`;
- the two non-invariant witnesses (underRst = true; `wptr = rptr + 3`).

The file must compile with `lake env lean` and instantiate the headline at
these states, not merely restate `primFifoInv`.

### 12.2 Mutants (3 + 2 independent at Stage 4)

| File | Mutation | Killed by |
| --- | --- | --- |
| `mut_pass.lean` | `Pass = 1` output (empty + inValid → valid/data) | `primFifo_out` / `primFifo_abs_step` |
| `mut_full.lean` | `full := wptr == rptr` | `primFifo_one_step` / `primFifo_out` |
| `mut_wrap.lean` | `wptr' = wptr` on push | `primFifo_one_step` |

Each mutant is a copy of the generated/link file with the mutation, and must
**fail** `lake env lean`.  Do **not** add an `OutputZeroIfEmpty` mutant: it is
unobservable in `FifoOutput` and would survive (see G0 §7.4).  The Stage-4
reviewer adds two `indep_*.lean` mutants from the contract alone; suggested
targets are `full := wptr == rptr + 1` and `count := (wptr - rptr) mod 4`.

### 12.3 Cross-check (`scripts/crosscheck/opentitan-fifo.py`)

Exact Python: 12 reachable pointer pairs × 4 input bit pairs, two 8-bit memory
words as lists, compare the netlist pointer/storage update with `fifoStep 1`
on the decoded queue; check the vacuity states and the two counterexamples.
No Lean import; report `pass/checks/failures` JSON.

### 12.4 Axioms

`#print axioms` for the headline, trace, and the five transfers; whitelist
`[propext, Classical.choice, Quot.sound]`.  No `native_decide`,
`Lean.ofReduceBool`, `sorryAx`, or custom `axiom`.

---

## 13. B10 — integration

1. Add `import SilicaMine.Spec.YosysPrimFifo` to `SilicaMine.lean`.
2. Add `#print axioms` lines for `primFifo_one_step`, `primFifo_trace`,
   `primFifo_data_integrity` to `scripts/check_axioms.lean`.
3. Run `bash scripts/verify.sh`; it must exit 0.
4. Refresh the indexes:
   `python3 scripts/lemma_index.py build`, `python3 scripts/mine_map.py render`.
5. Add a `claims.jsonl` entry only if the contract claims a new headline; the
   abstract FIFO is already registered.
6. Commit/push the branch and open the PR with the G0/contract/blueprint and
   the audit results.

---

## 14. Proof-order checklist

- [ ] B0 JSON reproduced (`7be1fd1f…`)
- [ ] B1 emitter `--prim-fifo-d2` with P1–P9 and `--check`
- [ ] B2 generated module typechecks; hash recorded
- [ ] B3 link definitions + `gPost`/`gRun`
- [ ] B4 `Inv_toRtlInv` + decode lemmas
- [ ] B5 `primFifo_one_step` + `primFifo_abs_step`
- [ ] B6 reset/warmup/init/out
- [ ] B7 inv/run/trace
- [ ] B8 five transfers + two step lists
- [ ] B9 vacuity + 3 mutants + crosscheck + axioms
- [ ] B10 `verify.sh` + indexes + PR

---

## 15. Failure modes and stop rules

| Symptom | Action |
| --- | --- |
| `build.sh` hash mismatch | Stop; the pin/layout changed.  Do not edit the JSON. |
| Emitter cannot fold the `$mul`/`$shiftx` write/read cones | Stop and report; do not hand-write storage.  The task may need a narrower claim or a different block. |
| `primFifo_one_step` needs `decide` or a 2^21 table | Stop; the decode/invariant is wrong.  The probe's 48-case table is the intended shape. |
| The invariant eliminates all but the init state | Stop; the vacuity check failed. |
| `primFifo_out` requires `OutputZeroIfEmpty` | Stop; the interface hides it.  Keep the emitter check, not a theorem. |
| A mutant survives | Fix the mutation (it must be observable) or record it as a non-mutant; do not count it. |

**Budget**: 8 rounds / 240 min.  The emitter extension is expected to take the
largest share; the Lean proof is ~2 min per `lake env lean` invocation with
Mathlib imported, so batch the edits.

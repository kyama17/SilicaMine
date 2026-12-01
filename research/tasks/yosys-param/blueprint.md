# Blueprint: `yosys-param` (F1 — width-symbolic emitter)

## Goal

Lift the `yosys-translator` link from `DATA_W = 1` to a symbolic width: read a
*checked-in family* of Yosys 0.33 JSON netlists (`DATA_W ∈ {1,2,3,5,8,32}`),
fit a width law over the family, emit **one** Lean module at
`{W : Nat}`, and prove *in the kernel*, for every `W`, every state and every
input, that the emitted transition equals the independently hand-written
`RtlSkidStep` / `rtlSkidInit` / `rtlSkidOut`, then transport the trace theorem.

The contribution is the **width-uniform validated link** plus a **checked,
refusable width law**; it is not a parametric translator for arbitrary
SystemVerilog (that is F2) and not a proof about Yosys.

## Non-goal

No new parser, no SystemVerilog semantics, no `bv_decide`/`native_decide`, no
`decide` at any fixed width, no `Rtl` structure equality via `funext`, no
`sync_fifo` (F3), no synthesis or timing claim, no claim for operations inside
a payload word.

## Artifacts

| Path | Kind | Contents |
| --- | --- | --- |
| `research/tasks/yosys-param/data/manifest.json` | input, frozen | family paths + sha256 + pipeline + the `W = 0` refusal witness |
| `research/tasks/yosys-param/data/skid_w{2,3,5,8,32}.json` | input, frozen | family members (the `W = 1` member is the frozen `yosys-translator` JSON) |
| `research/tasks/yosys-param/data/skid_w0_refused.json` | input, frozen | negative test: the law must not fit at `DATA_W = 0` |
| `research/tasks/yosys-param/probe/width_law.py` | evidence (G0) | law fit + census + cross-width template comparison + `W = 0` refusal; not the frozen tool |
| `scripts/yosys_to_lean.py` | tool, frozen at G3 | monomorphic mode (unchanged) + `--width-symbol` / `--check-family` |
| `SilicaMine/Spec/YosysSkidParam.lean` | generated, no hand edits | `step`, `out`, `init` at `{W : Nat}` |
| `SilicaMine/Spec/YosysSkidParamLink.lean` | bridge, frozen at G3 | aliases, `genParamRun`, the theorems |
| `research/tasks/yosys-param/audit/vacuity.lean` | audit | concrete evaluations at `W = 1` and `W = 5` |
| `research/tasks/yosys-param/audit/mutants/*.lean` | audit | 3 mutants (must fail) |
| `scripts/crosscheck/yosys-param.py` | audit | independent interpreter + law fit + sabotage |

Both the family and the generated file are checked in: the reviewer can re-run
`--check-family` and `--check` without yosys installed.

## Emitter design (`scripts/yosys_to_lean.py`)

### 1. Load and fit (tool level, not a Lean theorem)

```text
manifest := json(manifest.json)                       # paths + sha256 + pipeline
members  := { f -> json(manifest.members[f].path) }   # sha256 checked first
F        := sorted(members)                           # {1,2,3,5,8,32}
W        := "DATA_W"                                  # the frozen parameter name
```

1. **L1** — same cell-name set, same `$type` per name, same connection-port
   names per cell, same parameter-key set per cell, and
   `parameter_default_values["DATA_W"] == f` for each member.
2. **L2 (fit)** — for every word source (input port, `$adff.Q`, cell `Y`) and
   every width parameter (`WIDTH`, `A_WIDTH`, `B_WIDTH`, `Y_WIDTH`,
   `S_WIDTH`):
   * control class ⇔ all lengths equal one constant `c`;
   * data class ⇔ all lengths equal `k·f` for one `k`, `1 ≤ k ≤ 16`;
   * both ⇒ refuse `ambiguous`; neither ⇒ refuse `no fit`.
   `F` must contain ≥ 2 distinct widths (else refuse: the law is not
   identifiable — this is why the family, not one JSON, is the input).
3. **L3** — recompute every connection length as the product of its cell's
   width parameters and require equality with the observed length.
4. **L4** — for every data-class connection, split into `k` blocks of `W` bits
   and require each block to be exactly the bit list of a word source, in its
   own order. Anything else ⇒ refuse (`bit-level assembly on the payload`).
5. **L5** — no comparator/arithmetic/logic/shift cell may have a data-class
   port. This is the issue's falsifier as a refusal rule.
6. **L6/L7** — a data-class constant word and a data-class `ARST_VALUE` must be
   all-zero.
7. `DATA_W = 0` fails L2 on the checked-in witness (`payload length 2 ≠ k·0`).

### 2. Classify and emit

Per net the class decides the Lean type and the emission rule:

| class | Lean | rule |
| --- | --- | --- |
| control (`c`) | `Bool` (bit-level) | the monomorphic rules of `yosys-translator` verbatim (`$eq` = conjunction of bit equalities, `$logic_not` = `!(a‖b)`, `$mux` on a `Bool` select) |
| data `k = 1` | `BitVec W` | whole-word `$mux`: `if S then B else A` |
| data `k = 3` | three `BitVec W` arms | `$pmux$19.B` sliced at emission time; `Y = if S[0] then b0 else if S[1] then b1 else if S[2] then b2 else A`, `S[0]` highest |

Producers are memoised per `(cell, chunk)`; a chunk reached from its own cone is
a combinational cycle ⇒ refuse. `ARST_POLARITY` is applied per register;
`ARST_VALUE` is emitted as `BitVec.ofNat W 0` for a data register and as
`true`/`false` for a control register.

### 3. Family cross-check (`--check-family`)

Render the symbolic template **from each member independently** and require the
six texts to be byte-identical, then require a refusal on
`data/skid_w0_refused.json`. The probe (`probe/width_law.py`, checked in) did
this with a 1837-character
template identical at all six widths; this is the machine-checkable form of
"each family member is the bit-slice product of the others".

### 4. Regression (`--check`)

The monomorphic mode must stay byte-identical: `--check` on
`SilicaMine/Spec/Gen/SkidDw1.lean` (sha256 `3317238a…`) exits 0. If the width
mode forces a change to the `DATA_W = 1` emission, the "one emitter" claim is
false and the contract must be amended openly (G0 §7, new falsifier).

## Generated file shape (pinned)

```lean
-- Generated by scripts/yosys_to_lean.py --width-symbol from the family in
-- research/tasks/yosys-param/data/manifest.json (DATA_W in {1,2,3,5,8,32}).
-- DO NOT EDIT.
namespace SilicaMine.Spec.YosysSkidParam

def step {W : Nat} (s : RtlSkidState (BitVec W)) (rst_n : Bool)
    (i : SkidInput (BitVec W)) : RtlSkidState (BitVec W) :=
  { mainValid := (if rst_n then (…) else false)
    mainData  := (if rst_n then (…) else BitVec.ofNat W 0)
    skidValid := (if rst_n then (…) else false)
    skidData  := (if rst_n then (…) else BitVec.ofNat W 0) }

def out {W : Nat} (s : RtlSkidState (BitVec W)) : SkidOutput (BitVec W) :=
  { outValid := s.mainValid
    outData := if s.mainValid then some (s.mainData) else none
    inReady := (!s.skidValid) }

def init (W : Nat) : RtlSkidState (BitVec W) :=
  { mainValid := false, mainData := BitVec.ofNat W 0,
    skidValid := false, skidData := BitVec.ofNat W 0 }

end SilicaMine.Spec.YosysSkidParam
```

The body is `Gen/SkidDw1.lean` with `BitVec 1 → BitVec W` and the two payload
`0`s → `BitVec.ofNat W 0`. `W` is **implicit** in the defs (inferred from `s`)
and **explicit and first** in every theorem.

## Bridge (`SilicaMine/Spec/YosysSkidParamLink.lean`)

```lean
namespace SilicaMine.Spec
abbrev genStepParam := YosysSkidParam.step
abbrev genOutParam  := YosysSkidParam.out
abbrev genInitParam := YosysSkidParam.init

def genParamRun {W : Nat} (inp : Nat → SkidInput (BitVec W)) : Nat → RtlSkidState (BitVec W)
  | 0 => genInitParam W
  | t + 1 => genStepParam (genParamRun inp t) true (inp t)
```

No `DecidableEq` instance is needed anywhere (nothing is decided).

## Lemma DAG

- **L0 `law_fit`** (tool level): `--check-family` exits 0 — six members, one
  template, one refusal; `--check` on `SkidDw1.lean` exits 0.
- **L1 `gen_defs`** (G2): the generated file elaborates with
  `set_option autoImplicit false`; `#check` at `W := 0` elaborates.
- **L2 `T1 yosysSkidParam_step`** (G3, the headline):
  ```lean
  theorem yosysSkidParam_step (W : Nat) (s : RtlSkidState (BitVec W))
      (i : SkidInput (BitVec W)) :
      genStepParam s true i = rtlSkidStep s i := by
    obtain ⟨mv, md, sv, sd⟩ := s
    obtain ⟨iv, id, ory⟩ := i
    cases mv <;> cases sv <;> cases iv <;> cases ory <;>
      simp [genStepParam, rtlSkidStep]
  ```
  16 control cases; in each, both sides have the same atomic `BitVec W` leaf
  (`md`, `sd`, `id`, `true`, `false`), so `simp` closes each by `rfl`.
- **L2' `T2 yosysSkidParam_reset`**: `genStepParam s false i = genInitParam W`
  (same 16 cases, reads every `ARST_VALUE`).
- **L2'' `T3 yosysSkidParam_init`**: `genInitParam W = rtlSkidInit (α := BitVec W)`
  by `simp only [genInitParam, rtlSkidInit]; rfl`.
- **L2''' `T4 yosysSkidParam_out`**: `genOutParam s = rtlSkidOut s`;
  `cases mv <;> cases sv <;> simp`.
- **L3 `yosysSkidParam_run`**: induction on `t` using `T1`/`T3`.
- **L4 `yosysSkidParam_trace`** (headline of the report):
  `rw [yosysSkidParam_run]; exact rtlSkid_trace inp t`.
- **L5 transfers**: `yosysSkidParam_one_step`, `_output`, `_inv`,
  `_output_stable`, `_data_integrity`, `_bounded_occupancy` — one-liners
  rewriting the run equality into `rtlSkid_*`.
- **L6 audit** (G4): vacuity at `W = 1, 5`; 3 mutants killed; 1 independent
  mutant; crosscheck; axioms.
- **L7 wiring** (G5): import in `SilicaMine.lean`, `#print axioms` in
  `scripts/check_axioms.lean`, `verify.sh`, index refresh.

**Data congruence is not a lemma**, and that is the point: by L4/L5 the payload
is never inspected, so there is nothing to prove about `BitVec` equality beyond
the syntactic identity of the leaf. If a data-class `$eq` were ever admitted
(F5), this step would become a real lemma (`BitVec.ext` + per-bit reasoning),
which is exactly why L5 refuses it.

## Measured cost (probe, `/tmp/opencode/ProbeParamF1b.lean`)

| theorem | wall | axioms |
| --- | --- | --- |
| `step`, `reset`, `init`, `out`, `run`, `trace` together | 1.9 s | `[propext, Quot.sound]` / `[propext]` / `[]` / `[propext]` / `[propext, Quot.sound]` / `[propext, Quot.sound]` |

No heartbeat bump is needed. If the kernel slows down, first try
`simp only [...]`; **do not** switch to `decide`, `native_decide` or
`bv_decide`.

## Vacuity (`audit/vacuity.lean`)

Concrete evaluations of the **generated** model at two widths (probe-verified):

| width | fact |
| --- | --- |
| 5 | `genStepParam {true,5,false,0} true {true,31,false} = {true,5,true,31}` (accept under backpressure at 2'b10) |
| 5 | `genStepParam {true,5,true,31} false {false,0,true} = genInitParam 5` |
| 5 | `genOutParam {true,19,false,0} = {outValid=true, outData=some 19, inReady=true}` |
| 5 | `genParamRun inp5 1 = {true,3,false,0}`, `genParamRun inp5 2 = {true,21,false,0}`, `genOutParam (… 2) = {true, some 21, true}` on the stream 3 / 21 / drain |
| 1 | the analogue of the first and the last row, so the file is not an artefact of `W = 5` |

## Mutants (`audit/mutants/`)

Each file defines a `badStep` variant of the *emitted* term and asserts the
corresponding `yosysSkidParam_*` equality; it must **fail** to elaborate. The
witnesses below are verified in the probe at `W = 5` (and the first also at
`W = 1`).

| File | Mutation | Witness |
| --- | --- | --- |
| `mutant_pmux_3w_law.lean` | `$procmux$19.B` (`3*W`) read as one `W` word: only the `2'b11` arm survives, the `2'b10`/`00` arms collapse to `A = skid_data_q` | `{true,5,false,0}`, `{iv=true, id=21, or=true}`: correct `mainData = 21`, mutant `0` |
| `mutant_data_mux_select.lean` | the data `$mux $procmux$23` ignores its select (`B` only) | `{true,5,false,0}`, `{iv=false, id=21, or=true}`: correct `5`, mutant `21` |
| `mutant_reset_polarity_w.lean` | `$adff` reset polarity flipped at symbolic width | `{true,5,false,0}`, quiet input, `rst_n = true`: correct `mainValid = true`, mutant `false` |

Documented non-mutants: `$pmux` priority reversal (one-hot selects),
`mainData ↔ skidData` wholesale swap (coarser duplicate of mutant 2), dropping
`ARST_VALUE` (all reset bits are zero).

## Independent mutant (Stage 4)

Written from the contract only, e.g. `$logic_not` as `$not` of the low bit, or
`$eq` as a single-bit comparison. It must be killed at a `W ≥ 5` witness.

## Cross-check (`scripts/crosscheck/yosys-param.py`)

Standard library only:

1. re-implement L1–L7 and the six cell rules from `contract.json` (not from the
   emitter);
2. fit the law over the family and compare the fitted classes with
   `translation.connection_width_census` (27 `W`, 1 `3*W`, 63/17/5 control);
3. interpret each family JSON and compare with a from-scratch Python
   transcription of `rtl/skid_buffer.sv` at that width: exhaustive at
   `W = 1,2,3`; seeded sampling at `W = 5,8,32` (200k pairs), `rst_n` true and
   false;
4. re-emit the template from each member and require identical text;
5. require the refusal of `skid_w0_refused.json`;
6. sabotage runs that must fail: `3*W → W`, `$logic_not → $not` of the low
   bit, and accepting the `W = 0` file;
7. print `{"task_id": "yosys-param", "checks": N, "failures": [], "pass": true}`.

## Risks and mitigations

| Risk | Mitigation |
| --- | --- |
| width law fitted from one width (unidentifiable) | fit over a 6-member family; refuse when both constant and `k*W` fit |
| a width-dependent helper cell appears at large `W` | `W = 32` member + L5 refusal; template text compared across all six |
| emitter silently reads bits inside a word | L4 whole-word rule + `$pmux$19.B` slicing + the `3*W → W` mutant |
| monomorphic regression | `--check` on `Gen/SkidDw1.lean` is a gate; new falsifier in G0 §7 |
| `W = 0` ambiguity | `W = 0` fails the law (payload is 2 bits) and is a checked-in refusal witness |
| proof degenerates into per-width `decide` | the proof has no width binder in the tactic script and no `decide`; audited by grep in G4 |
| `pmux` priority unobservable | documented non-mutant, not listed |
| scope creep into `sync_fifo` | explicit non-claim; F3 |

## Acceptance checklist (G5)

- `bash scripts/verify.sh` exits 0; no `sorry`/`admit`/custom axiom in the new
  modules.
- `#print axioms` for `_step`, `_reset`, `_init`, `_out`, `_run`, `_trace`
  within `[propext, Classical.choice, Quot.sound]` (expected exactly as in the
  contract's `expected_axioms`).
- `python3 scripts/yosys_to_lean.py --check-family …` exits 0 and
  `--check` on `Gen/SkidDw1.lean` is still byte-identical.
- `python3 scripts/audit_runner.py research/tasks/yosys-param` passes: vacuity
  at two widths, 3/3 mutants, 1/1 independent mutant, crosscheck.
- `python3 scripts/lemma_index.py build && python3 scripts/mine_map.py render`.
- `research/logs/proof_log.jsonl` and `research/memory/lemma_index.json`
  updated.

## Honest scope

The kernel proves one equality schema, instantiated at every `W : Nat`, for the
*emitted template*. The template is a checked function of a six-member Yosys
family, and the law that justifies it is fitted, refused on violation, and
cross-checked. What is not proved is that Yosys' elaboration is width-uniform
for `W` outside the family: that is a hypothesis on the trusted tool, stated in
the non-claims, and it is the only place where the parametric claim is weaker
than a parametric theorem about SystemVerilog.

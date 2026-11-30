# G0 novelty check: `yosys-translator` — SV → Yosys JSON → Lean `Rtl` (M3.5)

- **Task id**: `yosys-translator` (issue [#23](https://github.com/kyama17/SilicaMine/issues/23))
- **Date**: 2026-11-30
- **Scope**: `docs/rtl_link_plan.md` §3, §8.3, §8.6; Stage-1 comment
  [issuecomment-7266419525](https://github.com/kyama17/SilicaMine/issues/23#issuecomment-7266419525)
- **Read**: `SilicaMine/Spec/Rtl.lean`, `Spec/RtlSkid.lean`, `Spec/RtlSyncFifo.lean`,
  `Protocol/SkidBuffer.lean`, `rtl/skid_buffer.sv`, `rtl/sync_fifo.sv`,
  `research/tasks/rtl-skid-link/{G0_novelty.md,contract.json,blueprint.md}`
- **Probe**: `/tmp/opencode/g0/ProbeYosys.lean` (not committed), `lake env lean` 2 s

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION + artifact** (engineering): per-instance translation validation, not a new RTL semantics |
| Duplicate? | **No.** SV→Lean models exist (Rtl2lean), Yosys-JSON→circuit exists (hardcaml_of_verilog), Lean↔Yosys equivalence exists (obend). None links a *generated* model to an *independently proved abstract protocol model* and transports its theorems. |
| Proceed to Stage 3? | **Yes**, re-scoped to the link + a `decide`-only kernel-checked equality at `DATA_W = 1` |
| Load-bearing theorem | `yosysSkid_step`: the JSON-derived transition equals the hand model at `BitVec 1` |
| End-to-end theorem | `yosysSkid_trace`: the JSON-derived trajectory abstracts to `Protocol.SkidBuffer` for every cycle and input stream |
| What it buys | the hand transcription of `rtl/skid_buffer.sv` is replaced by Yosys + a 32-cell JSON + a 6-cell emitter + a 4-name map, and the *instance-specific* equality is machine-checked in the kernel |

The translator itself is **not** the novelty: Rtl2lean already translates
SystemVerilog to executable Lean 4 models, and hardcaml_of_verilog already
consumes Yosys JSON. The remaining gap is (i) the link from the generated
model to the *pre-existing, independently written* abstract model, with its
theorems transported, and (ii) doing the per-instance check without an external
solver or a `bv_decide`/`native_decide` trust axiom.

## 2. Query log (2026-11-30)

```
python3 scripts/mine_map.py check "SystemVerilog to Lean RTL translator Yosys JSON" --external
Verdict: SIMILAR_EXISTS (exit 12)
```

The local registry hits are `spec_rtl_skid`, `spec_rtl_sync_fifo`, `spec_rtl_template`,
`spec_rtl_cost`, `spec_rtl_correspondence` — i.e. **this repo's own hand-written
models**, which are exactly what the translator is meant to validate/replace.
No external duplicate. Live sources queried below.

| Source | Query | Result |
| --- | --- | --- |
| arXiv API | `id_list=2607.16855,2607.27259,2607.23715,2404.18756` | all four resolve (titles below) |
| Crossref | `10.1145/3437992.3439916`, `10.1007/BFb0054170` | Lutsig CPP 2021; Pnueli–Siegel–Singerman TACAS 1998 |
| GitHub API | `repos/janestreet/hardcaml_of_verilog`, `repos/Verilean/sparkle`, `repos/emberian/obend` | repos and paths exist (details below) |
| GitHub code search | `RTLIL language:Lean` | **0** |
| GitHub code search | `write_json language:Lean` | **4**, all false positives (JSON/tactic text, not Yosys) |
| GitHub code search | `yosys language:Lean` | **34**; closest is `emberian/obend` `Hardware/YosysLec.lean` (see corrections) |

## 3. Prior art (API-checked)

| Work | Id / venue | Gives | Does not give |
| --- | --- | --- | --- |
| **Rtl2lean** | [arXiv:2607.16855](https://arxiv.org/abs/2607.16855) (2026-07-18) | SV → executable Lean 4 model; 4-layer theorem framework (combinational, sequential update, single cycle, reachability/invariants); LLM lemma loop with kernel checking | the generated model is proved *about itself*; no independently written abstract protocol model, no property transfer; much larger language, not a per-instance `decide` check |
| **Lutsig** | [10.1145/3437992.3439916](https://doi.org/10.1145/3437992.3439916), CPP 2021 | verified Verilog → circuit compiler in Coq | Coq, rule-based source HDL, no Yosys JSON, no Lean, no abstract model |
| **hardcaml_of_verilog** | [janestreet/hardcaml_of_verilog](https://github.com/janestreet/hardcaml_of_verilog), MIT | reads a Yosys JSON netlist and reconstructs it in Hardcaml; unsupported primitives become blackboxes | OCaml, no proofs, no Lean `Rtl`, no abstract model |
| **K-CIRCT** | [arXiv:2404.18756](https://arxiv.org/abs/2404.18756) | layered, composable, executable semantics for CIRCT IRs | IR-level; no SystemVerilog→Yosys path, no Lean, no protocol link |
| **obend** (`YosysLec`) | [emberian/obend](https://github.com/emberian/obend/blob/main/lean/Obend/Hardware/YosysLec.lean) | Lean model ↔ **emitted** SV equivalence via Yosys `write_smt2` + z3; `lecScript_holds_iff` characterises unsat as agreement | design-side (Lean→SV); trusts Yosys `write_smt2` and z3; step/output equality only; no Yosys JSON, no abstract protocol model |
| **Sparkle** | [Verilean/sparkle](https://github.com/Verilean/sparkle), `Tools/SVParser` (`AST.lean`, `Parser.lean`, …) | Lean 4 SV parser and `verilog!` macro for designs | design-side parser; not a Yosys-JSON consumer; no equality to a separately written model |
| **Translation validation** | [10.1007/BFb0054170](https://doi.org/10.1007/BFb0054170), TACAS 1998 | the framework: validate each translation with a solver | no Lean implementation, no abstract model, solver result trusted |
| **Yosys `write_json`** | Yosys 0.33 | bit-level cells, connections, DFF reset data | a Lean semantics; the user writes it |

**Gap**: the generated model is composed with an abstract model that was proved
independently (`Protocol.SkidBuffer`, 11 theorems), and the composition is a
kernel-checked equality of two face-value Lean models. That is the claim; the
translation tool is the enabling artifact.

## 4. Frozen design decisions (the reviewer's attack surface)

### D1 — Data width: **`DATA_W = 1`, monomorphic** (chosen)

The JSON is produced with `chparam -set DATA_W 1`; every payload wire is one
bit; `step/out/init` are monomorphic in `BitVec 1`. The state is 4 bits
(`main_valid_q`, `main_data_q`, `skid_valid_q`, `skid_data_q`) and the input 3
bits (`in_valid`, `in_data`, `out_ready`) — 128 pairs per theorem.

Why not parameterise:

* the JSON is width-specialised; a `∀ w` model is a different object. The
  Stage-1 emitter's `w` is a **payload lift** (it reads the 1-bit data wires as
  opaque `BitVec w`), which is a modelling step, not the JSON;
* with the fixed width the whole check is `decide` (kernel, ~1 s per theorem,
  `#print axioms` = `[propext, Quot.sound]`), whereas `∀ w` would need either
  the lift or `bv_decide`;
* the abstract theorems are polymorphic, so instantiating them at
  `BitVec 1` loses no transferred theorem.

What is **not** covered: bit-level width bugs (within-word truncation, bit
order) are invisible at one bit. The data *structure* (which register feeds
which mux) is still checked. Two follow-ups are recorded, both outside this
contract: **F1** re-read the same emitted term at an opaque payload type and
prove the equality by `cases` on the three control bits (cheap, no `decide`,
but it is a lift and must be labelled as such); **F2** a genuinely parametric
netlist (word-level cells preserved) — a different translator.

### D2 — `bv_decide`: **forbidden**

`bv_decide` adds a generated `…_native.bv_decide.ax` to `#print axioms`;
`native_decide` adds `Lean.ofReduceBool`. Both are outside the whitelist, so the
contract stays in `decide`-sized state spaces. Consequence: `skid_buffer` at
`DATA_W = 1` is in (128 pairs). `sync_fifo` at `DEPTH = 2, DATA_W = 1` is also
small (6 state bits × 3 input bits = 512 pairs), so **size is not the blocker**
for the FIFO — the state representation is (D5).

### D3 — Pipeline, accepted cells, unsupported cells

```
read_verilog -sv rtl/skid_buffer.sv
chparam -set DATA_W 1 skid_buffer
hierarchy -top skid_buffer
proc
opt_clean
write_json research/tasks/yosys-translator/data/skid_dw1.json
```

* `opt_clean` is part of the pipeline: `proc` leaves `mem2reg` dummy DFFs whose
  D is the constant `x` (2 for `sync_fifo`, none for `skid_buffer` at DW=1).
  Without it the translator would have to refuse on the `x`, or silently drop a
  register (wrong model).
* Required cell set (all `skid_buffer` needs): `$adff`, `$mux`, `$pmux`, `$eq`,
  `$not`, `$logic_not`.
* Optional set (only for the deferred FIFO): `$dff`, `$and`, `$reduce_bool`,
  `$add`, `$sub`, `$lt`.
* **Unsupported ⇒ `none`.** `translate(json) : Option LeanSource` returns `none`
  (script exits 2, writes no file, prints the offending cell/net) on: an
  unsupported `$type`; an `x`/`z` connection constant; an undriven or
  multi-driven net; a combinational cycle; a width mismatch; a non-literal
  parameter; an `ARST_VALUE` containing `x`. No blackbox and no guess. (Contrast
  hardcaml_of_verilog, which blackboxes `sr/dlatch/...`: a blackbox would make
  the equality unprovable and would model nothing.)
* `$pmux` priority is emitted `S[0]` highest, as Yosys defines it. For this
  module the three select sets are one-hot (`eq 2'b11`, `eq 2'b10`, `nor`), so
  priority is *provably unobservable* here — see the non-mutants in D7.

### D4 — Reset

`$adff` is modelled per register:
`ARST_POLARITY = 0 ⇒ ARST ? D : ARST_VALUE`, `ARST_POLARITY = 1 ⇒ ARST ? ARST_VALUE : D`.
`step` takes `rst_n : Bool`; `init` is the record of `ARST_VALUE` (all zero for
`skid_buffer`). This makes **reset polarity observable** (`yosysSkid_reset`:
`genStep s false i = genInit` for all `s, i`), which a reset-free model could
not distinguish. `$dff` has no reset: its post-reset value is a free parameter
(taken as 0 in the emitted file) and no init equality is claimed for it.

### D5 — Frozen definitions

* **New**: `scripts/yosys_to_lean.py` (the emitter, ~100 lines), the checked-in
  JSON `research/tasks/yosys-translator/data/skid_dw1.json`, the generated
  `SilicaMine/Spec/Gen/SkidDw1.lean` (defs only, "do not edit"), the bridge
  `SilicaMine/Spec/YosysSkid.lean` (aliases, `genSkidRun`, theorems).
* **Existing, must not change**: `SilicaMine/Spec/Rtl.lean`,
  `SilicaMine/Spec/RtlSkid.lean`, `SilicaMine/Spec/RtlSyncFifo.lean`,
  `SilicaMine/Protocol/SkidBuffer.lean`, `rtl/skid_buffer.sv`.
* **Name map** (part of the instance glue, frozen): `main_valid_q→mainValid`,
  `main_data_q→mainData`, `skid_valid_q→skidValid`, `skid_data_q→skidData`,
  `in_valid→inValid`, `in_data→inData`, `out_ready→outReady`,
  `out_valid→outValid`, `out_data→outData`, `in_ready→inReady`. The translator
  does not guess names; an unmatched name is an error (`none`).

### D6 — Acceptance (details in `contract.json`)

* Vacuity: concrete evaluations of the **generated** model, not `rfl`:
  backpressured accept at `2'b10` gives `{mainValid=true, mainData=1,
  skidValid=true, skidData=1}`; `genStep s false i = genInit` for a non-init
  `s`; two-cycle stream and output values (`decide`, verified in the probe).
* Mutants (each with a verified witness): reset polarity treated as active-high
  (witness: state `{t,1,f,0}`, quiet input, `rst_n=true`); `$mux` A/B swapped on
  `mainData` (witness: both full, `outReady=false`, `mainData=1`, `skidData=0`);
  `$pmux` fallback `A` replaced by `B[0]` for `skidValid` (witness: `2'b01`,
  quiet input).
* **Non-mutants, stated so the reviewer does not have to find them**: `$pmux`
  priority reversal is *not* killed (one-hot selects); dropping `ARST_VALUE` or
  treating `$adff` as `$dff` is *not* killed (all reset bits are 0). A mutant
  the contract cannot kill is a mutant we refuse to list.
* Axioms: `[propext, Classical.choice, Quot.sound]`; expected actual
  `[propext, Quot.sound]`. `native_decide`/`bv_decide` forbidden.
* Cross-check: `scripts/crosscheck/yosys-translator.py`, an independent Python
  interpreter of the 6 cell rules over the checked-in JSON, compared with a
  from-scratch Python transcription of the SV on all 128 pairs and reset
  states; plus a sabotage run (mutate one rule, expect failure).
* Budget: 8 rounds, 90 min.

## 5. Honest first lemma (probed, not guessed)

`rtlSkidStep` is polymorphic in `α`; with `s : RtlSkidState (BitVec 1)`, `α` is
inferred, so no annotation is needed on `rtlSkidStep`. `rtlSkidInit` has no
argument, so it **does** need `(α := BitVec 1)`. The four statements that
typecheck (probe: 2 s, `#print axioms` all within `[propext, Quot.sound]`):

```lean
theorem yosysSkid_step (s : RtlSkidState (BitVec 1)) (i : SkidInput (BitVec 1)) :
    genStep s true i = rtlSkidStep s i

theorem yosysSkid_reset (s : RtlSkidState (BitVec 1)) (i : SkidInput (BitVec 1)) :
    genStep s false i = genInit

theorem yosysSkid_init : genInit = rtlSkidInit (α := BitVec 1)

theorem yosysSkid_out (s : RtlSkidState (BitVec 1)) : genOut s = rtlSkidOut s
```

Proof shape: `obtain ⟨mv, md, sv, sd⟩ := s; obtain ⟨iv, id, ory⟩ := i;
revert mv md sv sd iv id ory; decide`. `RtlSkidState` has no `DecidableEq`;
the bridge file supplies the four-field instance (as the Stage-1 emitter did).
`genSkidRun`/`yosysSkid_trace` then follow by induction with
`yosysSkid_step/init`; the probe reached
`#print axioms yosysSkid_trace = [propext, Quot.sound]`.

The issue's formulation `translateJson (yosysJson "skid_buffer") = some rtlSkidModel`
is realised at two levels: the tool-level `some` is the script exiting 0 and
the emitted file being byte-identical to the checked-in one; the semantic level
is the four equalities above (component-wise, since `Rtl` equality would need
`funext` on fields and carries no extra content: `inv := True` for this block).

## 6. Corrections to the Stage-1 comment

1. **Cell counts after `opt_clean`.** Stage 1 tabulates `proc`-only counts
   (33 / 50). The recommended pipeline removes cells: `skid_buffer` at
   `DATA_W = 32` is **32** cells after `proc; opt_clean` (`$logic_not` 3, not
   4); `sync_fifo` at the defaults is **45** (removed: 2 dummy `$adff`,
   1 `$logic_not`, 2 `$mux`). At the contract's parameters:
   `skid_buffer DW=1` = **32** (`$adff 4, $mux 14, $pmux 3, $eq 7, $logic_not 3,
   $not 1`), `sync_fifo DEPTH=2 DW=1` = **28** (`$adff 3, $dff 2, $mux 10,
   $pmux 2, $eq 2, $lt 1, $add 3, $sub 1, $and 2, $reduce_bool 1, $not 1`).
2. **`$pmux` priority is not a falsifier for this module.** The three select
   sets are one-hot (`eq 2'b11`, `eq 2'b10`, `nor`), so reversing priority
   cannot change any result. "Priority survives `proc`" is true but inert; the
   contract therefore does not use priority reversal as a mutant.
3. **`DATA_W = 8` pair count.** 18 state bits × 10 input bits = **2.68e8**
   pairs, not 5.4e8 (which would be 2^19 × 2^11). Either way it is outside
   `decide`; the contract does not claim it.
4. **The Stage-1 emitter is width-lifted, not width-translated.** It reads the
   DW=1 JSON and interprets the payload bits as `BitVec w`; `stepY 8` is not
   the translation of a DW=8 JSON. The `stepY_dw8 … := by decide` in
   `/tmp/opencode/gen_skid.lean` is not kernel-feasible (and its "4096 pairs"
   comment is wrong). The frozen claim is `BitVec 1`.
5. **GitHub code search.** `write_json language:Lean` is 4, all false positives
   (`src/tactic/fattribute.lean`, JSON in a VPN proof, an HTML file, a
   registry); the closest Lean/Yosys artifact is `emberian/obend`'s
   `Hardware/YosysLec.lean` (Yosys `write_smt2` + z3, Lean→SV direction), which
   Stage 1 did not list. `RTLIL language:Lean` is 0, confirmed.
6. **`initY` annotation.** Confirmed: `initY 1 = rtlSkidInit` needs
   `(α := BitVec 1)`; `stepY 1 s i = rtlSkidStep s i` infers `α` from `s`.

## 7. Falsifier and kill criteria

* **Falsifier** (from the issue): `always_ff` NBA order or `case` priority is
  lost in JSON, so the equality fails for at least one input. **Not triggered**
  at DW=1: the 128-pair `decide` passes for `skid_buffer`, and the one-hot
  analysis explains why priority is inert rather than lost.
* **New falsifier**: the 6-cell emitter cannot reproduce `skid_buffer` without
  a per-instance hand edit (i.e. the emitted file needs semantic patching).
  If so, the translator is a template, not a translator, and the claim must be
  demoted to "the template was applied once".
* **Kill** if: Yosys cannot be reproduced; the equality needs `bv_decide`/
  `native_decide`; or the reset-aware model cannot distinguish polarity (it can).
* The `sync_fifo` half is **deferred, not killed**: its blocker is the
  `RtlFifoState` shape (`Nat` fields, function-valued `mem`, no `DecidableEq`,
  and an unconstrained `$dff` memory), not the state-space size. A follow-up
  contract with a `decode : BitVec 6 → RtlFifoState (BitVec 1) 1` bridge and an
  `rtlFifoInv` hypothesis is feasible (512 pairs); it is not required here.

## 8. Non-claims

* Yosys 0.33 and its SystemVerilog front end are **trusted**; no claim about
  the SV standard, elaboration, or synthesis.
* Only the 2-state, single-clock, `always_ff` + combinational subset, after
  `proc; opt_clean`; no `initial`, delays, hierarchy, multi-clock, latches,
  memories beyond what `proc` produces, or `x`/`z`.
* The equality is at a **fixed data width** (`DATA_W = 1`); no width-parametric
  claim, no claim about bit-level truncation within a word.
* `$dff` post-reset values are free; only `$adff` `ARST_VALUE` is used for
  `init`.
* No claim that the emitted model is minimal, canonical, or efficient; only
  that it equals the hand model.
* No mathematical novelty; the abstract theorems and their transfer already
  exist in `rtl-skid-link`.

## 9. Artifacts

| Path | Role |
| --- | --- |
| `research/tasks/yosys-translator/G0_novelty.md` | this file |
| `research/tasks/yosys-translator/contract.json` | frozen contract (G1) |
| `research/tasks/yosys-translator/blueprint.md` | lemma DAG |
| `research/tasks/yosys-translator/data/skid_dw1.json` | checked-in Yosys JSON, sha256 `71ebba82…6f26265d` |
| `scripts/yosys_to_lean.py` | emitter (Stage 3) |
| `SilicaMine/Spec/Gen/SkidDw1.lean` | generated defs (Stage 3) |
| `SilicaMine/Spec/YosysSkid.lean` | bridge + theorems (Stage 3) |
| `scripts/crosscheck/yosys-translator.py` | independent check (Stage 3) |

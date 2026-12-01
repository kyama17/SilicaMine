# G0 novelty check: `yosys-param` — a width-symbolic Yosys emitter (F1)

- **Task id**: `yosys-param` (issue [#30](https://github.com/kyama17/SilicaMine/issues/30), follow-up F1 of [#23](https://github.com/kyama17/SilicaMine/issues/23))
- **Date**: 2026-12-01
- **Scope**: `skid_buffer` only, `DATA_W = W` symbolic, `W ≥ 1`; `sync_fifo` is a
  separate contract (F3)
- **Read**: `SilicaMine/Spec/{Rtl.lean,RtlSkid.lean,YosysSkid.lean,Gen/SkidDw1.lean}`,
  `SilicaMine/Protocol/SkidBuffer.lean`, `rtl/skid_buffer.sv`,
  `scripts/yosys_to_lean.py`, `research/tasks/yosys-translator/{contract.json,G0_novelty.md,blueprint.md}`,
  issue #30 and its Stage-1 comment ([issuecomment-7296467130](https://github.com/kyama17/SilicaMine/issues/30#issuecomment-7296467130))
- **Probes** (not committed, `/tmp/opencode`): `ProbeParamF1.lean` (Stage 1,
  re-run: exit 0), `ProbeParamF1b.lean` (this contract's exact statements +
  `W = 0`), `ProbeYosysParamAudit.lean` (two-width vacuity + the three mutant
  kills). The width-law fit and the template renderer are **checked in** as
  `research/tasks/yosys-param/probe/width_law.py` (a probe, not the frozen
  tool): `python3 research/tasks/yosys-param/probe/width_law.py` prints the
  census, the cross-width template comparison and the `W = 0` refusal, and
  exits 0. All `lake env lean` runs: < 2 s each.

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION + artifact** (engineering). Not mathematical novelty |
| Duplicate? | **No.** See §4: nothing found that proves an equality of a *generated* netlist model at *symbolic* width |
| Proceed to Stage 3? | **Yes**, scoped to `skid_buffer`, `W ≥ 1`, family `F = {1,2,3,5,8,32}` |
| Headline | `yosysSkidParam_step : ∀ (W : Nat) (s) (i), genStepParam s true i = rtlSkidStep s i` |
| End-to-end | `yosysSkidParam_trace : rtlSkidAbs (genParamRun inp t) = (skidCircuit (BitVec W)).run inp t` |
| Kernel content | 16 control cases, each closed by `simp` at `rfl`; no `decide`, no `bv_decide`, no `native_decide`, no custom axiom |
| What it buys | the `DATA_W = 1` limitation (paper 7's biggest stated limitation) is removed for this module: the *same* emitted term is proved equal to the hand model at every width, from a checked width law over six Yosys instances |

The Stage-1 kill criteria did **not** fire: (1) the topology is `W`-invariant
(all six widths: 32 cells, identical names/types/port-roles), (2) the `∀ W`
proof is 16 `cases` + `simp` and never enumerates a width, (3) no `bv_decide`
is needed or used.

## 2. What exactly is new here

Three things, in decreasing order of weight:

1. **A machine-checked equality at symbolic width for a generated model.** The
   left-hand side is read off a Yosys JSON by a deterministic emitter; the
   right-hand side is an independently hand-written shallow model. Previous
   work either translates a *fixed-width* design (`yosys-translator`,
   Rtl2lean, Lutsig, obend) or writes the parametric design by hand (Kami).
2. **The width law as a checked, refusable property of a netlist family**
   (§5, D3). Stage 1 could only say "the widths look like `W`"; here the law is
   fitted over six instances, every length is required to be `c` or `k*W`, the
   payload may only move as whole words, and any deviation is a refusal that
   writes no file. `DATA_W = 0` is refused *by the law* with a checked-in
   witness, not by convention.
3. **A control/data separation proof pattern**: with no cells on the payload,
   the equality reduces to 16 control cases where both sides carry the same
   atomic `BitVec W` term, so the width never enters the proof. This is why no
   `BitVec.ext`, `funext` or solver is needed — and it is falsifiable (a single
   `$eq` on a data net would break it).

## 3. Query log (2026-12-01)

```
python3 scripts/mine_map.py check "width-parametric Yosys JSON emitter symbolic DATA_W translation validation" --external
  -> SIMILAR_EXISTS (exit 12); only hit: spec_yosys_skid (this repo, DATA_W = 1) — the predecessor, i.e. exactly the gap
```

| Source | Query | Result |
| --- | --- | --- |
| arXiv API | `id_list=2607.16855,2404.18756` | 2 results: Rtl2lean (2026-07-18), K-CIRCT (2024-04-29) — titles confirmed |
| Crossref | `10.1145/3437992.3439916` | Lutsig, CPP 2021 — confirmed |
| Crossref | `10.1145/3849806` | K-CIRCT, Formal Aspects of Computing, 2026-11-21 — confirmed |
| Crossref | `10.1145/3110268` | Kami, PACMPL (ICFP) 2017 — confirmed |
| arXiv API | `all:"parameterized bit-width" AND all:verification` | **0** |
| arXiv API | `all:"symbolic width" AND all:hardware` | **0** |
| arXiv API | `all:"width-parametric"` | 4, none hardware (nuclear physics, BEC, nanowire, SAT time-space) |
| arXiv API | `all:"parameterized netlist" AND all:verification` | **0** |
| arXiv API | `all:"bit-width" AND all:"parameterized" AND all:"circuit"` | 1: Hardcaml (OCaml DSL, no proofs) |
| GitHub code search | `write_json language:Lean` | **4**, all false positives (same as Stage 1) |
| GitHub code search | `yosys language:Lean` | **34**, closest still `emberian/obend` (`write_smt2` + z3, design side) |

## 4. Prior art (API-checked) and what remains

| Work | Id / venue | Gives | Does not give |
| --- | --- | --- | --- |
| **Rtl2lean** | [arXiv:2607.16855](https://arxiv.org/abs/2607.16855) | SV → executable Lean 4 model + 4-layer theorem framework, LLM lemma loop | fixed-width instances; parameters are not symbolic; no independent model to be equal to |
| **Lutsig** | [10.1145/3437992.3439916](https://doi.org/10.1145/3437992.3439916), CPP'21 | verified Verilog → circuit compiler in Coq | single module, **fixed-width type declarations**, no parameterisation, no Yosys, no Lean |
| **K-CIRCT** | [10.1145/3849806](https://doi.org/10.1145/3849806) / [arXiv:2404.18756](https://arxiv.org/abs/2404.18756) | layered executable semantics for CIRCT dialects | widths are concrete in the IR; parametricity is a pre-elaboration notion; no Yosys-JSON path, no protocol link |
| **Kami** | [10.1145/3110268](https://doi.org/10.1145/3110268), ICFP'17 | parametric hardware *specifications* in Coq with modular verification | design side, hand-written; not a translation from a generated netlist |
| **`bv_decide`** | Mathlib | decision procedure for closed fixed-width bitvector goals | no symbolic width; adds a trust axiom (`Spec/BVDecideBridge.lean`), outside this contract's whitelist |
| **obend** | [emberian/obend](https://github.com/emberian/obend/blob/main/lean/Obend/Hardware/YosysLec.lean) | Lean model ↔ emitted SV via `write_smt2` + z3 | design side; trusts Yosys `write_smt2` **and** z3; no JSON, no abstract model |
| **Chisel / Bluespec** | — | elaboration-time expansion | the product is monomorphic; no theorem |
| **This task** | — | equality at symbolic `W` for a *generated* model, kernel-checked, no solver | — |

**What remains** is therefore narrow and honest: a *per-module* parametric
translation validation, with a *checked* (not hand-typed) width law, for
modules whose netlist topology is `W`-invariant. It is not a parametric
translator for arbitrary SV, and it is not a proof about Yosys.

## 5. Frozen design decisions (the reviewer's attack surface)

### D1 — The width symbol is the module parameter `DATA_W`, and the law is fitted over a checked-in family

The free symbol `W` is **not** a hard-coded letter: it is
`pbin(J.parameter_default_values["DATA_W"])`, the module parameter of the JSON
being read. The law is a property of a **family** of JSONs at
`F = {1,2,3,5,8,32}`, all produced by the same pipeline with
`chparam -set DATA_W <N>`:

> **L2 (fit).** For every word source `s` (an input port, an `$adff` `Q`, or a
> cell `Y`) and every width parameter `p` (`WIDTH`, `A_WIDTH`, `B_WIDTH`,
> `Y_WIDTH`, `S_WIDTH`), the sequence `(len_f(s))_{f∈F}` (resp.
> `(val_f(p))_{f∈F}`) equals either `(c)_{f∈F}` for one `c : Nat`
> (**control class**) or `(k·f)_{f∈F}` for one `k : Nat`, `1 ≤ k ≤ 16`
> (**data class**). The two candidates are mutually exclusive because `F`
> contains at least two distinct widths; if both fit, the emitter refuses
> (`ambiguous`).

This is the one place where this contract is stricter than Stage 1. A single
`DATA_W = 1` JSON **cannot** determine the law: at `W = 1`, `1` and `W` are the
same number, so "27 ports are `W`" is an observation, not a checkable
statement. That is why the family is checked in (D8) and why the emitter takes
a family, not one file.

Three consequences, all machine-checked on the family:

* **L1 (uniformity)**: all members have the same cell-name set, the same
  `$type` per name, the same connection-port names per cell, the same
  parameter-key set per cell, and `parameter_default_values` = `{DATA_W = f}`.
* **L3 (derived lengths)**: every connection length equals the product of its
  cell's width parameters (`$adff.Q = $adff.D = WIDTH`; `$mux.{A,B,Y} = WIDTH`;
  `$pmux.A = $pmux.Y = WIDTH`, `$pmux.B = S_WIDTH·WIDTH`, `$pmux.S = S_WIDTH`;
  `$eq.{A,B} = A_WIDTH = B_WIDTH`, `$eq.Y = 1`; `$not`/`$logic_not` from
  `A_WIDTH`/`Y_WIDTH`). So `3*W` is not an independent fit: it is
  `S_WIDTH(=3) · WIDTH(=W)`. The law is one rule, not two.
* **L4 (whole-word rule)**: every data-class connection is a concatenation of
  `k` whole words, each exactly the bit list of a word source in its own bit
  order. No bit-level assembly on the payload. (Verified: the only `k = 3`
  connection is `$procmux$19.B`, and its three blocks are exactly the `Y` words
  of `$procmux$17`, `$procmux$25`, `$procmux$28`.)
* **L5 (no payload arithmetic)**: no cell in `{$eq,$ne,$lt,$le,$gt,$ge,$add,
  $sub,$mul,$div,$mod,$and,$or,$xor,$xnor,$shl,$shr,$sshl,$sshr,$shift,
  $shiftx,$reduce_bool,$logic_and,$logic_or}` may have a data-class port.
  `$logic_not` is allowed on a control net only. **This is the issue's
  falsifier, made executable**: if the topology ever puts a comparator or an
  adder on the payload, the emitter refuses instead of guessing.
* **L6 (constant payload)**: a data-class constant word must be all-zero, so it
  is emitted as `BitVec.ofNat W 0` (the `ARST_VALUE` case).
* **L7 (reset)**: a data-class register's `ARST_VALUE` must be all-zero.

`translate(...)` returns `none` (exit 2, **no file written**, offending
cell/port named) on `¬L1..L7`, on the monomorphic translator's existing
refusals (unsupported `$type`, `x`/`z`, undriven/multi-driven net, combinational
cycle, non-literal parameter, `ARST_VALUE` containing `x`, unknown name), and on
`DATA_W = 0` (see D4).

### D2 — The emitted template is a function of the family, not of one instance

The probe emitter (`research/tasks/yosys-param/probe/width_law.py`, checked in;
not the frozen tool) renders the *symbolic* template from each family member
independently and compares the text. Result:
**byte-identical, 1837 characters, at all six widths**. The template is

```lean
def step {W : Nat} (s : RtlSkidState (BitVec W)) (rst_n : Bool)
    (i : SkidInput (BitVec W)) : RtlSkidState (BitVec W) :=
  { mainValid := (if rst_n then … else false)
    mainData  := (if rst_n then … else BitVec.ofNat W 0)
    skidValid := (if rst_n then … else false)
    skidData  := (if rst_n then … else BitVec.ofNat W 0) }

def out {W : Nat} (s : RtlSkidState (BitVec W)) : SkidOutput (BitVec W) :=
  { outValid := s.mainValid
    outData := if s.mainValid then some (s.mainData) else none
    inReady := (!s.skidValid) }

def init (W : Nat) : RtlSkidState (BitVec W) :=
  { mainValid := false, mainData := BitVec.ofNat W 0,
    skidValid := false, skidData := BitVec.ofNat W 0 }
```

The body is *literally* the checked-in `Gen/SkidDw1.lean` with `BitVec 1`
replaced by `BitVec W` and the two `0`s replaced by `BitVec.ofNat W 0`
(`(0 : BitVec 0)` does elaborate, so this is a convenience, not a necessity).
Note what is *not* there: no term of type `BitVec (3*W)` occurs. The `3*W`
`$pmux$19.B` port is sliced at emission time into three `W` arms, and those
arms are alternatives of the `mainData` **field** (the field's value is a
three-way `if`, not a concatenation), so `3*W` survives only as a slicing
obligation in the emitter and as the audit mutant that tests it.

That textual identity is the machine-checkable form of Stage 1's "bit-slice
product" observation, and it is what `--check-family` enforces in CI.

### D3 — Emit once at symbolic `W`; check in the family, not a JSON per width

* **Checked in**: the family `F` (six JSONs + `manifest.json` with sha256 and
  the pipeline) and *one* generated symbolic module. W = 1 is not duplicated:
  the manifests points at the frozen
  `research/tasks/yosys-translator/data/skid_dw1.json`, and a fresh
  `DATA_W = 1` regeneration was verified byte-identical (sha256 `71ebba82…`).
* **Why not regenerate at each width**: the Lean side would then have one
  module per width with the same proof repeated, which proves nothing new; the
  content of the claim is the *uniformity* of the emitted term, which is
  exactly what `--check-family` tests across the family. Regenerating `W = 8`
  only would also re-introduce the `decide`-sized state space (2^18 pairs) that
  the issue explicitly wants to escape.
* **Why the family at all**: because the law cannot be fitted at one width
  (D1), and because the family is the evidence that no width-dependent helper
  cell (`$clog2` style, `$shift`, `$eq` on data) appears as the width grows.
* **Extrapolation, stated as such**: for `W ∉ F` the model is the *same*
  template, and the claim that Yosys' elaboration of this `always_ff` is
  `W`-uniform is a hypothesis on Yosys (non-claim §8), not something Lean
  proves. `F` contains non-powers of two (3, 5) precisely so that a `clog2`/
  `$eq`-style dependency would show up.

### D4 — `W ≥ 1`, and `DATA_W = 0` is refused with evidence

`yosys` accepts `chparam -set DATA_W 0` but then `logic [DATA_W-1:0]` is the
range `[-1:0]`, i.e. **2 bits** (`in_data` 2, `$adff.WIDTH` 2,
`$procmux$19.B` 6). The law therefore genuinely fails at `W = 0`, and the
emitter must refuse that file. `data/skid_w0_refused.json` is checked in as the
negative test. The Lean theorems carry **no** `W ≥ 1` hypothesis (they hold at
`W = 0` too, where `BitVec 0` is a singleton — verified by an `example`); only
the *fidelity* claim to the SV is scoped to `1 ≤ W`, which is the domain on
which the width law is checked.

### D5 — Proof shape (pinned, and why it is width-uniform)

`rtlSkidStep` is `if`-syntax on the two valid bits; after
`obtain ⟨mv,md,sv,sd⟩ := s; obtain ⟨iv,id,ory⟩ := i; cases mv <;> cases sv <;>
cases iv <;> cases ory`, both sides are records whose four fields are in each
of the 16 cases the *same* leaf: one of `md`, `sd`, `id`, `true`, `false`,
`BitVec.ofNat W 0`. The payload is never inspected, so the equality is `rfl`
per case and admits no `BitVec.ext`, `Option` congruence or `funext`. Cost:
1.9 s for step/reset/init/out/run/trace together, including `#print axioms`.

Axioms measured (`ProbeParamF1b.lean`):
`step [propext, Quot.sound]`, `reset [propext]`, `init []`, `out [propext]`,
`run / trace [propext, Quot.sound]` — inside the whitelist.

### D6 — Naming (so the reviewer is not surprised)

* generated file `SilicaMine/Spec/YosysSkidParam.lean`, namespace
  `SilicaMine.Spec.YosysSkidParam`, defs `step`, `out`, `init` — this is
  `formal.module` as pinned by the issue. It is *generated*: hand edits are a
  contract violation even though it lives in `Spec/` rather than `Spec/Gen/`.
* theorem file `SilicaMine/Spec/YosysSkidParamLink.lean`, namespace
  `SilicaMine.Spec`, aliases `genStepParam`, `genOutParam`, `genInitParam`,
  `genParamRun`, theorems `yosysSkidParam_*`. This is `formal.theorem_module`.

### D7 — Acceptance (details in `contract.json`)

* **Vacuity at two widths** (`W = 1` and `W = 5`), concrete states and inputs,
  by `simp` on the emitted text (verified in `ProbeYosysParamAudit.lean`):
  `{mv=true, md=5, sv=false, sd=0}` with `{iv=true, id=31, or=false}` gives
  `{true, 5, true, 31}`; reset on that non-init state gives `genInitParam 5`;
  `genOutParam {true,19,false,0} = {true, some 19, true}`; and the three-cycle
  `W = 5` stream `3 / 21 / drain` yields `{true,3,false,0}`, then
  `{true,21,false,0}`, and `out = {true, some 21, true}`.
* **Three mutants**, each killed at a concrete witness (probe-verified):
  1. `mutant_pmux_3w_law` — `$procmux$19.B` (`3*W`) read as one `W` word, so
     only the `2'b11` arm survives and `A` (the `skid_data_q` default) swallows
     the rest. Witness `W = 5`: `{mv,mv=5,sv=false,sd=0}`, `or=iv=true` ⇒
     correct `mainData = 21` (accept the new beat), mutant `0`.
  2. `mutant_data_mux_select` — the data `$mux $procmux$23` ignores its select
     and returns `B` (`inData`). Witness `W = 5`: 2'b10 with `or=true`,
     `iv=false` ⇒ correct `mainData = 5`, mutant `21`.
  3. `mutant_reset_polarity_w` — `$adff` reset polarity flipped at symbolic
     width (`if rst_n then init else D`). Witness `W = 5`: quiet input,
     `rst_n = true`, non-init state ⇒ correct keeps `mainValid = true`, mutant
     `false`.
* **Documented non-mutants** (so the reviewer does not have to hunt): `$pmux`
  priority reversal is unobservable — the three select sets are one-hot
  (`$eq 2'b11`, `$eq 2'b10`, `$logic_not` of the pair); swapping
  `mainData ↔ skidData` wholesale is killed but is a coarser variant of mutant
  2; `ARST_VALUE = 0` vs absent is unobservable because every reset bit is 0.
* **Independent cross-check** `scripts/crosscheck/yosys-param.py` (stdlib only,
  no Lean import): re-implement L2–L7 and the six cell rules from the contract
  (not from the emitter), interpret each family JSON, and compare against a
  from-scratch Python transcription of `rtl/skid_buffer.sv` at that width —
  exhaustive at `W = 1, 2, 3` (2^4, 2^6, 2^8 pairs), sampled at `W = 5, 8, 32`;
  plus the family cross-emission (D2) and three sabotage runs (mutate the
  `$pmux` slicing, mutate one cell rule, mutate the law) that must fail.
* **Axioms**: whitelist `[propext, Classical.choice, Quot.sound]`,
  `bv_decide`/`native_decide` forbidden.
* **Budget**: 8 rounds, 120 min.

### D8 — Frozen definitions

New and frozen: `research/tasks/yosys-param/data/manifest.json`, the six family
JSONs, `data/skid_w0_refused.json`, `scripts/yosys_to_lean.py` (extended with
the width-law mode; the monomorphic `DATA_W = 1` mode must stay byte-identical,
`--check` on `Gen/SkidDw1.lean` is a regression gate), the generated
`SilicaMine/Spec/YosysSkidParam.lean`, `SilicaMine/Spec/YosysSkidParamLink.lean`,
`scripts/crosscheck/yosys-param.py`.

Existing and must not change: `rtl/skid_buffer.sv` (`3fd58619…`),
`SilicaMine/Spec/RtlSkid.lean` (`2f2fa4be…`), `Spec/Rtl.lean` (`4f9eeaa7…`),
`Protocol/SkidBuffer.lean` (`2c1017ab…`), `Core/Circuit.lean` (`05160f8a…`),
`Protocol/ValidReady.lean` (`e5416a80…`), `Spec/Gen/SkidDw1.lean`
(`3317238a…`, the `DATA_W = 1` regression artefact).

## 6. Corrections to the Stage-1 comment (verified, not repeated)

1. **Numbers confirmed, with an exact split.** Six regenerations
   (`DATA_W ∈ {1,2,3,5,8,32}`, plus `0`) all give **32** cells with the same
   inventory. Over the 113 cell connections: **28 parametric** (27 × `W`, 1 ×
   `3*W`) and **85 constant** (63 × 1, 17 × 2, 5 × 3). Over the 50 cell width
   *parameters*: 40 constant, 10 data. Stage 1's "28 ports / 10 cells" is right.
2. **`3*W` is derived, not fitted.** `$pmux$19.B = S_WIDTH · WIDTH`, and at
   `W = 5` its three blocks are exactly the `Y` of `$procmux$17`,
   `$procmux$25`, `$procmux$28` with selects `$eq 2'b11`, `$eq 2'b10`, `nor`.
   The law needs one rule (all width parameters are `c` or `k*W`; lengths are
   products of the cell's parameters), not Stage 1's two notations.
3. **The law is not fit-able at one width.** At `DATA_W = 1`, "constant 1" and
   "`W`" are indistinguishable, so "JSON once at `W = 1` + a hand-typed width
   law" is *not* checkable. This contract checks in the family and fits the law
   from it — Stage 1's assumption (its own stated weakness, "(ii) 未検査の `W`")
   becomes a checked premise with a refusal rule.
4. **`DATA_W = 0` is not just "out of scope"**: Yosys elaborates the payload as
   2 bits, so the law fails there. The refusal is now evidence-backed
   (`data/skid_w0_refused.json`), not a convention. Also, `(0 : BitVec 0)` *does*
   elaborate, so `BitVec.ofNat W 0` in the emitted file is cosmetic, and the
   theorems need no `W ≥ 1` hypothesis.
5. **The template is textually identical at all six widths** (1837 chars,
   prototype). This is stronger than the observed width table and is the actual
   CI check (`--check-family`); Stage 1 only tabulated lengths.
6. **Stage 1's probe shape is confirmed** (`cases` × 4 + `simp`, no `decide`),
   and the corrected `out` must be the gated form
   `outData := if mainValid then some mainData else none` — the un-gated
   `outData := mainData` fails to typecheck (`ProbeParamF1b.lean`, first run).
7. **The falsifier did not fire, and is now enforced**: 0 cells with
   `$eq`/`$lt`/`$add` on a data net at every width; the emitter refuses such a
   cell instead of emitting it.
8. Cell count: the issue's "33" is 32 (Stage 1 already corrected this;
   independently confirmed).

## 7. Falsifier and kill criteria

* **Issue falsifier** (`W = 8` / `W = 32` change the cell types or connections;
  `$eq` appears on data; a carry chain appears): **not triggered** at any of
  the six widths; and it is now a refusal condition (L5) rather than an
  observation.
* **Kill if**: (1) the emitted template differs across the family — it does
  not; (2) the `∀ W` proof needs per-width enumeration or `decide` — it needs
  16 control cases and no width; (3) only `bv_decide` closes it — it is not
  used. None fired.
* **New falsifier for Stage 3**: if the width-law mode cannot be added to
  `scripts/yosys_to_lean.py` without changing the `DATA_W = 1` emission, then
  the "one emitter" claim is false and the contract must fall back to a
  separate script (documented, not silent). The regression gate is
  `--check` on `Gen/SkidDw1.lean` (sha256 `3317238a…`).

## 8. Non-claims

* **Yosys 0.33 is trusted**, including its SystemVerilog front end, `proc`,
  `opt_clean` and `write_json`.
* The **width law is checked on `F = {1,2,3,5,8,32}` and extrapolated** to
  `W ≥ 1`. The Lean theorem holds for every `W : Nat`; the claim that the
  template *is* the elaborated SV at a given `W ∉ F` is a hypothesis on Yosys.
* `W = 0` is out of the fidelity claim (the width law fails; refused).
* Only modules whose netlist **topology is `W`-invariant** are in scope.
  `sync_fifo` is not: its cell count and types change with `DEPTH` (28/45/69
  cells, `$add`/`$sub`/`$lt` on the count), so it needs a different contract
  (F3). The `$add`/`$lt` on `COUNT_W` are *not* covered here.
* No claim about bit-level operations inside a word: by L4/L5 the payload only
  ever moves as a whole vector, so truncation, bit order and endianness are
  invisible to this claim — and that invisibility is *precisely* why the
  equality is width-uniform. For the same reason this is not a claim about
  arithmetic circuits.
* No SystemVerilog conformance, no synthesis, timing or resource claim.
* No claim that the emitter is verified: it is a checked tool with a refusal
  rule; the kernel proves the image of the checked-in family, not the tool.
* No mathematical novelty.

## 9. Artifacts

| Path | Role |
| --- | --- |
| `research/tasks/yosys-param/G0_novelty.md` | this file |
| `research/tasks/yosys-param/contract.json` | frozen contract (G1) |
| `research/tasks/yosys-param/blueprint.md` | lemma DAG |
| `research/tasks/yosys-param/data/manifest.json` | family manifest (paths, sha256, pipeline, W = 0 witness) |
| `research/tasks/yosys-param/data/skid_w{2,3,5,8,32}.json` | family, frozen |
| `research/tasks/yosys-param/data/skid_w0_refused.json` | refusal negative test |
| `research/tasks/yosys-param/probe/width_law.py` | G0 evidence: law fit + template comparison + `W = 0` refusal (not the frozen tool) |
| `research/tasks/yosys-translator/data/skid_dw1.json` | the `W = 1` member (already frozen) |
| `scripts/yosys_to_lean.py` | emitter + width law (Stage 3, frozen at G3) |
| `SilicaMine/Spec/YosysSkidParam.lean` | generated symbolic module (Stage 3) |
| `SilicaMine/Spec/YosysSkidParamLink.lean` | bridge + theorems (Stage 3) |
| `scripts/crosscheck/yosys-param.py` | independent check (Stage 3) |

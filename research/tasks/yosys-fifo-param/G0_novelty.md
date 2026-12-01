# G0 novelty check: `yosys-fifo-param` — symbolic `DATA_W` for a generated `sync_fifo` with memory (F3a)

- **Task id**: `yosys-fifo-param` (issue [#32](https://github.com/kyama17/SilicaMine/issues/32), follow-up F3a of [#23](https://github.com/kyama17/SilicaMine/issues/23), after F1 = `yosys-param` [#30](https://github.com/kyama17/SilicaMine/issues/30))
- **Date**: 2026-12-01
- **Scope**: `rtl/sync_fifo.sv` at **fixed `DEPTH = 2`** (Lean `N = 1`), `DATA_W = W` symbolic, `W ≥ 1`; symbolic `DEPTH` is F3b
- **Read**: `SilicaMine/Spec/{Rtl.lean,RtlSyncFifo.lean,YosysSkidParam.lean,YosysSkidParamLink.lean}`, `SilicaMine/Protocol/SyncFifo.lean`, `rtl/sync_fifo.sv`, `scripts/yosys_to_lean.py` (`Family` mode), `research/tasks/{yosys-translator,yosys-param,sync-fifo-rtl}/`, issue #32 and its Stage-1 comment ([issuecomment-7299902313](https://github.com/kyama17/SilicaMine/issues/32#issuecomment-7299902313))
- **Probes** (not committed, `/tmp/opencode/f3a`): `ProbeFifo.lean` (Stage 1, re-run: exit 0), `ProbeContract.lean` (this contract's exact statements + two-width vacuity + three mutant witnesses, exit 0, 14 s), `ProbeContract2.lean` (the rejected two-word-state variant, see D7). Family data regenerated with Yosys 0.33 and **checked in** under `research/tasks/yosys-fifo-param/data/` (six members + the `W = 0` refusal witness + manifest with sha256).

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION + artifact** (engineering). Not mathematical novelty |
| Duplicate? | **No.** §4: nothing found that proves an equality of a *generated* netlist model with a memory array at *symbolic* width |
| Proceed to Stage 3? | **Yes**, scoped to `DEPTH = 2`, `W ≥ 1`, family `F = {1,2,3,5,8,32}` |
| Headline | `yosysFifoParam_step : ∀ W s i, toRtl (gStep s true i) = rtlFifoStep 1 (toRtl s) i` (**no invariant hypothesis**) |
| End-to-end | `yosysFifoParam_trace : rtlFifoAbs 1 (toRtl (gRun inp t)) = (fifoCircuit 1 (BitVec W)).run inp t` for the zero-initialised memory |
| Proof shape | 64 control/input cases (`2·2·4` state × `2·2` input) closed by `simp`; memory by `Function.update` congruence; no `decide`, `bv_decide`, `native_decide` |
| Axioms (probe) | `step/reset/out/run/trace ∈ [propext, Classical.choice, Quot.sound]`, `init ∈ [propext, Quot.sound]` |

The Stage-1 kill criteria did not fire: (1) the topology is `W`-invariant (28 cells at all six widths, identical names/types/ports/parameters), (2) the equality is Yosys-derived (it is the image of the checked netlist family), (3) the symbolic proof never enumerates a width or calls a decision procedure.

## 2. What exactly is new here

1. **Translation validation at symbolic width for a block with a memory array.** `skid_buffer` (F1) had no state except four registers; here the state contains a two-word `$dff` array, a 2-bit counter and 1-bit pointers. The equality is proved for every `W` from *one* emitted term, not for a fixed width.
2. **`$dff` / array / multi-bit-control extension of the emitter.** The F1 emitter accepts `$adff, $mux, $pmux, $eq, $not, $logic_not` with 1-bit control only. This block needs `$dff` (no reset), `$add/$sub/$lt/$and/$reduce_bool`, 2-bit control words and 32-bit constants, and an array fold with a checked write pattern (L8–L11).
3. **A width-law test that a per-instance reading fails.** `count_q` is 2 bits, so at `W = 2` its connection length *equals* `DATA_W`; `$lt.B` is the 32-bit literal `DEPTH = 2`, so at `W = 32` its length *equals* `DATA_W`. A "length == DATA_W ⇒ data" classifier misclassifies both. The family fit over `{1,2,3,5,8,32}` classifies them as constants and yields a byte-identical template. This is the concrete instantiation of the issue's question.

It is **not** a new FIFO theorem: `RtlSyncFifo` is already parametric in `N` and `α`, and the FIFO theorems transport by re-instantiation at `N = 1, α = BitVec W`. The new content is the generated-model link and the tool/width-law evidence.

## 3. Query log (2026-12-01)

```
python3 scripts/mine_map.py check "width-parametric generated sync FIFO memory array symbolic DATA_W translation validation in Lean" --external
  -> SIMILAR_EXISTS (exit 12); hits are this repo's predecessors (spec_yosys_skid, spec_yosys_skid_param, spec_rtl_sync_fifo, proto_sync_fifo).
     Not DUPLICATE: no entry is a generated-model equality for sync_fifo.
```

| Source | Query | Result |
| --- | --- | --- |
| arXiv API | `all:Rtl2lean` | 1: Rtl2lean, arXiv:2607.16855 |
| arXiv API | `all:"K-CIRCT"` | 1: arXiv:2404.18756 |
| arXiv API | `all:"symbolic width" AND all:hardware` | 8, **none hardware verification** (checked titles: BNN inference, p-bits, molecular, scheduling, quadruped, RISC-V vector) |
| arXiv API | `all:"width-parametric" AND all:circuit` | **0** |
| arXiv API | `all:"translation validation" AND all:parametric AND all:circuit` | **0** |
| arXiv API | `all:"memory" AND all:"symbolic" AND all:"RTL" AND all:"Lean"` | **0** |
| arXiv API | `all:"FIFO" AND all:"symbolic" AND all:"width" AND all:"verification"` | **0** |
| arXiv API | `abs:"Yosys" AND abs:"Lean"` | 2: QiMeng-TheoremV (2611.36857), ARCH HDL (2607.23715) — both fixed designs |
| arXiv API | `all:"Lean 4" AND all:hardware` | 21, closest: CircuitProver (2607.27259) — circuit proof library, not translation validation |
| Crossref | `10.1145/3437992.3439916` | Lutsig, CPP 2021 — confirmed |
| Crossref | `10.1145/3849806` | K-CIRCT, Formal Aspects of Computing, 2026 — confirmed |
| Crossref | `10.1145/3110268` | Kami, PACMPL (ICFP) 2017 — confirmed |
| GitHub code search (authenticated) | `yosys language:Lean` | 34; closest `emberian/obend` (SMT-based, design side) |
| GitHub code search | `write_json language:Lean` | 4, all false positives |
| GitHub code search | `netlist equivalence language:Lean` | 10; `arch-hdl-lang/arch-comps` (fixed FP proofs), obend |

## 4. Prior art (API-checked) and what remains

| Work | Id / venue | Gives | Does not give |
| --- | --- | --- | --- |
| **Rtl2lean** | [arXiv:2607.16855](https://arxiv.org/abs/2607.16855) | SV → executable Lean model, hierarchical theorem generation | fixed-width instances; parameters not symbolic; no independent hand model to be equal to; no Yosys JSON |
| **Lutsig** | [10.1145/3437992.3439916](https://doi.org/10.1145/3437992.3439916), CPP'21 | verified Verilog → circuit compiler in Coq | fixed-width type declarations; no parameterisation; no Lean |
| **K-CIRCT** | [10.1145/3849806](https://doi.org/10.1145/3849806) | layered executable semantics for CIRCT | widths concrete in the IR; no Yosys-JSON path; no protocol link |
| **Kami** | [10.1145/3110268](https://doi.org/10.1145/3110268), ICFP'17 | parametric hardware *specifications* in Coq | design side, hand-written; not a translation |
| **CircuitProver** | [arXiv:2607.27259](https://arxiv.org/abs/2607.27259) | Lean 4 circuit proof library, agentic loop | fixed circuits; not a netlist-equality at symbolic width |
| **QiMeng-TheoremV** | [arXiv:2611.36857](https://arxiv.org/abs/2611.36857) | agentic RTL theorem proving via speculated IRs | fixed RTL; no symbolic-width model |
| **ARCH HDL** | [arXiv:2607.23715](https://arxiv.org/abs/2607.23715) | verified floating-point types in a synthesizable HDL | design side |
| **obend** | GitHub | Lean ↔ emitted SV via `write_smt2` + z3 | design side; trusts Yosys *and* z3; no JSON, no abstract model |
| **`bv_decide`** | Mathlib | closed fixed-width bitvector goals | no symbolic width; adds a trust axiom (outside this contract's whitelist) |
| **Chisel / Bluespec** | — | elaboration-time expansion | monomorphic product; no theorem |
| **This task** | — | equality at symbolic `W` for a generated model with `$dff` memory and arithmetic, from a checked family | — |

**What remains** is a per-module, width-symbolic translation validation for netlists whose *topology* is `W`-invariant, with the width law *fitted over a family* rather than typed by hand. It is not a parametric translator for arbitrary SV, not a proof about Yosys, and not a new FIFO theorem.

## 5. Frozen design decisions (the reviewer's attack surface)

### D1 — `DEPTH = 2` fixed, `DATA_W = W` symbolic, law fitted over the family

The emitter reads the six checked-in members (`F = {1,2,3,5,8,32}`, all from `chparam -set DEPTH 2 -set DATA_W f`) and fits every width parameter and word source as `c` or `k·W` (L2). `DEPTH = 3,4,8` change the cell inventory (`$eq 8/10/18`, `$logic_not 2`, `$dff 3/4/8`), so a law over `DATA_W` alone is only identifiable at a fixed `DEPTH`; `DEPTH` is therefore pinned in the manifest (L12) and symbolic `DEPTH` is F3b.

**The per-instance misclassification, made explicit**: at `W = 2` the 2-bit `count_q` (`$procdff$82.D/Q`, both count `$pmux` ports) has length 2 = `DATA_W`; at `W = 32` the `$lt.B` literal (Yosys zero-extends the 32-bit `DEPTH` literal) has length 32 = `DATA_W`. A classifier that says "length == DATA_W ⇒ payload" at one member would call both payload. The family sequences are `(2,2,2,2,2,2)` and `(32,32,32,32,32,32)`, i.e. constants, so L2 classifies them as control and the rendered template is identical at all six widths. This is the machine-checkable answer to the issue's "does the width law survive memory?" question.

### D2 — The generated state is a separate type; the equality goes through a decode

The issue's literal `genStep s i = rtlFifoStep s i` is ill-typed: the generated state is `GState W` (BitVec fields, a `Fin 2` memory), while `rtlFifoStep` acts on `RtlFifoState (BitVec W) 1` (`Nat` pointers/count). The frozen statement is

```lean
theorem yosysFifoParam_step (W : Nat) (s : GState W) (i : FifoInput (BitVec W)) :
    toRtl (gStep s true i) = rtlFifoStep 1 (toRtl s) i
```

with `toRtl : GState W → RtlFifoState (BitVec W) 1` (`head/tail/count := .toNat`, `mem` unchanged). Binder order is `W` first and explicit; `s`'s type mentions `W`, so it cannot be moved after `s`.

### D3 — No invariant in the step equality, and why (a correction to the Stage-1 plan)

At `DEPTH = 2` the pointers are 1 bit and `DEPTH - 1 = 1` is the maximum representable value, so the RTL comparison wrap `p = 1 ? 0 : p + 1` is *total* and equals 1-bit `$add` (`1+1 = 0`) on both values. The counter is 2 bits and `$add/$sub` agree with `Nat` `+1/-1` on all four values, including the unreachable `count = 3`. Hence the equality holds for **every** `GState W`, including inconsistent `(head, tail, count)` triples: `inv` is on neither the hypothesis nor the conclusion. `rtlFifoInv` is needed only for the abstraction (`rtlFifoAbs` builds a `Fin count` list, so it needs `count ≤ 2` and `tail = (head + count) % 2`), i.e. for `yosysFifoParam_trace` and the transported properties; it is *discharged* for the trajectory by `rtlFifo_inv_holds`, not assumed.

This is also why `DEPTH = 3` is not a second instance in this contract: with 2-bit pointers and `DEPTH - 1 = 2`, the state `p = 3` is representable but out of range, and the generated wrap gives `3 + 1 = 0 (mod 4)` while the RTL gives `4`; the inv-free equality would fail. A `DEPTH = 3` instance would need `head < 3 ∧ tail < 3` in the hypothesis (see §7).

### D4 — The memory is a `$dff` array with no reset; `init = 0` is a convention

Yosys flattens `logic [DATA_W-1:0] mem [0:1]` into two `$dff` (`$procdff$85`, `$procdff$88`, `WIDTH = DATA_W`, no `ARST`). The RTL reset branch does not assign `mem`; `proc` inserts a hold mux (`if rst_n then D else Q`), so

```lean
theorem yosysFifoParam_reset (W) (s) (i) :
    gStep s false i = { head := 0, tail := 0, count := 0, mem := s.mem }
```

and `gStep s false i ≠ gInit W` unless `s.mem = 0`. The generated `init` assigns the all-zero memory, matching `rtlFifoInit`'s `default`; this is a **modelling convention**, not a netlist fact, and `yosysFifoParam_trace` is claimed only for `gRun`, which starts at `gInit` (zero memory). No theorem is claimed for a run from an arbitrary memory.

### D5 — Control/data separation still holds; the payload is never inspected

All 25 data-class connections are on `$dff`, `$mux`, `$pmux` only (24 of class `W`, one of class `2W` = `$pmux.B = S_WIDTH·WIDTH`). The comparators/adders (`$eq`, `$lt`, `$add`, `$sub`, `$and`, `$reduce_bool`, `$not`) have control-class ports only. So the step equality reduces to 64 concrete control/input cases in which both sides carry the same atomic `BitVec W` leaf (`i.inData`, `s.mem k`, or `BitVec.ofNat W 0`); no `BitVec.ext` is needed for the step theorem, and no operation inside a word is ever claimed. The only `W`-indexed object is the memory array, and its equality is `Function.update` congruence on `Fin 2`.

### D6 — Frozen canonical renderings (what the emitter must produce)

| Yosys cell (ports) | class | emitted Lean |
| --- | --- | --- |
| `$adff` (WIDTH = 1/2) | control | as in F1: `if rst_n then D else ARST_VALUE` |
| `$dff` (WIDTH = k·W) | data | one field per word; `D` term; **no reset**, `init := 0` |
| `$mux` (WIDTH = W) | data | `if S then B else A` |
| `$pmux` (WIDTH = W, B = S_WIDTH·W) | data | nested `if` over `S` (arm words sliced at emission) |
| `$pmux` (A = `x`, S = {q, !q}) | data | `if q then mem[1] else mem[0]`; the `x` arm is dropped **only** under L10 |
| `$add` / `$sub` (control, c = 1/2) | control | `x + k` / `x - k` at `BitVec c` |
| `$lt` (A = 2, B = 32) | control | `x.toNat < k` (Yosys zero-extends, unsigned) |
| `$eq` (A = B = 2) | control | bitwise: `(a₀ == b₀) && (a₁ == b₁)` |
| `$reduce_bool` (A = 2) | control | `decide (0 < x.toNat)` |
| `$and`, `$not` (1 bit) | control | `&&`, `!` |

`state_field`/`INPUT_MAP`/`OUTPUT_MAP` become module-keyed (see `translation.name_map`), because the frozen skid map is module-specific. `out_data` is the read mux; the `Option`/valid gating is the interface encoding (`if outValid then some … else none`), as in F1.

### D7 — The array field is a *checked fold*, not a hand-written guess

The generated `GState.mem : Fin (fifoDepth 1) → BitVec W` is the SV-declared array `mem[0:1]`, folded from the two `$dff` words. The emitter folds only when (L9): the Q nets of the words are exactly the netnames `mem[k][DATA_W-1:0]`, all words have the same class `k·W`, the same clock and no reset; and each word's next-state cone is the canonical `if push then (if tail = k then inData else mem[k]) else mem[k]`, up to the 1-bit equivalence `$eq x 0 ≡ $not x`. Otherwise it refuses (writes no file). The emitted `mem` update is `Function.update s.mem ⟨s.tail.toNat % 2, _⟩ i.inData`, which is exactly the RTL's write; the probe closes the memory equality with `Function.update_apply` congruence. The literal two-word state (`mem0`, `mem1`, decode by `Fin` index) was also probed; it is honest but needs extra `Fin`-index update lemmas and is **not** frozen (see `ProbeContract2.lean`). The cross-check re-interprets the raw JSON at concrete widths, so a wrong fold is caught independently of the Lean proof.

### D8 — Data checked in, tool unverified, `W ≥ 1`

The six members and the `W = 0` refusal witness are checked in with sha256 (`data/manifest.json`); `CI` has no Yosys. `DATA_W = 0` makes `logic [DATA_W-1:0]` the range `[-1:0]`, i.e. 2 bits (`in_data`, `out_data`, both word `$dff` = 2), so L2 fails; the witness is checked in. The Lean theorems hold at `W = 0` too (the theorems carry no `W ≥ 1` hypothesis), but the fidelity claim is scoped to `1 ≤ W`.

## 6. Feasibility (reproduced)

`lake build SilicaMine.Spec.RtlSyncFifo` (4 s), then `lake env lean /tmp/opencode/f3a/ProbeContract.lean`: **exit 0, 14 s**, axioms as in §1. The exact statements that typecheck:

```lean
theorem yosysFifoParam_step (W : Nat) (s : GState W) (i : FifoInput (BitVec W)) :
    toRtl (gStep s true i) = rtlFifoStep 1 (toRtl s) i

theorem yosysFifoParam_reset (W : Nat) (s : GState W) (i : FifoInput (BitVec W)) :
    gStep s false i = { head := 0, tail := 0, count := 0, mem := s.mem }

theorem yosysFifoParam_init (W : Nat) : toRtl (gInit W) = rtlFifoInit (α := BitVec W) 1

theorem yosysFifoParam_out (W : Nat) (s : GState W) (i : FifoInput (BitVec W)) :
    gOut s = rtlFifoOut 1 (toRtl s) i

theorem yosysFifoParam_run (W : Nat) (inp : Nat → FifoInput (BitVec W)) :
    ∀ t, toRtl (gRun inp t) = rtlFifoRun 1 inp t

theorem yosysFifoParam_trace (W : Nat) (inp : Nat → FifoInput (BitVec W)) (t : Nat) :
    rtlFifoAbs 1 (toRtl (gRun inp t)) = (fifoCircuit 1 (BitVec W)).run inp t
```

Lemmas needed (all proved in the probe, all general in `W`): `bitvec1_cases`, `bitvec2_cases` (4/2-value case split via `BitVec.toNat_eq` and `interval_cases`), `bv1_wrap_toNat`, `bv2_add_toNat`, `bv2_sub_toNat` (only if the emitted form is normalised; the frozen form uses `BitVec` arithmetic directly, so these are optional), `toRtl_head/tail/count/mem` (`rfl`), and `Function.update_apply` for the memory. No `Nat`/`Fin`/`Option` congruence lemma beyond `Function.update_apply`, `Fin.ext` and `Nat.mod_lt` is needed. The `W = 5` vacuity and the three mutant kills also typecheck in the same file.

## 7. Is `DEPTH = 2` alone enough? Cost of a `DEPTH = 3` second instance

For a paper claim, `DEPTH = 2` carries the three new ingredients (memory array, arithmetic, multi-bit control) and the width-law test; `DEPTH = 3` would add **state-space size**, not a new mechanism. It would cost:

- **Emitter**: +0 rules in principle ($eq on 2-bit constants, 2-bit `$add/$sub`, `$logic_not`, more muxes all already needed or already accepted), but a new name map/census and a new `--check-family` family (39 cells, `$eq 8`, `$logic_not 2`, `$dff 3`). ~1 round.
- **Lean**: 4·4·4 = 64 control states × 4 inputs = **256 cases** (vs 64), 2-bit pointer wrap lemmas, and — decisively — the inv-free headline is **lost**: with `DEPTH - 1 = 2` the out-of-range pointer `p = 3` makes the generated 2-bit `$add` wrap to 0 while the RTL comparison wrap gives 4. The `DEPTH = 3` headline must carry `rtlFifoInv 2 (toRtl s)` (or `head < 3 ∧ tail < 3`), a strictly weaker statement. ~1–2 rounds, ~90–120 min.

**Decision**: freeze `DEPTH = 2` (F3a). `DEPTH = 3` (and symbolic `DEPTH`) belongs to F3b, where the invariant-indexed statement is unavoidable anyway; a fixed second instance adds cost without new content.

## 8. Non-claims (to be copied into the contract)

1. `RtlSyncFifo` is already parametric in `N` and `α`; the FIFO theorems here are a **re-instantiation** at `N = 1, α = BitVec W`. No new mathematics.
2. New content is only (i) the Yosys→hand translation equality for this block, (ii) the emitter extension to `$dff`, arithmetic, multi-bit control and arrays, (iii) the width-law test on a memory. Novelty is artifact/engineering.
3. `DEPTH` is fixed at 2; symbolic `DEPTH` is F3b.
4. Yosys 0.33, `proc`, `opt_clean`, `write_json` and the JSON serialisation are trusted; the kernel proves the *image* of the checked-in family, not the translator. Extrapolation outside `F` is a hypothesis on Yosys.
5. No SystemVerilog conformance, no synthesis/timing/resource claim, no claim about bits inside a payload word.
6. Memory reset is a convention: `$dff` words have no reset, and the `init = 0` choice is not an RTL fact. The trace theorem is only for the zero-initialised run; `gStep_reset` records the hold.
7. The read `$pmux.A = x` is a dead default only because `{head, !head}` is exhaustive; the emitter checks that syntactically (L10) and refuses otherwise.
8. The generated memory field is a checked fold of the two `$dff` words (L9); the raw-JSON cross-check is what guards the fold.
9. `W = 0` is outside the fidelity claim (the family law fails; refusal witness checked in), although the Lean theorems hold at `W = 0`.
10. No claim that the emitter is correct in general; only its output for this family is kernel-checked, and its refusals are tested.

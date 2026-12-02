# G0 novelty check: `yosys-arbiter` — bit-level Yosys cells for a generated `rr_arbiter` (N_REQ = 4)

- **Task id**: `yosys-arbiter` (issue [#42](https://github.com/kyama17/SilicaMine/issues/42), follow-up of the hand-written RTL link [#38](https://github.com/kyama17/SilicaMine/issues/38), after the emitter tasks [#23](https://github.com/kyama17/SilicaMine/issues/23), [#30](https://github.com/kyama17/SilicaMine/issues/30), [#32](https://github.com/kyama17/SilicaMine/issues/32))
- **Date**: 2026-12-03
- **Scope**: `rtl/rr_arbiter.sv` at **`N_REQ = 4` only**, Yosys 0.33 JSON, 2-state Lean model; the six new cells `$mod/$shiftx/$shift/$neg/$or/$logic_and`, plus the 4-bit forms of `$not/$and` and the signed `$add/$sub/$eq` patterns that this netlist needs. A second `N_REQ`, symbolic `N_REQ`, signed `$mod`, variable shift amounts outside the proved range and 4-state X semantics are **not** in this contract.
- **Read**: `scripts/yosys_to_lean.py`, `SilicaMine/Spec/{Rtl.lean,RtlArbiter.lean}`, `SilicaMine/Protocol/RoundRobinArbiter.lean`, `rtl/rr_arbiter.sv`, `research/tasks/{yosys-translator,yosys-param,yosys-fifo-param,rtl-arbiter}/`, issue #42 and its Stage-1 comment ([issuecomment-7351494123](https://github.com/kyama17/SilicaMine/issues/42#issuecomment-7351494123)).
- **Probes** (not committed to the build; `/tmp/opencode`): `ArbGen.lean` (Stage 1, re-run: exit 0), `ArbLinkProbe.lean` (this contract's exact statements, the local `DecidableEq RtlArbiterState`, the 1,024-case table, the four corollaries' source theorems, exit 0, axioms in the whitelist). The JSON is checked in with sha256 (`data/rr_arbiter_n4.json`); the 64-pair Yosys `eval` log is `data/yosys_eval.txt`.

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION + artifact** (engineering / translation validation). Not mathematical novelty |
| Duplicate? | **No.** §4: nothing found that gives a kernel-checked equality of a *generated Yosys JSON* model containing `$shiftx/$mod/$shift/$neg` with an independent hand-written RTL/protocol model |
| Proceed to Stage 3? | **Yes**, scoped to `N_REQ = 4`, Yosys 0.33, the checked-in JSON `813fd5f0…` |
| Headline | `genArb_step : ∀ (s : GArbState) (i : ArbInput), toRtl (gStep s i) = rtlArbiterStep (toRtl s) i` (**no invariant hypothesis**) |
| Table | `gStep_state : ∀ (s) (r : BitVec 4), toRtl (step s true r) = rtlArbiterStep (toRtl s) (arbInputOfBits r)` — `decide`, **1,024** cases |
| End-to-end | `genArb_trace : toRtl (gRun inp t) = rtlArbiterRun inp t` |
| Proof shape | 4 (ptr) × 16 (grant) × 16 (req) = 1,024 cases; `decide +revert` with a local `DecidableEq RtlArbiterState`; no `bv_decide`, no `native_decide`, no custom axiom |
| Axioms (probe) | `gStep_state`, `genArb_step`, `genArb_reset`, `genArb_trace ∈ [propext, Classical.choice, Quot.sound]`; `genArb_init`, `genArb_out ∈ [propext, Quot.sound]` |
| `maxRecDepth` | **1,000 is enough; the default is not.** `set_option maxHeartbeats 0` is **not** needed (correction to Stage 1) |

The Stage-1 kill criteria did not fire: (1) the 73-cell topology is fixed and the six cell semantics are total 2-state functions, (2) the equality is the image of the checked Yosys JSON, (3) the table enumerates states, not a solver, and `$shiftx`'s X path is never exercised.

## 2. What exactly is new here

1. **A generated-netlist link for a control block with bit-level cells.** The previous generated links cover a 1-bit skid buffer (`DATA_W = 1`), a width-symbolic skid buffer and a `sync_fifo` with a memory array; all their arithmetic is control-word arithmetic (`$add/$sub/$lt/$eq` on small unsigned words) or whole-word movement. `rr_arbiter` needs `$mod 4`, `$shiftx`, `$shift`, `$neg`, `$or`, `$logic_and`, and 4-bit `$not/$and`. The link proves the emitted 73-cell cone equals the independently hand-written `rtlArbiterStep` at `N_REQ = 4`.
2. **The X path of `$shiftx` is not only unreachable, it is unobservable.** Stage 1 proved `$shiftx.B = (ptr + m) umod 4`, hence `0 ≤ B < 4` unconditionally (`shiftx_in_range`). The right shift of a 4-bit word by `0..3` zero-fills, so `$shiftx` and `$shift` agree on every reachable case, and the sign/negative branch is dead. The emitter still emits a total 2-state term (out-of-range ⇒ 0), but this contract states explicitly that the term's X completion is never exercised. This also means the natural `$shiftx` mutants are **non-mutants** (see §7).
3. **A concrete refusal boundary for the new cells.** The contract freezes which signedness/width combinations are accepted (`$mod` unsigned only, `$neg` signed and ≤ 64 bits, `$logic_and` 1-bit only, `$shiftx` only with a provably in-range amount, …) and why. The emitter is extended by rules, not by black-boxing or guessing.

It is **not** a new arbiter theorem. `Protocol.RoundRobinArbiter` already has 19 theorems and `Spec.RtlArbiter` has the four RTL corollaries; the generated-side versions are re-instantiations/re-derivations. The new content is the generated-model link and the emitter/cell evidence.

## 3. Query log (2026-12-03)

```
python3 scripts/mine_map.py check "Yosys JSON to Lean emitter shiftx mod neg bit-level cells rr_arbiter translation validation" --external
  -> SIMILAR_EXISTS (exit 12); hits are this repo's predecessors
     (spec_yosys_skid, spec_yosys_skid_param, spec_yosys_fifo_param, spec_rtl_arbiter).
     Not DUPLICATE: no entry is a generated-model equality for rr_arbiter.
```

| Source | Query | Result |
| --- | --- | --- |
| arXiv API | `id_list=2607.16855,2404.18756` | Rtl2lean; K-CIRCT — titles confirmed |
| Crossref | `10.1145/3437992.3439916` | Lutsig, CPP 2021 — confirmed |
| Crossref | `10.1145/3849806` | K-CIRCT, Formal Aspects of Computing, 2026 — confirmed |
| Crossref | `10.1145/3110268` | Kami, PACMPL 2017 — confirmed |
| GitHub code search | `"$shiftx" language:Lean` | **0** |
| GitHub code search | `RTLIL language:Lean` | **0** |
| GitHub code search | `write_json language:Lean` | **4**, all false positives (`formalabstracts`, `octravpn`, `perch`, `OpenWrt-CI`) |
| GitHub code search | `rr_arbiter language:Lean` | **0** |
| GitHub code search | `YosysLec` | 60; the relevant one is `emberian/obend/lean/Obend/Hardware/YosysLec.lean` (design side, `write_smt2` + z3, external solver trusted) |

## 4. Prior art (API-checked) and what remains

| Work | Id / venue | Gives | Does not give |
| --- | --- | --- | --- |
| **Yosys 0.33 CellLib** | Yosys docs `CHAPTER_CellLib.rst` | the trusted specification of `$mod/$shiftx/$shift/$neg/$or/$logic_and` | no proof, no Lean term, no translation |
| **Rtl2lean** | [arXiv:2607.16855](https://arxiv.org/abs/2607.16855) | SV → executable Lean model + a four-layer theorem library | fixed-width instances; no independent hand model to be equal to; no Yosys JSON; parameters not symbolic |
| **Lutsig** | [10.1145/3437992.3439916](https://doi.org/10.1145/3437992.3439916), CPP'21 | verified Verilog → circuit compiler in Coq | fixed-width type declarations; no Yosys-JSON path; no Lean; no `$shiftx`/`$mod` cell table |
| **K-CIRCT** | [10.1145/3849806](https://doi.org/10.1145/3849806) / [arXiv:2404.18756](https://arxiv.org/abs/2404.18756) | layered executable K semantics for CIRCT | CIRCT IR, not Yosys JSON; widths concrete; not a kernel equality |
| **Kami** | [10.1145/3110268](https://doi.org/10.1145/3110268), ICFP'17 | parametric hardware *specifications* in Coq | design side, hand-written; not a translation |
| **obend `YosysLec`** | GitHub `emberian/obend`, `dev` branch | Lean ↔ emitted SV via Yosys `write_smt2` + z3 | design side; Yosys and z3 trusted; no independent abstract model; no kernel proof |
| **`bv_decide`** | Mathlib | closed fixed-width bitvector goals | a trust axiom outside this contract's whitelist; not used |
| **This task** | — | kernel-checked equality of a generated 73-cell `rr_arbiter` model containing `$mod/$shiftx/$shift/$neg` with the hand-written RTL arbiter, plus the in-range lemma and the X-path statement | — |

**What remains** is a per-module, fixed-instance translation validation for a *control* netlist with bit-level cells, where the X-fill semantics of `$shiftx` is explicitly totalized and then proved unreachable, and where the cell-level signedness/width boundary is frozen by refusal rules. It is not a parametric translator, not a proof about Yosys, and not a new arbiter theorem.

## 5. Frozen design decisions (the reviewer's attack surface)

### D1 — The instance and the JSON are frozen

`rtl/rr_arbiter.sv` at `N_REQ = 4` gives `PTR_W = 2`, state `ptr_q : 2`, `grant : 4`, input `req : 4`. Yosys 0.33 run from the repository root:

```
read_verilog -sv rtl/rr_arbiter.sv; chparam -set N_REQ 4 rr_arbiter;
hierarchy -top rr_arbiter; proc; opt_clean;
write_json research/tasks/yosys-arbiter/data/rr_arbiter_n4.json
```

The checked-in JSON has **73 cells**: `$add 8, $adff 2, $and 3, $eq 4, $logic_and 3, $logic_not 3, $mod 4, $mux 15, $neg 7, $not 3, $or 3, $shift 7, $shiftx 4, $sub 7`, sha256 `813fd5f0fdbced9c5d80cdd4dc65a782106021b14c23845c996ad64ec27be7d4`. Regenerating from the repository root is byte-identical (`cmp`). The 64-pair `eval` log is `data/yosys_eval.txt`.

`N_REQ = 4` only: `PTR_W = $clog2(N_REQ)` and the netlist topology change with `N_REQ`; a second `N_REQ` is a separate contract (F4).

### D2 — The generated state is a separate type; the equality goes through `toRtl`

The generated state is `GArbState = { ptr : BitVec 2; grant : BitVec 4 }`, while `rtlArbiterStep` acts on `RtlArbiterState = { ptr : Fin 4; grant : Fin 4 → Bool }`. The frozen statement is

```lean
theorem genArb_step (s : GArbState) (i : ArbInput) :
    toRtl (gStep s i) = rtlArbiterStep (toRtl s) i
```

with the separate state decode

```lean
def toRtl (s : GArbState) : RtlArbiterState :=
  { ptr := ⟨s.ptr.toNat, by have := s.ptr.isLt; omega⟩
    grant := fun k => s.grant.getLsbD k.val }
```

and the link aliases `gStep s i := step s true (reqWord i)`, `gOut s := out s`, `gInit := init`, `gRun` as in F3a. Binder order is `(s) (i)`; there is no width parameter, because the instance is monomorphic. The input decode is two-way: `arbInputOfBits : BitVec 4 → ArbInput` for the table and `reqWord : ArbInput → BitVec 4` for the headline; `reqWord_getLsbD` and `rtlArbiterStep_req_congr` transfer the 4-bit table to the `Nat`-indexed `ArbInput` (only `req 0..3` is read).

### D3 — The 1,024-case table, `maxRecDepth`, and the local `DecidableEq`

The table is stated in the decoded type:

```lean
theorem gStep_state (s : GArbState) (r : BitVec 4) :
    toRtl (step s true r) = rtlArbiterStep (toRtl s) (arbInputOfBits r) := by
  decide +revert
```

`GArbState` has 4 × 16 = 64 states and `r : BitVec 4` has 16 values, so the table is **1,024 cases**. `RtlArbiterState` has no `deriving DecidableEq`; the link defines a local instance (a structure-extensionality decision, no axiom):

```lean
instance : DecidableEq RtlArbiterState :=
  fun a b => decidable_of_iff (a.ptr = b.ptr ∧ a.grant = b.grant) (by
    constructor
    · rintro ⟨h1, h2⟩; cases a; cases b; simp_all
    · intro h; cases h; exact ⟨rfl, rfl⟩)
```

**Measured**: a file containing only this table (plus Mathlib/RtlArbiter imports) is **21.8 s user** on this host; a file with two copies of the table and all supporting proofs is **40.8 s user**, i.e. ≈15–19 s per table. `#time` reports 2–6 ms because it times the frontend, not the kernel reduction — use `/usr/bin/time` for this number. The default `maxRecDepth` fails with `maximum recursion depth has been reached`; `set_option maxRecDepth 1000` succeeds. `set_option maxHeartbeats 0` is **not** needed. (Stage 1 said `maxRecDepth 1000000` and `maxHeartbeats 0`; both are over-statements.)

### D4 — Cell semantics (six new cells + the reused patterns)

The six new cells, with the exact widths/signedness in the JSON:

| Yosys cell | × | widths (A/B/Y) | signedness | Lean term |
| --- | --- | --- | --- | --- |
| `$mod` | 4 | 32 / 32 / 32 | `A_SIGNED = B_SIGNED = 0` | `a.umod (4 : BitVec 32)` |
| `$shiftx` | 4 | 4 / 32 / 1 | `A_SIGNED = 0`, `B_SIGNED = 1` | `BitVec.setWidth 1 (if b.toInt ≥ 0 then a >>> b.toNat else a <<< (-b).toNat)` |
| `$shift` | 7 | 1 / 33 / 4 | `A_SIGNED = 0`, `B_SIGNED = 1` | `if b.toInt ≥ 0 then BitVec.zeroExtend 4 (1 : BitVec 1) >>> b.toNat else BitVec.zeroExtend 4 (1 : BitVec 1) <<< (-b).toNat` |
| `$neg` | 7 | 33 / – / 33 | `A_SIGNED = 1` | `-a` |
| `$or` | 3 | 4 / 4 / 4 | unsigned | `a ||| b` |
| `$logic_and` | 3 | 1 / 1 / 1 | unsigned | `(if (a ≠ 0) && (b ≠ 0) then (1 : BitVec 1) else 0)` |

The reused cells need new *patterns* (the existing emitter is narrower):

| Yosys cell | pattern in this JSON | Lean term |
| --- | --- | --- |
| `$not` | 4-bit, unsigned | `~~~a` — the monomorphic rule currently refuses `A_WIDTH ≠ 1`; this contract widens it to word width |
| `$and` | 4-bit, unsigned | `a &&& b` — currently only a control-word rule in the `sync_fifo` mode |
| `$add` | (a) `ptr + m`: 2 + 32 → 32 unsigned; (b) `idx + 1`: 32 + 32 → 32 **signed** | `zeroExtend 32 ptr + (m : BitVec 32)`, `a + b` with signed operands |
| `$sub` | 33 − 32 → 33 **signed** | `signExtend 33 a - signExtend 33 b` |
| `$eq` | 32 × 32 → 1 **signed** | `a = b` (the sign does not change bit equality, but the pattern is frozen) |
| `$mux` | 2 / 4 / 32 | `if s then b else a` |
| `$adff` | `WIDTH 2` and `WIDTH 4`, `ARST_POLARITY = 0`, `ARST_VALUE = 0` | `if rst_n then D else 0` per register |

### D5 — `$shiftx` is in range; the X path is unreachable *and* unobservable

`$shiftx.B` is the 32-bit `$mod` cone `((zeroExtend 32 ptr) + m) umod 4`. The kernel lemma

```lean
theorem shiftx_in_range (x : BitVec 32) : (x.umod (4 : BitVec 32)).toNat < 4 := by
  have h := Nat.mod_lt x.toNat (by decide : 0 < 4)
  simpa [BitVec.umod] using h
```

gives `0 ≤ B < 4` for all four `$shiftx` cells. The emitter's total term still has an `else` branch (negative amount) and a 2-state choice for out-of-range (0), but for this instance the branch is dead. Moreover, a right shift of a 4-bit word by `0..3` zero-fills, so `$shiftx` and `$shift` coincide on every reachable case. Consequence: mutants that change only the `$shiftx` sign/x branch are **non-mutants**; see §7. The contract does not claim Yosys' X semantics; it states a 2-state completion and proves the completion is never exercised.

### D6 — Reset, init, output, trace, and the four corollaries

- `genArb_reset : step s false r = init` — both `$adff` have `ARST_VALUE = 0` and `ARST_POLARITY = 0`; `init = { ptr := 0, grant := 0 }`.
- `genArb_init : toRtl init = rtlArbiterInit` — `rtlArbiterInit = ⟨0, fun _ => false⟩`.
- `genArb_out : toOut (out s) = rtlArbiterOut (toRtl s)` — the generated `out` is the 4-bit `grant` port; `toOut : BitVec 4 → ArbOutput` is `grant k := g.getLsbD k`.
- `genArb_trace : toRtl (gRun inp t) = rtlArbiterRun inp t` — induction on `t` using `genArb_step` and `genArb_init`.
- The four RTL corollaries `rtlArbiter_onehot0`, `rtlArbiter_grant_implies_req`, `rtlArbiter_work_conserving`, `rtlArbiter_starvation_free` are **re-derived** by composing `genArb_trace` with the existing RTL theorems (one-line rewrites). They are not new content and are optional for G3. The other 15 of the 19 `Protocol.RoundRobinArbiter` theorems are not claimed at all.

### D7 — Data checked in, tool unverified

The JSON and the `eval` log are checked in with sha256; CI has no Yosys. Yosys 0.33, `proc`, `opt_clean`, `write_json` and the JSON serialisation are trusted. The kernel proves the *image* of the checked-in JSON, not the translator.

## 6. Feasibility (reproduced)

`lake build SilicaMine.Spec.RtlArbiter` (8 s, 11 jobs) then `lake env lean /tmp/opencode/ArbLinkProbe.lean`: **exit 0**, all six theorem families typecheck, axioms as in §1. The exact statements that typecheck:

```lean
theorem gStep_state (s : GArbState) (r : BitVec 4) :
    toRtl (step s true r) = rtlArbiterStep (toRtl s) (arbInputOfBits r)

theorem genArb_step (s : GArbState) (i : ArbInput) :
    toRtl (gStep s i) = rtlArbiterStep (toRtl s) i

theorem genArb_reset (s : GArbState) (r : BitVec 4) :
    step s false r = init

theorem genArb_init : toRtl init = rtlArbiterInit

theorem genArb_out (s : GArbState) :
    toOut (out s) = rtlArbiterOut (toRtl s)

theorem genArb_trace (inp : Nat → ArbInput) (t : Nat) :
    toRtl (gRun inp t) = rtlArbiterRun inp t
```

The probe also proves `shiftx_in_range`, `reqWord_getLsbD` (`BitVec.getLsbD_ofBoolListLE` + `interval_cases`) and `rtlArbiterStep_req_congr` (the four `req` indices `p % 4`, `(p+1) % 4`, …). No `sorry`, `admit`, `bv_decide`, `native_decide` or custom axiom.

## 7. Mutation analysis: the suggested mutants are non-mutants

The Stage-2 brief suggested `$shiftx` without the sign test, `$mod` as `Nat` `%` instead of `umod`, and `$logic_and` as bitwise `&&&`. For this instance all three are **not killed**, and the contract records them as non-mutants:

1. **`$shiftx` without the sign test**: `B = (ptr + m) umod 4 ∈ [0,3]`, so `B.toInt ≥ 0` is always true; the `else` branch is dead. `$shiftx` without the sign test, and `$shiftx` as `$shift`, are both identical on every reachable case.
2. **`$mod` as `Nat` `%`**: the `$mod` inputs are `ptr + m` with `ptr ∈ [0,3]`, `m ∈ [0,3]`, so the value is in `[0,6]`. Unsigned `umod 4`, `Nat` `% 4` and signed 32-bit `% 4` agree on this range (the high bit is never set).
3. **`$logic_and` as `&&&`**: both operands are 1-bit, so logical `(a ≠ 0) && (b ≠ 0)` and bitwise `a &&& b` are the same bit.

The contract therefore freezes **three killable** mutants, all targeting reachable arithmetic:

| Mutant | Mutation | Witness (correct vs mutant) |
| --- | --- | --- |
| `mutant_mod_four_to_three` | `$mod` B = 4 → 3 | `ptr = 2`, `req = 8` (bit 3): correct `grant = 8`, `ptr = 0`; mutant scans `2,0,1,2`, gives `grant = 0`, `ptr = 2` |
| `mutant_shiftx_ignores_ptr` | `$shiftx` B = `(ptr+m) umod 4` → `m` | `ptr = 2`, `req = 5` (bits 0 and 2): correct scans `2,3,0,1`, grants bit 2; mutant scans `0,1,2,…`, grants bit 0 |
| `mutant_neg_identity` | `$neg` → identity | `ptr = 1`, `req = 2` (bit 1): correct tests `req[1]` and one-hots `1 <<< 1 = 2`; mutant one-hots `1 >>> 1 = 1` |

`$logic_and` as `|||` is a fourth killable variant (`ptr = 0`, `req = 3`: correct `grant = 1`, mutant grants both bits), but the contract counts three. The reviewer may add one `indep_*` mutant at Stage 4.

**What the table cannot test**: signedness of `$add/$sub/$eq/$mod` on this instance is unobservable because all reachable values are `0..6` (the high bit is never set). A signedness mutant is not a spec bug for this contract; it is outside the observable cone. The crosscheck exercises the raw JSON at the same values, so it cannot kill it either. This is stated as a non-claim, not hidden.

## 8. Non-claims (to be copied into the contract)

1. `N_REQ = 4` only; a parametric `N_REQ` is F4, and `$clog2`/widening changes the topology.
2. The accepted cells are the existing set plus these six; the 4-bit `$not/$and` and the signed `$add/$sub/$eq` patterns are the only widening. Signed operations are limited to the patterns in this JSON.
3. `$shiftx`'s X path is totalized to 0 and is unreachable *and unobservable* here; no claim about Yosys X semantics, and no claim that the `$shiftx` sign/x branch is tested by mutation.
4. Yosys 0.33, `proc`, `opt_clean`, `write_json` and the JSON serialisation are trusted; the kernel proves the image of the checked-in JSON, not the translator.
5. No synthesis, timing, resource or SystemVerilog-conformance claim.
6. The 19 `Protocol.RoundRobinArbiter` theorems are re-instantiated, not new; the four RTL corollaries are re-derived by `genArb_trace`, not new.
7. No claim that signedness mutants are killed; the observable cone is `0..6`.
8. No `bv_decide`, `native_decide`, `sorry`, `admit` or custom axiom.

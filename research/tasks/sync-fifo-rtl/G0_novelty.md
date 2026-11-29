# G0 novelty check: `sync-fifo-rtl` — comparison-wrapped FIFO RTL → `fifoCircuit`

- **Task id**: `sync-fifo-rtl` (issue [#17](https://github.com/kyama17/SilicaMine/issues/17))
- **Date**: 2026-11-30
- **Stage-1 survey**: <https://github.com/kyama17/SilicaMine/issues/17#issuecomment-7259134762>
- **Model base**: `rtl/sync_fifo.sv`
  (SHA-256 `74e86b9d4c0862d2b95e37dce98c9bea66f21181b4f951e740b728a89822f385`)
  and its abstract target `SilicaMine/Protocol/SyncFifo.lean`
  (SHA-256 `009f7b1cec7dca3dfc92dd23706928a6196dd30e61b3a37ac88f7864e15f4562`)
- **Plan position**: `docs/rtl_link_plan.md` §8.6 ladder slice **V1-b**
  (“メモリ + パラメータ + 幅演算の trace を `fifoCircuit` に移送”).
- **Template**: `docs/rtl_link_plan.md` §3 (Mealy `Rtl` record + `inv`) and the
  V0 instance `research/tasks/rtl-skid-link/`.

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION + artifact** (hardware-semantics link / engineering contract) |
| Duplicate? | **No direct hit.** Rtl2lean already machine-checks *RTL-internal* properties of a `sync_fifo`; Sparkle has a depth-4 FIFO *design* and a count-only abstract queue. Neither links a pointer/memory RTL to an independently proved list-based FIFO, and neither transfers a property library. |
| Mathematical novelty | **None claimed.** The wrap identity is `Nat` folklore. Content is the *link*: `abs`, the 4-clause invariant, the one-step case analysis over `push/pop`, and the 10-theorem transfer. |
| Artifact novelty | (i) a shallow model of a **comparison-wrapped** (`if p = DEPTH-1 then 0 else p+1`) circular buffer that is correct for **non-power-of-two** `DEPTH`; (ii) `rtlFifo_one_step` under a 4-clause reachability invariant, in the **Mealy** template; (iii) the trace and the transfer of the 10 interface theorems of `Protocol.SyncFifo`. |
| Proceed to Stage 3? | **Yes.** G0 passes; the contract is non-vacuous (`audit/vacuity.lean` has a full-FIFO witness), the model is feasible (probe below), and the reference RTL co-simulates 41/41 at `DEPTH=4`. |
| `mine_map.py check` | `SIMILAR_EXISTS` (exit 12). Related entries are all local: `proto_sync_fifo`, `spec_rtl_skid`, `proto_cdc_fifo`. No external registration of an RTL→`fifoCircuit` link. |

## 2. Query log (2026-11-30)

| # | Source | Query / identifier | Result |
| --- | --- | --- | --- |
| 1 | `scripts/mine_map.py check --external` | `sync_fifo circular buffer RTL to Lean refinement` | `SIMILAR_EXISTS` (exit 12); only local `proto_sync_fifo`, `spec_rtl_skid`, `proto_cdc_fifo`, `arith_mul_refinement`, … No MINE lock, no external duplicate |
| 2 | arXiv API | `all:"Verilog" AND all:"Lean"` (20 newest) | `totalResults = 0` for the quoted query; this is a query artefact, so the work was located by id instead |
| 3 | arXiv abs + HTML | `2607.16855v1` (18 Jul 2026) | Rtl2lean: six OpenCores designs incl. **`sync_fifo`**; Table III: `N_property = 8`, `N_lemma = 86`, `N_total = 94`; four-layer theorem stack over the **generated RTL model** |
| 4 | GitHub repo search | `sparkle lean hdl` | `Verilean/sparkle` (Lean 4 HDL) |
| 5 | GitHub raw files | `Sparkle/Library/Queue/SyncFIFO.lean` (4036 B), `QueueProps.lean` (3476 B) | `SyncFIFO.lean`: depth-4 design, 2-bit pointer truncation, **no `theorem`**; `QueueProps.lean`: `nextCount` only (Nat count), safety lemmas, **no memory/data**, no `import` linking the two |
| 6 | Crossref | `10.1145/3763084` | *Revamping Verilog Semantics for Foundational Verification* (OOPSLA 2025): LFP Verilog semantics + RISC-V modular verification, Rocq |
| 7 | Crossref | `10.1145/3720484` | Lööw, *The Simulation Semantics of Synthesisable Verilog* (OOPSLA 2025): repaired simulation semantics, no 2-state abstraction |
| 8 | Crossref | `10.1145/3729331` | Fjfj, *Making Concurrent Hardware Verification Sequential* (PLDI 2025): Coq refinement theorem, examples are a pipelined processor, a crossbar and a network switch — **no FIFO** |
| 9 | Bibliography in #6/#7 | `10.1145/3622805`, `10.1145/3110268`, `10.1145/3385412.3385965`, `10.1145/3437992.3439916` | λV (4-state execution), Kami / Kôika (Coq hardware refinement), Lutsig (2-state compiler); none transfers a FIFO property library to an independent list model |
| 10 | Local co-sim | `python3 scripts/rtl_cosim.py --case sync_fifo` | **41/41 checks PASS** at `DEPTH=4`, `DATA_W=8` (fill, overflow rejection, drain order, overlap, reset). Evidence against transcription errors, not a proof |
| 11 | Local record | `docs/rtl_link_plan.md` §8.6 | iverilog 12.0, `DEPTH=3`, 40-cycle randomized run: comparison wrap keeps `mem[tail_q]` in range; the out-of-range behaviour belongs to the naive `(ptr+1) % 2^PTR_W` model |

Deliberate narrowing: the claim is **not** “the first verified FIFO RTL”
(Rtl2lean has RTL-internal `sync_fifo` theorems) and **not** “the first
circular-buffer refinement”. It is “the first independent link from a
pointer/memory `sync_fifo` RTL to a pre-existing, separately proved list-based
FIFO, with the 10 interface theorems transported”.

## 3. Prior art and the exact gap

| Work | Venue / year | DOI / id | Establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| Rtl2lean | arXiv 2026 | `2607.16855` | Automatic RTL→Lean, 4-layer theorem stack; `sync_fifo` benchmark with 8 high-level properties / 94 theorems | Theorems are about the **generated RTL model** (combinational/sequential/step/reachability). No independent abstract FIFO, no `abs`, no property transfer, no list/queue semantics |
| Sparkle `SyncFIFO.lean` | GitHub, 2026 | `Verilean/sparkle` | A synthesizable depth-4 FIFO design (2-bit truncated pointers, `count`) | **No theorems** in the file. The comment “mirroring the proven spec” is aspirational |
| Sparkle `QueueProps.lean` | GitHub, 2026 | `Verilean/sparkle` | `nextCount` safety lemmas (no overflow/underflow, full/empty gating) | **Count only**: no memory array, no data, no pointer wrap; the file does not import `SyncFIFO.lean` |
| Choi–Kim–Kang, Rocq Verilog | OOPSLA 2025 | `10.1145/3763084` | LFP cycle semantics, scheduling equivalence, race-free predicate, RISC-V case study | A semantics + processor proof; no FIFO instance and no abstract FIFO link |
| λV | OOPSLA 2023 | `10.1145/3622805` | Executable 4-state Verilog semantics, Icarus conformance | 4-state **execution**; no 2-state abstract model, no FIFO property transfer |
| Lööw, simulation semantics | OOPSLA 2025 | `10.1145/3720484` | Repaired synthesisable-Verilog simulation semantics | No abstraction theorem, no sequential RTL link |
| Lutsig | CPP 2021 | `10.1145/3437992.3439916` | Verified Verilog→circuit compiler, 2-state + nondeterminism | Compiler correctness, not a queue refinement |
| Fjfj | PLDI 2025 | `10.1145/3729331` | Coq refinement theorem for rule-based hardware; processor/crossbar/switch | Module-level refinement; **no FIFO**, no pointer/memory RTL, no list-based queue target |
| Kami / Kôika | ICFP 2017 / PLDI 2020 | `10.1145/3110268`, `10.1145/3385412.3385965` | Coq hardware refinement / verified compiler | Coq, rule-based HDL; no Lean 4 and no FIFO transfer |
| SilicaMine V0 (`Spec.RtlSkid`) | this repo | — | 2-register one-step + trace + transfer | The **template**; no memory array, no parameterized depth, no wrap arithmetic |

**Exact remaining claim.** For every `N`, let `D = fifoDepth N = N + 1`, let
`PTR_W = max 1 (Nat.clog 2 D)`, and let the RTL state be
`(head, tail, count, mem : Fin D → α)`. With

```
inv s  ≡  head < D ∧ tail < D ∧ count ≤ D ∧ tail = (head + count) % D
abs s  ≡  [ mem head, mem (head+1), …, mem (head+count-1) ]     (indices mod D)
```

the comparison wrap `if p = D-1 then 0 else p+1` is exactly `(p+1) % D` on
`p < D`, and the RTL one-step transition commutes with `abs` into
`Protocol.SyncFifo.fifoStep` for **all** invariant states and **all** inputs.
Consequently the RTL trajectory abstracts to the `fifoCircuit` trajectory for
every cycle and every input stream, and the 10 interface theorems of
`Protocol.SyncFifo` transport. The bridge is stated for every `N`; the only
`$clog2`-specific content is the pointer-width lemma.

## 4. Corrections to the Stage-1 conclusions

1. **Confirmed, with a sharper attribution.** Sparkle's `SyncFIFO.lean` has no
   theorems; `QueueProps.lean` is count-only and unlinked. The Stage-1
   correction stands.
2. **Confirmed.** Rtl2lean's `sync_fifo` row is `8 / 86 / 94`
   (properties / lemmas / total), not “94 properties”. The transfer gap is the
   differentiator, not “no RTL FIFO proofs”.
3. **Confirmed.** `DEPTH = 2^PTR_W` is not needed. The model uses the
   comparison wrap directly; `0 < D` and `p < D` suffice.
4. **New (model obligation).** Besides the pointer width
   `D - 1 < 2 ^ max 1 (Nat.clog 2 D)`, the `count` register needs
   `D < 2 ^ Nat.clog 2 (D + 1)` so that `count + 1` does not wrap in
   `COUNT_W = $clog2(DEPTH+1)` bits. Both are in the contract as supporting
   lemmas; neither is a `$clog2` semantics claim.
5. **Correction to the suggested mutant (a real subtlety).** “Drop the
   `count ≤ D` conjunct” is **not** an adequate mutant. Every contract theorem
   is stated relative to `rtlFifoInv`, so weakening the invariant cannot falsify
   `rtlFifo_one_step` or `rtlFifo_inv_step`; the one-step list equality even
   holds for `count > D` (push is then gated off, and a pop only shifts the
   `head` index modulo `D`). The trajectory theorems see only reachable states,
   and the `count < D` push gate keeps those at `count ≤ D`. The contract
   therefore uses a **capacity-gate** mutant (`count < D` → `count ≤ D`)
   instead; it changes behaviour and is killed by `rtlFifo_one_step` at the full
   state. The `count ≤ D` clause still stays in `inv` as the interface occupancy
   statement.
6. **New (invariant form).** `tail = (head + count) % D` is the only usable
   form. The reverse `count = (tail + D - head) % D` is false when full
   (`count = D`, `head = tail` gives `0`).
7. **New (output type).** The RTL output is Mealy-shaped but input-independent
   (`out_data = mem[head]`, `out_valid = count ≠ 0`), i.e. a Moore instance of
   the Mealy template. `out_data` is gated to `none` when `count = 0`; the RTL
   value `mem[head]` on an empty FIFO is a don't-care (`out_valid = 0`), and the
   gating is part of the specification, not a weakening of a claimed equality.
8. **New (co-sim scope).** The default testbench is `DEPTH=4` only (41 checks).
   The non-power-of-two evidence is the `DEPTH=3` randomized run recorded in
   `docs/rtl_link_plan.md` §8.6; Stage 3 adds a `DEPTH=3` co-sim case in the
   testbench rather than claiming the default covers it.

## 5. Frozen contract summary

Module `SilicaMine.Spec.RtlSyncFifo` (new), importing the frozen
`SilicaMine.Protocol.SyncFifo`, the new frozen template
`SilicaMine.Spec.Rtl` (`Rtl`, `Rtl.run`, `Rtl.obs`; Mealy `out : σ → ι → ο`),
and `SilicaMine.Core.Circuit`.

```lean
structure RtlFifoState (α : Type) (N : Nat) where
  head  : Nat
  tail  : Nat
  count : Nat
  mem   : Fin (fifoDepth N) → α

def rtlFifoWrap (N : Nat) (p : Nat) : Nat :=
  if p = fifoDepth N - 1 then 0 else p + 1

def rtlFifoPush (N) (s) (i) : Bool := i.inValid && decide (s.count < fifoDepth N)
def rtlFifoPop  (N) (s) (i) : Bool := i.outReady && decide (0 < s.count)

/-- Nonblocking `always_ff` with `rst_n` deasserted.  The memory write, the
    pointer wrap and the count update all read the *old* state. -/
def rtlFifoStep (N) (s) (i) : RtlFifoState α N :=
  let push := rtlFifoPush N s i
  let pop  := rtlFifoPop N s i
  { head  := if pop  then rtlFifoWrap N s.head else s.head
    tail  := if push then rtlFifoWrap N s.tail else s.tail
    count := if push && !pop then s.count + 1
             else if pop && !push then s.count - 1 else s.count
    mem   := if push then
               if h : s.tail < fifoDepth N then
                 Function.update s.mem ⟨s.tail, h⟩ i.inData
               else s.mem
             else s.mem }

def rtlFifoAbs (N) (s) : List α :=
  List.ofFn (fun k : Fin s.count =>
    s.mem ⟨(s.head + k.val) % fifoDepth N,
           Nat.mod_lt _ (by unfold fifoDepth; omega)⟩)

def rtlFifoInv (N) (s) : Prop :=
  s.head < fifoDepth N ∧ s.tail < fifoDepth N ∧ s.count ≤ fifoDepth N ∧
    s.tail = (s.head + s.count) % fifoDepth N

/-- Moore instance of the Mealy template: `i` is ignored.  `outData` is
    `some (mem head)` when `0 < count` and `none` when `count = 0`. -/
def rtlFifoOut  (N) (s) (_i : FifoInput α) : FifoOutput α
def rtlFifoInit [Inhabited α] (N) : RtlFifoState α N
def rtlFifoCircuit [Inhabited α] (N) : Rtl (RtlFifoState α N) (FifoInput α) (FifoOutput α)
def rtlFifoRun [Inhabited α] (N) (inp : Nat → FifoInput α) : Nat → RtlFifoState α N :=
  (rtlFifoCircuit N).run inp
```

**Headline (contract theorem).**

```lean
theorem rtlFifo_one_step (N : Nat) (s : RtlFifoState α N)
    (i : FifoInput α) (h : rtlFifoInv N s) :
    rtlFifoAbs N (rtlFifoStep N s i) = fifoStep N (rtlFifoAbs N s) i

theorem rtlFifo_trace [Inhabited α] (N : Nat) (inp : Nat → FifoInput α) (t : Nat) :
    rtlFifoAbs N (rtlFifoRun N inp t) = (fifoCircuit N α).run inp t

theorem rtlFifo_out_eq (N : Nat) (s : RtlFifoState α N)
    (i : FifoInput α) (h : rtlFifoInv N s) :
    rtlFifoOut N s i = fifoOut N (rtlFifoAbs N s)
```

**Supporting lemmas.**

```lean
theorem rtlFifo_wrap_eq    (D p : Nat) (hD : 0 < D) (hp : p < D) :
    (if p = D - 1 then 0 else p + 1) = (p + 1) % D
theorem rtlFifo_wrap_lt    (D p : Nat) (hD : 0 < D) (hp : p < D) :
    (if p = D - 1 then 0 else p + 1) < D
theorem rtlFifo_ptrW_spec  (D : Nat) (hD : 0 < D) :
    D - 1 < 2 ^ max 1 (Nat.clog 2 D)          -- PTR_W = max 1 (clog2 D)
theorem rtlFifo_countW_spec (D : Nat) :
    D < 2 ^ Nat.clog 2 (D + 1)                -- COUNT_W = clog2 (D+1)
theorem rtlFifo_inv_init   [Inhabited α] (N : Nat) : rtlFifoInv N (rtlFifoInit)
theorem rtlFifo_inv_step   (N) (s) (i) :
    rtlFifoInv N s → rtlFifoInv N (rtlFifoStep N s i)
theorem rtlFifoAbs_init    [Inhabited α] (N : Nat) :
    rtlFifoAbs N rtlFifoInit = ([] : List α)
```

**Transfer of `Protocol.SyncFifo` (10 of 12).**

| # | Abstract theorem | RTL theorem | Notes |
| --- | --- | --- | --- |
| 1 | `fifoCircuit_next` | — | `rfl`; definitional, nothing to transport |
| 2 | `fifoStep_length_le` | — | internal bound used by `fifo_inv_step`; subsumed by `rtlFifo_inv_step` |
| 3 | `fifo_inv_init` | `rtlFifo_inv_init` (+ `rtlFifoAbs_init`) | |
| 4 | `fifo_inv_step` | `rtlFifo_inv_step` | needs all four conjuncts |
| 5 | `fifo_inv_holds` | `rtlFifo_inv_holds` | via `Rtl.trace`/induction |
| 6 | `fifo_reset_safe` | `rtlFifo_reset_safe` | cycle 0 only; no reset sequence |
| 7 | `fifoStep_output_stable` | `rtlFifoStep_output_stable` | state-level; uses no-clobber `head ≠ tail` |
| 8 | `fifo_output_stable` | `rtlFifo_output_stable` | trajectory-level |
| 9 | `fifo_step_queue_eq` | `rtlFifo_step_queue_eq` | with `rtlFifoInStep`/`rtlFifoOutStep` |
| 10 | `fifo_data_integrity` | `rtlFifo_data_integrity` | |
| 11 | `fifo_bounded_occupancy` | `rtlFifo_bounded_occupancy` | `abs.length = count ≤ D` |
| 12 | `fifo_outValid_iff` | `rtlFifo_outValid_iff` | unconditional (`abs.length = count`) |

## 6. Non-claims

- **No `$clog2` semantics.** The only width statements are
  `rtlFifo_ptrW_spec` and `rtlFifo_countW_spec`; no claim about how a synthesis
  tool implements `$clog2`, and no claim about `DEPTH` larger than the RTL
  literal widths.
- **No reset sequence.** `rtlFifoInit` is the post-reset state; the asynchronous
  `rst_n` transition and reset timing are outside the model. “Reset safety” is
  only the cycle-0 output fact transported from the abstract FIFO.
- **No timing or latency claim.** No `LatencyRefines`, no cycle count, no
  throughput/occupancy-vs-time bound.
- **No FWFT/bypass.** The reference RTL has no input-to-output bypass path; the
  model has none. “Show-ahead” reading of `out_data = mem[head]` is not claimed
  as a FWFT protocol feature.
- **No synthesis claim.** `rtl/sync_fifo.sv` is a reference implementation; its
  synthesizability is assumed, not proved.
- **Non-power-of-two `DEPTH`.** The trace theorem is stated for every `N`, so it
  covers non-power-of-two depths; the only depth-specific content is the wrap
  lemma `comparison wrap = % DEPTH`. No claim about `$clog2` rounding, memory
  sizing or timing for such depths.
- **TCB.** `rtl/sync_fifo.sv` → `rtlFifoStep` is a **manual transcription**.
  `scripts/rtl_cosim.py --case sync_fifo` (41/41 at `DEPTH=4`) is evidence
  against transcription errors, not a proof of the SystemVerilog ↔ Lean
  correspondence. The reference RTL is kept in `rtl/` and the transcription is
  documented in `docs/rtl_correspondence.md`; M3.5 (`SV → Yosys JSON → Lean
  Rtl`) is the planned TCB reduction (`docs/rtl_link_plan.md` §8.6).
- **No claim that `Protocol.SyncFifo` is new.** It is the frozen abstract
  target. The `fifoCircuit_next` / `fifoStep_length_le` gaps above are not
  additional claims.
- **No claim about unreachable RTL states beyond `inv`.** Theorems that mention
  `abs` of a non-invariant state are total but not claimed to be the queue.

## 7. Falsifier and kill criterion

**Falsifier (checked at G1/G3).** The claim is withdrawn if any of the
following holds:

1. `rtlFifo_one_step` needs `DEPTH = 2^PTR_W` (it must not: the model uses the
   comparison wrap and the only width facts are the two `clog` lemmas).
2. The one-step proof needs the full memory/list equality rather than the
   `Fin D → α` update plus the four invariant clauses (i.e. the pointer
   reasoning disappears into a `List` extensionality swamp with no reusable
   lemma).
3. A prior artifact is found that defines an `abs` from a pointer/memory FIFO
   RTL to a separately proved list FIFO and transports a property library
   (then re-scope to the front-end and kill the link claim).
4. The `DEPTH = 1` case breaks the model (`PTR_W = 1`, `D-1 = 0`); it must be
   covered by the same statements, not a special case.

**Kill criterion.** Stop and recommend kill if:

- the invariant does not close with 4 clauses and instead has to encode the
  whole queue contents (then `abs` is doing no work), **or**
- non-power-of-two `DEPTH` breaks `one_step` beyond the wrap lemma (would
  contradict the §8.6 co-sim and mean the transcription is wrong), **or**
- an existing Rtl2lean/Fjfj artifact already provides this exact link.

**Not a kill trigger:** `count ≤ D` is redundant as a *theorem hypothesis*
(the `push` gate already bounds reachable states), but it is part of the frozen
interface invariant. It is not usable as a mutant target because all theorems
are invariant-relative (see §4 item 5); this is a mutation-design detail, not a
reason to weaken the contract.

## 8. Feasibility evidence (Lean 4.36, Mathlib v4.36.0)

Probes under `/tmp/opencode/sync-fifo-rtl/` (`Probe.lean`, `Probe2.lean`,
`Probe3.lean`) were typechecked with `lake env lean` (no project build).
`Probe2.lean` proves both wrap lemmas exactly as stated in the contract
(`by_cases` plus `Nat.mod_self` / `Nat.mod_eq_of_lt`). `Probe3.lean` confirms
the width lemmas and the `#check` output below; its only error is in a scratch
helper for the `D = 1` branch of `(h + (c+1)) % 1`, fixed by rewriting with
`Nat.mod_one` (that helper is not a contract lemma). The `#check` output fixes
the exact names used by the contract:

```
@Nat.le_pow_clog : ∀ {b : ℕ}, 1 < b → ∀ (x : ℕ), x ≤ b ^ Nat.clog b x
Nat.clog         : ℕ → ℕ → ℕ
Nat.add_mod      : ∀ (a b n : ℕ), (a + b) % n = (a % n + b % n) % n
@Nat.mod_eq_of_lt : ∀ {a b : ℕ}, a < b → a % b = a
Nat.mod_lt       : ∀ (x : ℕ) {y : ℕ}, 0 < y → x % y < y
Nat.mod_self     : ∀ (n : ℕ), n % n = 0
@List.ofFn       : {α : Type u_1} → {n : ℕ} → (Fin n → α) → List α
@List.length_ofFn : ∀ {n : ℕ} {α : Type u_1} {f : Fin n → α}, (List.ofFn f).length = n
@List.getElem_ofFn : ∀ {n} {α} {i : ℕ} {f : Fin n → α} (h : i < (List.ofFn f).length),
                     (List.ofFn f)[i] = f ⟨i, ⋯⟩
@List.getElem_append : ∀ {α} {l₁ l₂ : List α} {i : ℕ} (h : i < (l₁ ++ l₂).length),
                     (l₁ ++ l₂)[i] = if h' : i < l₁.length then l₁[i] else l₂[i - l₁.length]
@List.getElem_tail : ∀ {α} {l : List α} {i : ℕ} (h : i < l.tail.length), l.tail[i] = l[i + 1]
```

`Nat.clog` is the right name (Mathlib `Data/Nat/Log.lean`); there is no need
for `Nat.log2`. For the width lemmas, `Nat.le_pow_clog` has an implicit base
(`b := 2`, confirmed by `#check`) and
`Nat.pow_le_pow_right : n > 0 → i ≤ j → n^i ≤ n^j` (also confirmed by `#check`);
`omega` then closes both. The statements include the `D = 1` corner (`N = 0`,
`PTR_W = max 1 0 = 1`, `D - 1 = 0 < 2`); no separate case split is needed. The
list layer reduces to three reusable identities, all with confirmed names:
`List.ofFn` length/entry (`length_ofFn`, `getElem_ofFn`), append/tail entry
(`getElem_append`, `getElem_tail`), and `Nat.add_mod` for the next-state tail
equation. This is the same proof shape as V0, with one additional shift lemma
for `abs` under `head := head + 1`.

**Reference RTL evidence.** `python3 scripts/rtl_cosim.py --case sync_fifo`
reports `41/41 checks PASS` (fill, overflow rejection, drain order, overlap,
reset) on iverilog 12.0 at `DEPTH=4`. The `DEPTH=3` randomized check is recorded
in `docs/rtl_link_plan.md` §8.6.

## 9. Decision

**Proceed to Stage 3 (`stage:3-mining`).** G0 passes:

- the classification is `REFORMALIZATION + artifact`, with no duplicate;
- the prior art is API-checked and the exact gap is “independent list model +
  10-theorem transfer”, not “RTL FIFO verification”;
- the contract is frozen in `research/tasks/sync-fifo-rtl/contract.json` with a
  concrete vacuity witness, three killed mutants with named targets, the axiom
  whitelist, a cross-check, and a budget;
- the Lean names and the two wrap lemmas are typechecked in this Mathlib
  version;
- the main risk (non-power-of-two wrap) is already covered by the reference
  co-sim and by the comparison-form model.

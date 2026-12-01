# Blueprint: `fifo-depth-harness` (F3b — sampled `DEPTH ∈ {2,3,4}`, `DATA_W = 1`)

## Goal

Validate, in the kernel, the Yosys 0.33 images of `rtl/sync_fifo.sv` at
`DEPTH ∈ {2,3,4}` (so Lean `N = DEPTH - 1 ∈ {1,2,3}`) and `DATA_W = 1`
against the independently written `Spec/RtlSyncFifo`, **one depth at a time**,
and prove the one hand lemma that explains the boundary: the BitVec-styled
schema is the `Nat` model exactly at `DEPTH = 2^k`.

Deliverables, in order of importance:

1. the **claim boundary** (no `∀ DEPTH` for the generated model), enforced by
   the artefacts;
2. the **table** `{fifoD2_step, fifoD3_step (inv), fifoD4_step}` plus
   `init`/`reset`/`out` for each depth, each a kernel-checked exhaustive check;
3. the **schema lemma** `fifoSchema_step_pow2` and its `DEPTH = 3` failure
   witness;
4. the **emitter extension** `--depth` with the one-hot read rule `L10'`.

## Non-goals

No theorem about the generated model at a symbolic `DEPTH` (impossible as
stated: one JSON per depth).  No new FIFO theorem (`RtlSyncFifo` is `∀ N α`;
everything here is an instantiation).  No width axis (`W = 1`; F3a owns `W`).
No `DEPTH = 8` (`decide` is ~8 h).  No `native_decide`/`bv_decide`/external
solver.  No hand-edited generated file.  No synthesis, timing or SV-conformance
claim.  Yosys is trusted.

## Artefacts

| Path | Kind | Contents |
| --- | --- | --- |
| `data/manifest.json` | input, frozen | three members + sha256 + tool/pipeline + per-depth cell inventory, `PTR_W`, `COUNT_W`, read `$pmux` `S_WIDTH`, `pointer_space_is_covered`, and the `DEPTH = 8` exclusion with its cell count |
| `data/fifo_d{2,3,4}_w1.json` | input, frozen | Yosys 0.33 images, 28/39/45 cells, byte-reproducible |
| `scripts/yosys_to_lean.py` | tool, frozen at G3 | new `--depth D` (`D ∈ {2,3,4}`) monomorphic path for the fifo block: `L12'`, netlist-derived state widths, `L9` over every word, `L10'` one-hot read, `--check` |
| `SilicaMine/Spec/Gen/FifoD{2,3,4}.lean` | generated, no hand edits | namespace `SilicaMine.Spec.FifoD{2,3,4}`: `GState`, `step`, `out`, `init` at `BitVec 1` |
| `SilicaMine/Spec/FifoDepthSchema.lean` | hand, frozen at G3 | `ptrW`, `cntW`, `SState`, `sStep`, `sToRtl`, `ptrWrap_toNat`, count `toNat` lemmas, `fifoSchema_step_pow2`, `fifoSchema_step_fails_d3` |
| `SilicaMine/Spec/FifoDepthLink.lean` | bridge, frozen at G3 | `toRtl2/3/4`, local `DecidableEq (RtlFifoState (BitVec 1) N)`, the twelve table theorems, `anyInput` |
| `checks/d{2,3,4}.lean` | runner input | restate the row as `example`s, print one JSON line, used by CI so a slow row can be sharded |
| `scripts/fifo_depth_check.py` | runner | drives `lake env lean` per depth with timeouts, re-runs `--check --depth D`, refuses `D = 8` |
| `audit/vacuity.lean` | G4 | concrete `DEPTH = 2/3` states with non-empty memory, full/empty, the `p = 3` witness |
| `audit/mutants/*.lean` | G4 | 4 mutants + reviewer `indep_drop_inv_d3`, all must fail |
| `scripts/crosscheck/fifo-depth-harness.py` | G4 | independent SV re-implementation + JSON interpretation over the **whole** state space at each depth + saboteurs |

## Frozen emitted model (the target text)

`DEPTH = 4` (the `--depth 4` output; `D = 2`/`3` are identical with the widths
and numerals substituted):

```lean
namespace SilicaMine.Spec.FifoD4

structure GState where
  head : BitVec 2
  tail : BitVec 2
  count : BitVec 3
  mem : Fin (fifoDepth 3) → BitVec 1     -- fifoDepth 3 = 4

def step (s : GState) (rst_n : Bool) (i : FifoInput (BitVec 1)) : GState :=
  let push := i.inValid && decide (s.count.toNat < 4)
  let pop := i.outReady && decide (0 < s.count.toNat)
  { head := if rst_n then
        (if pop then (if s.head = 3 then 0 else s.head + 1) else s.head) else 0,
    tail := if rst_n then
        (if push then (if s.tail = 3 then 0 else s.tail + 1) else s.tail) else 0,
    count := if rst_n then
        (if push && !pop then s.count + 1
         else if pop && !push then s.count - 1 else s.count) else 0,
    mem := if rst_n && push then
        Function.update s.mem ⟨s.tail.toNat % 4, by simp [fifoDepth]⟩ i.inData
      else s.mem }

def out (s : GState) : FifoOutput (BitVec 1) :=
  { outValid := decide (0 < s.count.toNat)
    outData := if decide (0 < s.count.toNat) then
        some (s.mem ⟨s.head.toNat % 4, by simp [fifoDepth]⟩) else none
    inReady := decide (s.count.toNat < 4) }

def init : GState := { head := 0, tail := 0, count := 0, mem := fun _ => 0 }

end SilicaMine.Spec.FifoD4
```

The exact relational style (nested `if`s, `BitVec` numerals, `decide`) is fixed
by the emitter; the blueprint pins the *terms*, and `--check` pins the bytes.
The `count` update must be the `push && !pop` / `pop && !push` shape (the
netlist's `unique case`), the pointers the `== DEPTH-1` comparison, the read
`head.toNat % DEPTH`, and the memory `Function.update` at `tail.toNat % DEPTH`
gated by `rst_n && push`.

## Lemma DAG

```
                        (frozen, ∀N α)
              Spec/RtlSyncFifo  ───────────────┐
                                                │  instantiate N = D-1, α = BitVec 1
  ┌─────────────────────────────────────────────┘
  │
  ├── T1  fifoSchema_step_pow2  (hand proof, ∀k≥1, fifoDepth N = 2^k)
  │      ├── L1  ptrWrap_toNat      (BitVec comparison wrap = Nat wrap at 2^k)
  │      ├── L2  count_add_toNat    (c.toNat < D → (c+1).toNat = c.toNat+1)
  │      ├── L3  count_sub_toNat    (0 < c.toNat → (c-1).toNat = c.toNat-1)
  │      └── L4  sStep = rtlFifoStep, 4 push/pop branches (+ mem by rfl)
  │
  ├── T2  fifoSchema_step_fails_d3   (concrete p = 3 witness; decide)
  │
  ├── T3  fifoD4_step   (decide, 16384 pairs, no inv)      ← headline
  ├── T4  fifoD3_step   (decide, 4096 pairs, rtlFifoInv 2)
  ├── T5  fifoD2_step   (decide, 512 pairs; calibration row)
  ├── T6  fifoD{2,3,4}_{init,reset}  (rfl / simp)
  └── T7  fifoD{2,3,4}_out  (decide; D=3 under inv, D=2/4 unconditional)
```

Proof shapes:

* **L1** `ptrWrap_toNat` is kernel-checked in the probe.  Statement keeps the
  width `ptrW (fifoDepth N)` (do **not** rewrite the type through `fifoDepth N =
  2^k`; carry `2 ^ ptrW (fifoDepth N) = 2^k` and `fifoDepth N - 1 = 2^k - 1` as
  Nat facts).  Cases on `p = ofNat …`; the non-max case needs
  `p.toNat + 1 < 2 ^ ptrW (fifoDepth N)`.
* **L2/L3** kernel-checked in the probe; `BitVec.toNat_add`,
  `BitVec.toNat_sub_of_not_usubOverflow`, `BitVec.toNat_one`,
  `rtlFifo_countW_spec`.
* **L4** `obtain ⟨h,t,c,m⟩`, `obtain ⟨iv,_,ory⟩`; `simp only [sStep, sToRtl,
  rtlFifoStep, rtlFifoPush, rtlFifoPop]`; four push/pop branches; in each, the
  head/tail fields by L1, the count field by L2/L3 with the guard facts, the
  memory field by `rfl` (both sides are the same `Function.update` at
  `⟨tail.toNat % D, _⟩`).  `sameState` is structure equality, so close with
  `rfl` after the four field rewrites.  **Do not** try `decide` here: the
  theorem is `∀ k`, and `k` is not finitely enumerable.
* **T2** `decide` on the closed witness (state `head = tail = 3, count = 0`,
  input `⟨true, 0, false⟩`); the difference is the `tail` field (`0` vs `4`).
* **T3/T4/T5** `decide` after `revert` over `s` and the three input fields.
  Needs the local `DecidableEq (RtlFifoState (BitVec 1) N)`
  (`decidable_of_iff` over the four fields, `cases a <;> cases b <;> simp`).
  `maxHeartbeats 0` in the link module; no `native_decide`.
* **T6** `rfl` for `init` (`mem := fun _ => 0` on both sides); `simp` for
  `reset` (`$dff` words hold, `$adff` words clear).
* **T7** `decide`; the generated `out` is `mem ⟨head.toNat % D⟩`, and
  `rtlFifoOut` is the same read gated by `0 < count`.  At `D = 2,4` the
  hypothesis `head < D` is automatic (`BitVec.isLt`); at `D = 3` it comes from
  `rtlFifoInv 2`.  The input argument of `rtlFifoOut` is a phantom, so
  `anyInput` is the full statement.

## Work plan and gates

| Gate | Work | Exit |
| --- | --- | --- |
| G0 | this bundle | ledger row, contract lint 0 |
| G1 | freeze spans, hashes; `definitions_frozen` populated | G0 doc + contract |
| G2 | `sketches/Skeleton.lean` with the 14 signatures, `lake env lean`, `set_option autoImplicit false` | typechecks |
| G3a | emitter `--depth` (`L12'`, widths, `L10'`, `--check`) and the three generated files | three `--check` runs byte-identical; F3a `--check`/`--check-family` still 0 |
| G3b | `FifoDepthSchema` (L1-L4, T1, T2) | `lake build` green, no `sorry` |
| G3c | `FifoDepthLink` (T3-T7) in increasing cost order `D2 → D3 → D4` | `lake build` green; D4 measured, not guessed |
| G3d | `checks/d{2,3,4}.lean` + `scripts/fifo_depth_check.py` + CI job | runner exits 0 with the depth set printed |
| G4 | vacuity, 4 mutants + `indep_drop_inv_d3`, crosscheck, `#print axioms` | `audit_runner.py research/tasks/fifo-depth-harness` exits 0 |
| G5 | imports in `SilicaMine.lean`, `scripts/check_axioms.lean`, `verify.sh`, ledgers, dashboard | `bash scripts/verify.sh` exits 0 |

## Risks and mitigations

1. **`decide` at `D = 4` is the critical path.**  Measure one input first
   (27.5 s user), then all eight (measured: 151 s user / 251 s wall, exit 0).  If wall time or memory is worse in CI,
   shard into eight per-input `example`s (independent), or drop to a fixed input
   set if the contract is amended at G3 (it should not be).
2. **`L10'` is the emitter risk.**  The read `$pmux` at `D = 3` has a live `x`
   default, so the rule must totalize (`% D`) *and* record the cover flag; the
   fallback is a dedicated `scripts/fifo_depth_emit.py` with the same four
   rules.  Never hand-edit a generated file.
3. **The schema proof could stall on `BitVec` rewriting.**  The probe already
   found the failure mode (dependent rewrite) and the fix (Nat facts).  Budget
   one round; if L4 resists, split it into four field lemmas.
4. **`inv` at `D = 3` must not be strengthened.**  Use exactly
   `rtlFifoInv 2`; the theorem is a full-state statement over the invariant.
5. **Do not let F3a drift.**  The width-symbolic path and both F3a modules are
   byte-checked by CI; a non-zero diff is a hard failure, not a rebase.

## Audit plan (G4)

* **Vacuity** `audit/vacuity.lean`: `D = 3` states with a non-empty memory
  (`mem = [1,2,5]`, `head = 2` → `some 5`), a push at `tail = 2` wrapping to
  `0`, the full state `count = 3` (`inReady = false`), a pop from full, `init`
  satisfying `rtlFifoInv 2`, and the `head = tail = 3` state that violates the
  inv-free equality.  `D = 2` analogues cover both words and the 1-bit wrap.
* **Mutants** (each a file that must fail): `mutant_read_head_plus_one`,
  `mutant_write_tail_plus_one`, `mutant_push_ignores_full`,
  `mutant_count_width_one`; the reviewer adds `indep_drop_inv_d3`.
* **Crosscheck**: from-scratch SV semantics in Python, JSON interpretation over
  the whole state space at each depth (512/4096/16384 pairs), the cover
  predicate `D = 2^PTR_W`, emitted-text assertions (`head.toNat % D`, width
  literals, reset hold), and four sabotage runs.
* **Axioms**: `[propext, Classical.choice, Quot.sound]`; grep guard for
  `native_decide`, `bv_decide`, `Lean.ofReduceBool`, `sorry`, `admit`, `axiom`.

## Budget

`max_rounds 12`, `max_wall_min 240`.  The dominant cost is the `D = 4` kernel
evaluation (151 s user per full run, so at most ~20 runs in budget); the emitter
work is the dominant *human* risk, hence the 60-minute fallback in
`contract.emitter.fallback`.

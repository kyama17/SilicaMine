# Blueprint: `sync-fifo-rtl`

## Goal

Link the reference RTL `rtl/sync_fifo.sv` to the frozen abstract model
`Protocol.SyncFifo` (a list-based queue with `fifoStep`/`fifoOut`/
`fifoCircuit`), and transport the abstract interface theorems to the RTL
trajectory through a one-step simulation under a reachability invariant.

The contribution is the **link** (`abs`, `inv`, one-step, trace) and the
**transfer**, not the abstract FIFO (already proved) and not the RTL itself
(already co-simulated). The SystemVerilog-to-model transcription stays in the
TCB.

Scope: one clock, 2-state, reset already deasserted, no X/Z, no delays, no
hierarchy, no synthesis. `DEPTH` is arbitrary (`N + 1`); the wrap is the RTL's
comparison wrap, not a truncation to `2^PTR_W`.

## Frozen definitions

`SilicaMine/Spec/Rtl.lean` (new; the V1 template from `docs/rtl_link_plan.md`
§3, Mealy output):

```lean
structure Rtl (σ ι ο : Type) where
  init : σ
  step : σ → ι → σ
  out  : σ → ι → ο          -- Mealy; `fun s _ => o s` is the Moore special case
  inv  : σ → Prop

def Rtl.run (R : Rtl σ ι ο) (inp : Nat → ι) : Nat → σ
def Rtl.obs (R : Rtl σ ι ο) (inp : Nat → ι) (t : Nat) : ο
```

`SilicaMine/Spec/RtlSyncFifo.lean` (new; the V1-b instance). It imports
`SilicaMine.Protocol.SyncFifo` (frozen) and `SilicaMine.Spec.Rtl` (frozen).
`D := fifoDepth N = N + 1`; Lean `N = DEPTH - 1`.

```lean
structure RtlFifoState (α : Type) (N : Nat) where
  head  : Nat                      -- PTR_W-bit `head_q`
  tail  : Nat                      -- PTR_W-bit `tail_q`
  count : Nat                      -- COUNT_W-bit `count_q`
  mem   : Fin (fifoDepth N) → α    -- `mem[0:DEPTH-1]`

def rtlFifoWrap (N : Nat) (p : Nat) : Nat :=
  if p = fifoDepth N - 1 then 0 else p + 1

def rtlFifoPush (N) (s) (i) : Bool := i.inValid && decide (s.count < fifoDepth N)
def rtlFifoPop  (N) (s) (i) : Bool := i.outReady && decide (0 < s.count)

def rtlFifoStep (N) (s) (i) : RtlFifoState α N
def rtlFifoAbs  (N) (s) : List α
def rtlFifoInv  (N) (s) : Prop
def rtlFifoOut  (N) (s) (i) : FifoOutput α       -- i unused (Moore instance)
def rtlFifoInit [Inhabited α] (N) : RtlFifoState α N
def rtlFifoCircuit [Inhabited α] (N) : Rtl (RtlFifoState α N) (FifoInput α) (FifoOutput α)
def rtlFifoRun  [Inhabited α] (N) (inp) : Nat → RtlFifoState α N :=
  (rtlFifoCircuit N).run inp
```

`rtlFifoStep` is the nonblocking `always_ff` body: the memory write, both
pointer wraps and the count update read the **old** state.

```lean
rtlFifoAbstract s :=
  List.ofFn (fun k : Fin s.count =>
    s.mem ⟨(s.head + k.val) % fifoDepth N, Nat.mod_lt _ (by unfold fifoDepth; omega)⟩)

rtlFifoInv s :=
  s.head < fifoDepth N ∧ s.tail < fifoDepth N ∧ s.count ≤ fifoDepth N ∧
    s.tail = (s.head + s.count) % fifoDepth N
```

`rtlFifoOut` is Moore-shaped: `outValid = decide (0 < count)`,
`inReady = decide (count < D)`, `outData = some (mem head)` if `0 < count` and
`head < D`, else `none`.

## Lemma DAG (leaf first)

```
L0 arithmetic / width
 ├─ rtlFifo_wrap_eq      comparison wrap = (p+1) % D          (0 < D, p < D)
 ├─ rtlFifo_wrap_lt      comparison wrap < D
 ├─ rtlFifo_ptrW_spec    D-1 < 2 ^ max 1 (clog 2 D)            (PTR_W)
 └─ rtlFifo_countW_spec  D   < 2 ^ clog 2 (D+1)                (COUNT_W)

L1 init
 ├─ rtlFifoAbs_init      abs init = []
 └─ rtlFifo_inv_init     inv init

L2 list layer (the only new proof work relative to V0)
 ├─ rtlFifoAbs_length    (abs s).length = s.count                (unconditional)
 ├─ rtlFifoAbs_get       (abs s)[k] = mem ⟨(head+k) % D⟩         (k < count)
 ├─ rtlFifoAbs_inj       k < D → l < D → (head+k)%D = (head+l)%D → k = l
 ├─ rtlFifoMem_update_ne update at tail leaves every head+i (i < count) alone
 ├─ rtlFifoAbs_tail      abs (pop-only state) = (abs s).tail
 ├─ rtlFifoAbs_snoc      abs (push-only state) = abs s ++ [data]
 └─ rtlFifoAbs_both      abs (push+pop state)  = (abs s).tail ++ [data]

L3 gating agreement
 ├─ rtlFifo_push_eq      rtlFifoPush = fifoPush N (abs s)        (uses length)
 └─ rtlFifo_pop_eq       rtlFifoPop  = fifoPop (abs s)

L4 invariant step
 └─ rtlFifo_inv_step     inv s → inv (step s i)                 (4 cases + wrap arithmetic)

L5 one-step
 └─ rtlFifo_one_step     inv s → abs (step s i) = fifoStep N (abs s) i
                          (cases on push/pop; L2/L3)

L6 trace / output
 ├─ rtlFifo_trace        abs (run inp t) = (fifoCircuit N α).run inp t
 ├─ rtlFifo_out_eq       inv s → rtlFifoOut s i = fifoOut N (abs s)
 ├─ rtlFifo_obs_eq       rtlFifoCircuit.obs inp t = (fifoCircuit N α).eval inp t
 └─ rtlFifo_inv_holds    inv (run inp t)

L7 RTL-level conservation
 ├─ rtlFifoInStep / rtlFifoOutStep (read push/pop and the memory head directly)
 ├─ rtlFifoInStep_eq / rtlFifoOutStep_eq
 └─ rtlFifo_step_queue_eq  outStep ++ abs (step) = abs s ++ inStep

L8 transfer
 └─ T1…T10 (table below)
```

### The three list identities in detail

Let `f(k) := s.mem ⟨(h+k) % D⟩`, so `abs s = List.ofFn f` with `Fin count`.

- **Pop only** (`pop = true`, `push = false`): `head' = wrap h = (h+1) % D`,
  `tail' = tail`, `count' = count-1`, `mem' = mem`. Then
  `abs s' = List.ofFn (fun k : Fin (count-1) => f (k+1)) = (abs s).tail`.
  Use `List.ext_getElem`, `List.getElem_tail`, `List.getElem_ofFn`, and
  `Nat.add_assoc` for `(h + 1 + k) % D = (h + (k+1)) % D`.
- **Push only** (`push = true`, `pop = false`): `count < D`, `tail = (h+count)%D`,
  `head' = head`, `tail' = (tail+1)%D`, `count' = count+1`,
  `mem' = update mem ⟨tail,_⟩ data`. Then `abs s' = (abs s) ++ [data]`.
  If `count = 0` this is `[] ++ [data]` and the updated cell is `tail = h`.
  If `count > 0`, then `count < D` and `k < D` for every `k < count`. For such
  `k`, `(h+k)%D ≠ tail = (h+count)%D` by `rtlFifoAbs_inj` applied to `k` and
  `count` (both `< D`); otherwise `k = count`, contradicting `k < count`. The
  last entry `k = count` is `(h+count)%D = tail`, which is the updated cell.
- **Push + pop**: `count < D` (push) and `0 < count` (pop),
  `head' = (h+1)%D`, `tail' = (tail+1)%D`, `count' = count`,
  `mem' = update mem ⟨tail,_⟩ data`. Then
  `abs s' = (abs s).tail ++ [data]`; the new last index is
  `(h+1+(count-1))%D = tail`, again the updated cell.

**Key arithmetic lemma** `rtlFifoAbs_inj`. `k < D`, `l < D`,
`(h+k)%D = (h+l)%D` and `h < D` imply `k = l`. Route A:
`Nat.ModEq` (`heq` is `head+k ≡ head+l [MOD D]`), cancel `head` with
`Nat.ModEq.add_left_cancel`, then `Nat.ModEq.eq_of_lt_of_lt` with `k,l < D`.
Route B (fallback): both `h+k` and `h+l` are `< 2D`, so equal residues mean
`h+k = h+l` or they differ by `D`; the latter contradicts `|k-l| < D`. The
probe `#check` list in `G0_novelty.md` §8 contains the names; Stage 3 confirms
the `Nat.ModEq` cancellation name before committing Route A.

**Memory no-clobber** (`rtlFifoStep_output_stable`): when `outReady = false` and
`0 < count`, a push may occur, so `mem'` updates cell `tail`. The head is
unchanged iff `tail ≠ head`. From `tail = (h+count)%D`, `0 < count` and
`count < D`, `tail = head` would give `count % D = 0`, hence `count = 0` or
`count = D`, both excluded. This is the one place where the `tail` equation is
used for an output theorem rather than for `one_step`.

## Which invariant clauses each transfer needs

| RTL theorem | `head < D` | `tail < D` | `count ≤ D` | `tail = (head+count)%D` | other |
| --- | --- | --- | --- | --- | --- |
| `rtlFifo_inv_init` | — | — | — | — | definitions |
| `rtlFifo_inv_step` | ✓ (wrap) | ✓ (wrap) | ✓ (count±1) | ✓ (wrap arithmetic) | `push → count < D`, `pop → 0 < count` |
| `rtlFifo_one_step` | ✓ | ✓ | ✓ | ✓ | L2 + L3 |
| `rtlFifo_trace` | via inv | via inv | via inv | via inv | induction |
| `rtlFifo_out_eq` | ✓ | — | — | — | `head % D = head` |
| `rtlFifo_reset_safe` | — | — | — | — | init |
| `rtlFifoStep_output_stable` | ✓ | ✓ | ✓ | ✓ | no-clobber `tail ≠ head` |
| `rtlFifo_output_stable` | via trace | via trace | via trace | via trace | abstract theorem |
| `rtlFifo_step_queue_eq` | ✓ | ✓ | ✓ | ✓ | L2/L3 + one-step |
| `rtlFifo_data_integrity` | via trace | via trace | via trace | via trace | abstract theorem |
| `rtlFifo_bounded_occupancy` | — | — | ✓ | — | `abs.length = count` |
| `rtlFifo_outValid_iff` | — | — | — | — | `abs.length = count` |

`count ≤ D` is redundant as a theorem hypothesis (the `push` gate bounds
reachable states, and the one-step equality even holds for `count > D`), but it
is the interface occupancy clause and the direct source of
`bounded_occupancy`. It is **not** usable as a mutant target: all theorems are
stated relative to `inv`, so weakening `inv` cannot falsify them (G0 §4 item 5).
The implementer mutant replaces the `push` gate `count < D` by `count ≤ D`
instead.

## Transfer list (10 of 12)

| Abstract | RTL | Method |
| --- | --- | --- |
| `fifo_inv_init` | `rtlFifo_inv_init` | `L1` |
| `fifo_inv_step` | `rtlFifo_inv_step` | `L4` |
| `fifo_inv_holds` | `rtlFifo_inv_holds` | `inv_init` + `inv_step` induction |
| `fifo_reset_safe` | `rtlFifo_reset_safe` | `L1` + `out_eq` at `t = 0` |
| `fifoStep_output_stable` | `rtlFifoStep_output_stable` | no-clobber + L2 |
| `fifo_output_stable` | `rtlFifo_output_stable` | abstract theorem + `trace` + `out_eq` |
| `fifo_step_queue_eq` | `rtlFifo_step_queue_eq` | L7 conservation |
| `fifo_data_integrity` | `rtlFifo_data_integrity` | L7 cumulative traces + abstract theorem |
| `fifo_bounded_occupancy` | `rtlFifo_bounded_occupancy` | `abs.length = count` + `inv` |
| `fifo_outValid_iff` | `rtlFifo_outValid_iff` | `abs.length = count` |

Not transported: `fifoCircuit_next` (`rfl`) and `fifoStep_length_le` (internal
bound, subsumed by `rtlFifo_inv_step`).

## Audit plan (G4)

- **Vacuity** `audit/vacuity.lean`: `N = 2` (`D = 3`), `α = Bool`,
  `mem k = (k.val == 0)`. Full state `head = 2, tail = 2, count = 3` satisfies
  `inv` and `abs = [mem 2, mem 0, mem 1] = [false, true, false]`. A pop gives
  `abs = [mem 0, mem 1] = [true, false]`; the init state gives
  `outData = none`; a push into the non-full state moves `data` to the tail
  cell. Both the one-step hypothesis and its conclusion are non-trivial.
- **Mutants** (must all fail `lake env lean`):
  1. `mutant_wrap.lean`: `wrap := (p+1) % 2^(max 1 (clog 2 D))`. Target
     `rtlFifo_inv_step`, `N = 2`, `head = 2`, `count = 2`, pop → `head' = 3`.
  2. `mutant_push_gate.lean`: `push := inValid && count ≤ D`. Target
     `rtlFifo_one_step`, `N = 1`, full state (`head = tail = 0`, `count = 2`),
     `inValid = true`, `out_ready = false`: the mutant accepts a beat
     (`count' = 3`) while `fifoStep` does not push.
  3. `mutant_empty_read.lean`: `outData := some (mem head)` even when
     `count = 0`. Target `rtlFifo_out_eq` at init: `fifoOut` gives `none`.
  - Not used: “drop `count ≤ D` from `inv`”. All theorems are
    invariant-relative, so the weaker predicate still satisfies them (G0 §4
    item 5); it is a specification weakening, not a behavioural mutant.
  - Reviewer-authored `indep_*.lean` (2 required at Stage 4): an `out_valid`
    source mutant (`outValid := count < D`) and a count-update mutant
    (increment on simultaneous push+pop, or swap the push-only/pop-only
    branches); both are killed by `rtlFifo_reset_safe` / `rtlFifo_out_eq` /
    `rtlFifo_one_step`.
- **Cross-check** `scripts/crosscheck/sync-fifo-rtl.py`: exact-integer
  reimplementation of `wrap`, `push`, `pop`, `count` and `mem` versus a Python
  `collections.deque`; random streams for `N ∈ {0,1,2,3,4,7}`; check
  `abs(rtl) == queue`, `tail == (head+count) % D`, `head,tail < D`,
  `count ≤ D` at every cycle. This is independent of Lean and catches “proof
  right, model not the claim”.
- **Faithfulness**: reverse-translate `rtlFifoStep`/`rtlFifoOut` to the
  `always_ff` block and combinational assigns; confirm `out_data` gating is the
  only intentional difference and that it is justified by `out_valid = 0`.
  Update `docs/rtl_correspondence.md` with a `sync_fifo` section (currently
  absent).
- **Co-sim**: extend `rtl/tb/tb_sync_fifo.sv` with a `DEPTH=3` case (two
  instances or a second testbench), then
  `python3 scripts/rtl_cosim.py --case sync_fifo` must pass.

## Stage 3 order (budget 10 rounds / 240 min)

1. `Spec/Rtl.lean`: `Rtl`, `run`, `obs`; typecheck alone.
2. `L0`: two wrap lemmas + two width lemmas (probe-proved already).
3. `L1`, `rtlFifoAbs_length`, `rtlFifoAbs_get`.
4. `rtlFifoAbs_inj` + `rtlFifoMem_update_ne`.
5. `L3` push/pop gating; `L4` `inv_step`.
6. `L5` one-step (the main case split).
7. `L6` trace + outputs + `inv_holds`.
8. `L7` conservation; `T1…T10` transfer.
9. Audit: vacuity, 3 mutants, cross-check; co-sim `DEPTH=3`.
10. Integration (`SilicaMine.lean`, `scripts/check_axioms.lean`), docs,
    `verify.sh`.

**Escalation**: if `rtlFifoAbs_inj` or `L5` stalls for 3 compile retries,
split by `count = 0`, `0 < count < D`, `count = D` and by the four
`push/pop` cases; the `count = D` slice has only `pop`/idle, so it is
independent of the push branch.

## Non-goals (same as the contract)

No reset sequence, no timing/latency, no FWFT bypass, no synthesis claim, no
`$clog2` implementation claim beyond the two width lemmas, no claim that
`Protocol.SyncFifo` is new, and no claim that co-simulation proves the
SystemVerilog ↔ Lean correspondence.

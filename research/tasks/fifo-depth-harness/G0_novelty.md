# G0 novelty check: `fifo-depth-harness` — sampled-`DEPTH` translation validation for the generated `sync_fifo` (F3b, re-scoped)

- Issue: [#34](https://github.com/kyama17/SilicaMine/issues/34) (`[theme] sync_fifo の記号 DEPTH`)
- Stage 1 survey: [issue comment 7309791104](https://github.com/kyama17/SilicaMine/issues/34#issuecomment-7309791104)
- Follow-up of: #32 / `research/tasks/yosys-fifo-param` (F3a: `DEPTH = 2`, symbolic `DATA_W`)
- Depends on: `research/tasks/sync-fifo-rtl` (#17), `Spec/RtlSyncFifo` (`∀ N α`)
- Date: 2026-12-01

---

## 1. Verdict

**`REFORMALIZATION`, artifact/engineering only. Proceed to Stage 3 as a
translation-validation harness, not as a theorem about symbolic `DEPTH`.**

The issue asked whether one can prove something about the *generated* model at a
symbolic `DEPTH`.  The answer is no, and the reason is structural, not a
limitation of Lean: a generated model is one finite Yosys JSON per `(DEPTH,
DATA_W)` pair, so `∀ DEPTH` cannot be quantified over it.  All `∀`-depth
content that exists is already in the hand-written `Spec/RtlSyncFifo`
(`∀ N α`), and every FIFO property at a concrete depth is a *re-instantiation*
of it at `N = DEPTH - 1`, `α = BitVec 1`.  The only genuinely new statements are

1. a **transcription lemma** for the BitVec-shaped schema, conditional on
   `DEPTH = 2^k` (the only regime where the netlist's pointer space is total),
   plus its **failure witness at `DEPTH = 3`**;
2. a **checked table** — `DEPTH ∈ {2,3,4}` at `DATA_W = 1` — that the emitted
   per-depth model equals `rtlFifoStep (DEPTH-1)` after the decode, under
   `rtlFifoInv (DEPTH-1)` at `DEPTH = 3` and with no hypothesis at `DEPTH ∈
   {2,4}`.

The contribution is therefore the *explicit claim boundary plus the artefacts
that enforce it*: a per-depth emitter path, an independently checked table, and
a documented reason (`DEPTH = 2^PTR_W`) why the table splits into two shapes.
It is **not** a new FIFO theorem, **not** symbolic-depth verification, and
**not** a verified Yosys.

Kill criterion (1) of the issue fires exactly as written — the `∀ DEPTH` part is
a restatement of `RtlSyncFifo` and the generated side is a finite check — and
the issue itself prescribes the downgrade for that case.  The harness still has
a check that F3a does not: the `DEPTH = 3` netlist is a *different* netlist
(`39` cells, read `$pmux` with a live `x` default), and F3a only ever saw
`DEPTH = 2`.  So this is a re-scope, not a kill.

---

## 2. What exactly is new here

| Statement | Status | New? |
| --- | --- | --- |
| `rtlFifo_*` at `N = D-1`, `α = BitVec 1` (trace, one-step, data integrity, occupancy, output stability, queue conservation) | already in `Spec/RtlSyncFifo`, `∀ N α` | no — instantiation only |
| `fifoSchema_step_pow2 : fifoDepth N = 2^k → toRtl (sStep s i) = rtlFifoStep N (toRtl s) i`, `k ≥ 1`, no invariant | **new transcription lemma** (`Spec/FifoDepthSchema`) | yes, but it is about a hand schema, not about the netlist |
| `fifoSchema_step_fails_d3` (concrete `p = 3` witness) | **new** | yes; it is the exact boundary |
| `fifoD2_step` / `fifoD3_step` (`inv`) / `fifoD4_step` | **new finite checks** over the checked-in JSON images | yes, but exhaustive-table, not symbolic |
| `fifoD{2,3,4}_{init,reset,out}` | **new finite checks** | same |
| the emitter's `DEPTH ∈ {2,3,4}`, `W = 1` path with the one-hot read rule `L10'` | **new tooling** | yes (F3a pinned `DEPTH = 2`) |
| `∀ DEPTH` for the generated model | impossible as stated (one JSON per depth) | no |
| Yosys correctness | not claimed | no |

The single sentence that must travel with the paper/README: *the generated
models are validated one sampled depth at a time at `DEPTH ∈ {2,3,4}` and
`DATA_W = 1`, and every `∀`-depth theorem in the repository is about the
hand-written `Spec/RtlSyncFifo`, reused by instantiation, not re-proved.*

---

## 3. Query log (2026-12-01)

| Query | Endpoint | Result |
| --- | --- | --- |
| `10.1007/BFb0054170` | Crossref | Pnueli–Siegel–Singerman, *Translation validation*, LNCS 1998 (TACAS'98) |
| `10.1145/3437992.3439916` | Crossref | Lutsig, CPP 2021, *a verified Verilog compiler for verified circuit development* |
| `10.1145/3849806` | Crossref | K-CIRCT, *Formal Aspects of Computing* 2026 (layered CIRCT semantics) |
| `10.1145/3110268` | Crossref | Kami, PACMPL 2017 (parametric hardware specification, Coq) |
| `id_list=2608.24478` | arXiv API | NoC-Out: *A Formally-verified Network-on-Chip Library for Rule-based Hardware Designs* (2026) |
| `id_list=2607.16855` | arXiv API | Rtl2lean: *Automated RTL-to-Lean Translation with Hierarchical Theorem Generation and Lemma Reuse* (2026) |
| `all:"depth-parameterized" AND all:verification` | arXiv API | 0 hits |
| `all:"symbolic depth" AND all:hardware` (Stage 1) | arXiv API | 0 hits |

---

## 4. Prior art (API-checked) and what remains

| Work | Gives | Does not give |
| --- | --- | --- |
| Pnueli–Siegel–Singerman, TACAS'98, `10.1007/BFb0054170` | translation validation as a *per-compilation* obligation; the validator may be untrusted | parameter-symbolic validation, a machine-checked netlist model, a Lean/kernel argument, sampled parameter families |
| Lutsig, CPP'21, `10.1145/3437992.3439916` | a Coq-verified Verilog→circuit compiler for a fixed-width fragment | parameterized widths/depths; external (Yosys) netlists; equality to an independent hand model |
| Rtl2lean, arXiv:2607.16855 | RTL→Lean executable models with a generated theorem hierarchy (incl. `sync_fifo`) | per-instance models only; **no equality to an independently written model**; no parameter-symbolic claim; no sampled-family statement |
| K-CIRCT, `10.1145/3849806` | layered, executable CIRCT semantics | widths/sizes are concrete after elaboration; no link to an independent spec |
| Kami, `10.1145/3110268` | parametric hardware *specifications* in Coq, modular refinement | design side; not translation validation of an external elaborator's output |
| Chisel (DAC'12) / Bluespec (PLDI'20) | elaboration-time parameterization | no proofs |
| NoC-Out, arXiv:2608.24478 | a formally verified, topology-parametric NoC *generator*; per-configuration refinement in Kôika | a *verified generator* (design side), not validation of an untrusted Yosys netlist; no depth-symbolic transcription equality |
| SilicaMine #17 / #32 | `∀ N α` hand model; `DEPTH = 2` generated link at symbolic `W` | any `DEPTH ≠ 2` netlist; any statement about the boundary |
| **this task** | sampled-`DEPTH` table `{2,3,4}` at `W = 1` + the `2^k` transcription lemma and its `D = 3` failure | `∀ DEPTH` for the generated model; a verified Yosys; new FIFO mathematics |

**The remaining gap, stated precisely.**  Nobody combines (i) an *untrusted*
elaborator (Yosys `proc; opt_clean`), (ii) several *depths of the same
parameterized module*, (iii) a kernel-checked equality to an *independently
written* hand model, and (iv) an explicit statement of where the
`∀`-parameter content lives and why non-power-of-two depths change the shape of
the obligation.  The reason (iv) is not cosmetic is the read mux: at
`DEPTH = 2^k` the one-hot decode `head_q == k` covers the whole pointer space,
so the `x` default is dead and the equality is total; at `DEPTH = 3` the value
`head_q = 3` is representable and hits both the `x` default of the read `$pmux`
and the non-existent `mem[3]`, so the only faithful statement is relative to
`rtlFifoInv` — i.e. the RTL's own domain, not a proof convenience.

---

## 5. Frozen design decisions (the reviewer's attack surface)

### D1 — What is a theorem and what is a checked table

The contract contains **one** hand-proved theorem and **a finite table**:

* `fifoSchema_step_pow2` — for `k ≥ 1` and `fifoDepth N = 2^k`, every state and
  input: `toRtl (sStep s i) = rtlFifoStep N (toRtl s) i`, **no invariant**.
  This is a transcription lemma (BitVec comparison wrap / `$add` / `$sub` vs the
  `Nat` model).  It is **not** `rfl` (the two transitions differ in the shape of
  the push/pop `if`s and in `BitVec` vs `Nat` arithmetic); the probe proof uses
  three helper lemmas, of which `ptrWrap_toNat` (the pointer wrap at `2^k`) and
  the count `+1`/`-1` `toNat` lemmas are kernel-checked in the probe.
* `fifoSchema_step_fails_d3` — the concrete witness
  `head = tail = 3, count = 0` at `DEPTH = 3`: the netlist's 2-bit pointer
  computes `3 + 1 = 0` while `rtlFifoWrap 2 3 = 4`.  This is the negative half
  of the same decision and is not optional.
* the table `{fifoD2_step, fifoD3_step, fifoD4_step}` (+ `init`/`reset`/`out`),
  each a closed `Decidable` proposition discharged by `decide`.  These are
  kernel-checked (the kernel runs the decision procedure), but they are
  **exhaustive checks over one finite JSON image**, and the contract, the
  blueprint, the docstring and the ledger all say so.  No `native_decide`, no
  `bv_decide`, no `Lean.ofReduceBool`.

There is **nothing else**.  In particular there is no `∀ D` statement about the
generated model, no `schema_eq_rtl : ∀ D, ...` (the issue's form is not even
well-typed: `rtlFifoAbs` returns a `List`, not a state), and no claim that
`rtlFifoStep` is "the RTL" at a depth where the RTL's read is `x`.

### D2 — Claim boundary (one sentence, copied into the contract)

> No theorem in this task quantifies over the generated model at an arbitrary
> `DEPTH`: the generated models are checked one sampled depth at a time at
> `DEPTH ∈ {2,3,4}` with `DATA_W = 1`, while every `∀`-depth statement in the
> repository is a theorem about the hand-written model `Spec/RtlSyncFifo`
> (`∀ N α`), reused here by instantiation and not re-proved.

### D3 — The schema is indexed by `N`, and its hypothesis is `2^k`, not an invariant

`mem : Fin (fifoDepth N)` (Lean `N = DEPTH - 1`), **not** `Fin D`: Stage 1 is
right that `fifoDepth (D-1) = D` is not definitional and that the casts leak.
The probe adds a sharper correction (see §7): even with `N`-indexing, the
hypothesis `fifoDepth N = 2^k` **cannot be rewritten through the BitVec type**
of the pointer field.  The workable lemma keeps the width `ptrW (fifoDepth N)`
in the statement and uses only the *Nat* consequences
`2 ^ ptrW (fifoDepth N) = 2^k` and `fifoDepth N - 1 = 2^k - 1`; the probe proof
of `ptrWrap_toNat` does exactly this and passes.

At `DEPTH = 3` the inv-free equality is **false**, so `inv` is not a
strengthening: `rtlFifoInv 2` restricts to `head, tail < 3`, which is precisely
where `mem[head]` exists and the one-hot read decode is exhaustive.  Off that
set the netlist itself is undefined (`x` default, `mem[3]` out of range), and
the harness makes **no claim there**.

### D4 — The depth set is `{2,3,4}`, `DATA_W = 1`, and `2` is a calibration row

* `DEPTH = 2` is already covered symbolically in `W` by F3a.  It stays in the
  table as a **calibration row** for the new per-depth emission path (it must
  reproduce the F3a-v1 conclusion when `W = 1`), and the contract says its
  content is subsumed.
* `DEPTH = 3` is the boundary row: `inv`-relative, the only row that exercises a
  non-total pointer space.
* `DEPTH = 4` is the deepest inv-free row and the only new *power-of-two* depth.
* `DEPTH = 8` is **excluded**: `262144` states × `8` inputs, i.e. `128×` the
  `DEPTH = 4` table; measured `27.5 s` CPU per input at `DEPTH = 4` extrapolates
  to ≈ 1 h per input at `DEPTH = 8`, and Stage 1 already killed a single input at
  `900 s`.  It is not "hard", it is out of reach of `decide`, and the contract
  records the exclusion with the regenerated cell count (`69`) so a later
  `bv_decide`-free symbolic method can pick it up.
* Widths: `W = 1` only.  F3a already owns the width axis; mixing both axes would
  make each table cell a family and the contract would lose its edge.

### D5 — Where the harness lives

Both, with disjoint jobs:

* **Lean side** (library, axiom-audited): `SilicaMine/Spec/FifoDepthSchema.lean`
  (schema + `fifoSchema_step_pow2` + the `D = 3` witness),
  `SilicaMine/Spec/Gen/FifoD{2,3,4}.lean` (emitted, no hand edits) and
  `SilicaMine/Spec/FifoDepthLink.lean` (decode + the table theorems).  These are
  in the `lake build`, in `SilicaMine.lean`, and in `scripts/check_axioms.lean`.
* **Runner side** (CI, outside `verify.sh`): `scripts/fifo_depth_check.py` drives
  `lake env lean` on three check files under `research/tasks/fifo-depth-harness/checks/`
  (`d2.lean`, `d3.lean`, `d4.lean`), each printing a machine-readable line, with
  per-file timeouts, and re-runs the emitter's `--check` for each depth.  The
  check files are thin: they `import SilicaMine.Spec.FifoDepthLink` and restate
  the table theorems as `example`s, so the runner can shard a slow depth without
  touching the library.

Why both: the library module is the artefact a reader audits; the runner is what
enforces the *sampled* nature (it prints the exact depth set and refuses to run
`DEPTH = 8`).

### D6 — CI budget

Measured on this machine (`lake env lean`, `Mathlib` already built):

| depth | state-input pairs (`W = 1`) | measured | estimated |
| --- | --- | --- | --- |
| 2 | 512 | — | < 5 s |
| 3 (`inv`) | 4096 | — | ≈ 1 min |
| 4 | 16384 | **27.5 s CPU for 2048 states × 1 input**, and **151 s user / 251 s wall for all 8 inputs in one nested `decide`** | ≈ 3 min CPU, ≈ 4.5 min wall |
| 8 | 2 097 152 | Stage 1: 900 s kill on one input | ≈ 8 h |

Decision: **`DEPTH = 4` does not go into `scripts/verify.sh`.**  It goes in a
separate CI job `fifo-depth-harness` with `timeout 900` on `d4.lean` and
`timeout 300` on `d3.lean`; the main `verify` job only builds the library
modules (their proofs are already kernel terms, so `lake build` does not re-run
`decide`).  Total added CI wall ≈ 5–6 min including the Mathlib import, which is
acceptable for a job that is not on the library's critical path.  If it grows
past 10 min, the contract's fallback is to split `d4.lean` into eight
per-input `example`s and shard across jobs — the theorems are per-input
independent.

### D7 — `definitions_frozen`

New: the three JSONs + `data/manifest.json`, the emitted `Gen/FifoD{2,3,4}.lean`
(hashes pinned at G3), `Spec/FifoDepthSchema.lean`, `Spec/FifoDepthLink.lean`,
`scripts/fifo_depth_check.py`, `scripts/crosscheck/fifo-depth-harness.py`.

Frozen from the repository: `rtl/sync_fifo.sv`, `Spec/RtlSyncFifo.lean`,
`Protocol/SyncFifo.lean`, `Spec/Rtl.lean`, `Core/Circuit.lean`,
`Protocol/ValidReady.lean`, `scripts/yosys_to_lean.py` (G0 baseline hash; the
`DEPTH ∈ {2,3,4}` extension is the Task's own work and the hash is re-pinned at
G3), and the whole **F3a family** (`research/tasks/yosys-fifo-param/data/*`
including the `W = 0` refusal witness, `Spec/YosysFifoParam.lean`,
`Spec/YosysFifoParamLink.lean`) as a **byte-identical regression**: the new path
must not perturb `--width-symbol --module fifo`, `--check-family` or the F3a
`--check`.

The `Spec/RtlSyncFifo.lean` hash is frozen because the table theorems
`rw`/`decide` against `rtlFifoStep`; an edit there would silently move the
target.

### D8 — The emitter extension is part of the Task, with a hard fallback

The checked-in emitter pins `DEPTH = 2` (L12) and hard-codes `BitVec 1` /
`BitVec 2` / `Fin (fifoDepth 1)` in the `GState` declaration, and its L10 read
rule only accepts a two-way `$pmux` whose selects are a literal and its
complement.  Stage 3 must add, for the fifo block only:

* **L12′** — `--depth D` with `D ∈ {2,3,4}`; refuse anything else (in particular
  `D = 8`, with the reason).
* **state widths** — derive the pointer and counter widths from the `$adff`
  cells, and emit `mem : Fin (fifoDepth (D-1)) → BitVec W` with `W = 1`; no
  hand-written width constants.
* **L10′** — accept the `x` default of the read `$pmux` when every select is
  `$eq head_q k` for a distinct `k < D` and arm `k` is `mem[k]`; emit the read
  as `mem ⟨head.toNat % DEPTH, …⟩` and *record* whether the decode covers the
  pointer space (`D = 2^PTR_W`).  Off-cover, the emitted value is the totalized
  read and the link theorem carries `rtlFifoInv`.
* **L9** — the existing canonical-write fold is already `depth`-parameterized
  (`for other in range(depth)`); it must be re-run per word at `D = 3,4`.
* `--check --depth D` must re-emit byte-identically from the checked-in JSON.

Fallback (write it into the blueprint, not the contract): if L10′ or the width
derivation is not green within 60 min, ship `scripts/fifo_depth_emit.py`, a
small dedicated emitter with the same four rules, and freeze *that* instead; do
not hand-edit the generated files (a hand edit is exactly the transcription risk
the task is measuring).

### D9 — Acceptance shape

* **Vacuity**: concrete states at `DEPTH = 2` and `DEPTH = 3` with a non-empty
  memory, a write through `tail`, a read through `head`, a full (`count = D`,
  `inReady = false`) and an empty state, `init` satisfying `rtlFifoInv`, and —
  at `DEPTH = 3` — the `p = 3` state that fails the inv-free equality.  The
  `inv` hypothesis is therefore shown inhabited and non-trivial.
* **Mutants (3 + 1 independent)**: (a) read index `head + 1`; (b) `push`
  ignoring `count < D`, so the counter wraps at `2^COUNT_W` instead of stopping
  at `D` (killed at the full state `count = 3`); (c) the reviewer-authored
  `indep_drop_inv_d3` — the `DEPTH = 3` equality stated without `inv` (false).
  Each is a file that must **fail** to elaborate.
* **Axioms**: `[propext, Classical.choice, Quot.sound]`; no
  `native_decide`/`bv_decide`/`Lean.ofReduceBool`.
* **Crosscheck**: `scripts/crosscheck/fifo-depth-harness.py` re-implements the
  SV at `DEPTH ∈ {2,3,4}` from the contract text (not from the emitter), walks
  the **whole** state space (16 384 pairs at `DEPTH = 4` is cheap in Python),
  compares `step`/`out` against the JSON interpretation, checks the one-hot
  read-cover predicate equals `D = 2^PTR_W`, and runs saboteurs (read `head+1`,
  push ignores full, wrong count width) that must be caught.

---

## 6. Feasibility (reproduced in `/tmp/opencode/f3b`, outside the repo)

1. **Netlists.**  `yosys 0.33 (git sha1 2584903a060)` at `DEPTH ∈ {2,3,4}`,
   `DATA_W = 1`, `proc; opt_clean`: `28 / 39 / 45` cells, byte-identical on a
   fresh run (`sha256` in `data/manifest.json`).  `DEPTH = 8` gives `69` cells
   (scale only).  The inventories match the `DEPTH = 2` F3a row, plus `D` `$dff`
   words, `2D` one-hot `$eq`s and a `D`-way read `$pmux` with `A = x`.
2. **`decide` wall.**  A closed theorem
   `∀ s : SState 3 1, toRtl (sStep s ⟨true,0,true⟩) = rtlFifoStep 3 (toRtl s) ⟨true,0,true⟩`
   elaborates in **27.5 s CPU** (`exit 0`), i.e. 2048 states for one input.  The
   `DEPTH = 2` all-input version is a fraction of a second.  The full
   `DEPTH = 4` row — one `decide` over `∀ s iv d ory`, 16384 pairs — was measured
   at **151 s user / 251 s wall, exit 0**.  Scaling is close to linear in the
   input count (5.5× for 8×), so the table costs about 3 min CPU / 4.5 min wall.
3. **Schema.**  `ptrWrap_toNat` (the comparison wrap at `fifoDepth N = 2^k`,
   every `k`-bit pointer) and the two count `toNat` lemmas are kernel-checked in
   the probe; the assembly theorem `fifoSchema_step_pow2` typechecks and reduces
   to the four push/pop branches × four fields, which is left as the blueprint's
   T1 (the helpers, the statement and the shape are done; the assembly is G3).
   It is **not** `rfl`: a `rfl` attempt at `DEPTH = 2` fails, and `decide` at
   `DEPTH = 2`/`4` confirms the proposition is true there.
4. **Statements.**  The table statement shape that `decide` accepts is
   `∀ (s : SState (D-1) 1) (iv : Bool) (d : BitVec 1) (ory : Bool), …`, **not**
   `∀ i : FifoInput (BitVec 1)`: `FifoInput` has no `Fintype` instance, so
   `Decidable (∀ i, …)` does not synthesize (probe error reproduced).  The
   library theorems can keep the `FifoInput` binder (their proofs are `decide`
   only after `revert`, or use the field-quantified form internally).

---

## 7. Corrections to Stage 1 (verified)

1. **`DecideD3.lean` is inconsistent**: it uses `SState 3` (so `N = 3`,
   `DEPTH = 4`) with `rtlFifoStep 4` (`N = 4`, `DEPTH = 5`).  The valid
   `DEPTH = 4` probe is `DecideDN3.lean` (`SState 3`, `rtlFifoStep 3`), which I
   re-ran: `exit 0`, 32 s user.  The "D=3 vs DN3" naming in the Stage-1 comment
   is off by one and should not be copied into the contract (the contract names
   rows by `DEPTH`, the theorem suffixes are `D2/D3/D4`).
2. **The schema hypothesis cannot be rewritten through the pointer type.**
   Stage 1 says "casts are manageable".  For `p : BitVec (ptrW (fifoDepth N))`
   and `hD : fifoDepth N = 2^k`, both `rw [hD]` and `simp only [hD]` fail on the
   goal (dependent motive); `p.isLt` then has the wrong type
   (`p.toNat < 2 ^ ptrW (fifoDepth N)`, not `< 2^k`).  The fix is to keep the
   width expression in the statement and carry the Nat facts
   `2 ^ ptrW (fifoDepth N) = 2^k` and `fifoDepth N - 1 = 2^k - 1`; the probe
   proof (`ptrWrap_toNat`) does this and passes.  This is the single most useful
   implementation note for Stage 3.
3. **The issue's `schema_eq_rtl : toRtl (schema D) = rtlFifoAbs D` is doubly
   wrong**: the RHS is a `List`, and the unconditional step form is false off
   `2^k`.  The honest statement is the step equality with `fifoDepth N = 2^k`,
   which is what the contract freezes.
4. **`mem : Fin D` is impossible**, confirmed: `SState` must be `Fin (fifoDepth
   N)`-indexed.  Stage 1's conclusion stands.
5. **At `DEPTH = 3` the invariant is not merely convenient.**  The read path is
   the concrete reason: the `$pmux` default is `x` and `mem[3]` does not exist,
   so `rtlFifoInv` is the RTL's own defined domain.  Stage 1 says this; the
   manifest now records the per-depth `read_pmux_s_width` and the
   `pointer_space_is_covered` flag so the audit can check it mechanically.
6. **`decide` over `FifoInput` does not synthesize** (D5 above): quantify over
   `(Bool, BitVec 1, Bool)` fields instead, or add a local `Fintype` instance.
7. **`DecidableEq (RtlFifoState …)` must be local and must case-split the
   structure**: `decidable_of_iff (head = … ∧ tail = … ∧ count = … ∧ mem = …)`
   is sound but `obtain ⟨rfl, …⟩` does not close it on projections
   (`cases a <;> cases b <;> simp` does).  `RtlFifoState` is frozen, so the
   instance belongs to the check files, not to `Spec/RtlSyncFifo.lean`.
8. **Timing**: Stage 1's "1 input ≈ 20 s" at `DEPTH = 4` is 27.5 s user here
   (2048 states), and the full eight-input row is **151 s user / 251 s wall**
   (measured, `exit 0`), so budget ≈ 4.5 min wall, not 2.5 min.  The conclusion
   (D=4 in, D=8 out) is unchanged, and the table is still runnable in CI.

---

## 8. Kill-criterion check (issue #34)

| Criterion | Result |
| --- | --- |
| (1) `∀ D` is a restatement and the generated side is a finite check | **fires** → downgrade to a harness, no theorem about symbolic `DEPTH`; done |
| (2) `clog`-dependent types unwritable | no — `ptrW`/`cntW`/`Fin (fifoDepth N)` typecheck, and the wrap lemma is proved |
| (3) `decide` infeasible even at `DEPTH = 4` | no — 27.5 s per input, ≈ 4 min for the table |
| not implied by F3a | **has content**: `DEPTH = 3` (inv-relative boundary) and `DEPTH = 4` are different netlists; F3a is `DEPTH = 2` only |

Verdict: **proceed**, with the claim boundary of D2 and the "no new FIFO
theorem" statement in the title, the contract, the ledger and the README line.

---

## 9. Non-claims (copied into `contract.non_claims`)

* No `∀ DEPTH` claim for the generated model; the depth set is sampled and
  stated (`{2,3,4}` at `DATA_W = 1`).
* The `∀ N α` theorems are `Spec/RtlSyncFifo`'s; this task only instantiates
  them.
* `DEPTH = 3` is `inv`-relative because the RTL itself is only defined there
  (one-hot read default `x`, `mem[3]` out of range); it is not a proof
  convenience.
* `DEPTH = 8` is outside `decide` reach (≈ 8 h) and is excluded, with the
  regenerated cell count recorded.
* `DEPTH = 2` is subsumed by F3a at `W = 1`; it is a calibration row.
* Yosys 0.33, its SystemVerilog front end, `proc`, `opt_clean` and `write_json`
  are trusted.
* Novelty is artifact/engineering: the schema lemma is about the transcription,
  not about Yosys; the table is an exhaustive check on checked-in images.
* No synthesis, timing, reset-sequence, SystemVerilog-conformance or
  width-symbolic claim (the width axis is F3a's).

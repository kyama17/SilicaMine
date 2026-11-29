# Blueprint: `xfree-refinement`

## Goal

Lift the existing 2-state skid-buffer RTL link (`SilicaMine/Spec/RtlSkid.lean`)
to a **4-state** value model, and prove that under a *scoped* X-free predicate
the 4-state trajectory abstracts to the 2-state trajectory.  Then show that the
predicate cannot be dropped: an `X` on a register whose `valid` is high makes
the 4-state observation unknown, while the two total collapses `X ↦ 0` and
`X ↦ 1` produce different observable bits.

This is `REFORMALIZATION + artifact`: the value tables are LRM folklore and the
expression homomorphism is a finite table check.  The content is the predicate,
the sequential invariant, and the witness.

## Frozen definitions (`SilicaMine/Spec/XFreeRefinement.lean`)

The module imports `SilicaMine.Spec.RtlSkid` (below, `RtlSkidState`,
`rtlSkidStep`, `rtlSkidRun`, `rtlSkidInit`) and `SilicaMine.Protocol.SkidBuffer`
(`SkidInput`, `SkidOutput`, `SkidState`).  It must not modify either frozen
file.

```lean
inductive FourState | zero | one | x | z
def alpha : FourState → Option Bool
def isTrue : FourState → Bool          -- only `.one` is true

def and4 / or4 / not4 / mux4 : FourState → ... → FourState
inductive Expr | lit | var | and | or | not | mux
def eval4 : Expr → (Nat → FourState) → FourState
def eval2 : Expr → (Nat → Option Bool) → Option Bool

structure SkidInput4 where
  inValid : FourState
  inData  : FourState
  outReady : FourState

def XFree (v : FourState) : Prop := ∃ b, alpha v = some b
def xfreeInput (i : SkidInput4) : Prop :=
  XFree i.inValid ∧ XFree i.outReady ∧ (i.inValid = .one → XFree i.inData)
def SkidInput4.to2 (i : SkidInput4) : Option (SkidInput Bool)

structure RtlSkidState4 where
  mainValid : FourState
  mainData  : FourState
  skidValid : FourState
  skidData  : FourState

def rtlSkidInit4 : RtlSkidState4
def rtlSkidStep4 (s : RtlSkidState4) (i : SkidInput4) : RtlSkidState4
def rtlSkidRun4 (inp : Nat → SkidInput4) : Nat → RtlSkidState4
def rtlSkidAbs4 (s : RtlSkidState4) : Option (RtlSkidState Bool)
def rtlSkidOut4 (s : RtlSkidState4) : SkidOutput4
```

### Modelling choices

- **Expression layer.**  `and4`/`or4`/`not4` use the LRM 1-bit tables with
  X-masking; `mux4` merges equal branches and yields `X` for different
  branches.  `alpha` is a homomorphism for this layer *unconditionally*
  (`alpha_eval4`), because the 2-state operators `and2`/`or2`/`mux2` are
  masking-aware.
- **RTL step.**  Procedural `if` in Verilog simulation treats `X`/`Z` as
  falsey, so `rtlSkidStep4` branches with `isTrue` and copies four-state data
  through assignments.  This is deliberately different from the expression
  `mux4`: `if (X)` picks the else branch, while `X ? a : b` is `X` when
  `a ≠ b`.  The distinction is the source of X-optimism and must be stated in
  the paper.
- **Abstraction.**  `rtlSkidAbs4` is `none` if a valid bit is unknown, or if a
  register with `valid = 1` holds `X`/`Z`.  Data in a `valid = 0` register is
  ignored.  This is the scoped XFree condition, not "all signals are 0/1".
- **Outputs.**  `rtlSkidOut4.outData = mainData`; it is meaningful when
  `outValid = mainValid` is high.  The observed-output part of XFree is the
  condition that this data is known when `outValid = 1`.

## Lemma DAG

### Value layer

- **L0 `alpha_zero` / `alpha_one` / `alpha_x` / `alpha_z`** and
  **`isTrue_zero` / `isTrue_one` / `isTrue_x` / `isTrue_z`**: definitional
  reduction lemmas.
- **L1 `alpha_eval4`** (contract support):
  `alpha (eval4 e ρ) = eval2 e (fun n => alpha (ρ n))`.
  Induction on `e`; the `and`/`or`/`not`/`mux` cases are `cases` on the two or
  three sub-results followed by `rfl`.  The `mux` case needs
  `if t = f then t else .x` and the fact that `Option` equality reflects.
- **L2 `alpha_eq_some_iff`**:
  `alpha v = some b ↔ (v = .zero ∧ b = false) ∨ (v = .one ∧ b = true)`.
  Case split on `v`; this is the inversion lemma used by the step proof.

### Input and state inversion

- **L3 `SkidInput4.to2_eq_some`**: `(i).to2 = some i2` decomposes into
  - `alpha i.inValid = some i2.inValid`,
  - `alpha i.outReady = some i2.outReady`,
  - `i2.inValid = true → alpha i.inData = some i2.inData`.
- **L4 `rtlSkidAbs4_eq_some`**: `rtlSkidAbs4 s = some s2` decomposes into
  - `alpha s.mainValid = some s2.mainValid`,
  - `alpha s.skidValid = some s2.skidValid`,
  - `s2.mainValid = true → alpha s.mainData = some s2.mainData`,
  - `s2.skidValid = true → alpha s.skidData = some s2.skidData`,
  - the `valid = 0` data fields of `s2` are `false` (or irrelevant).
- **L5 `xfreeInput_iff_to2`** (optional): `xfreeInput i ↔ (i).to2.isSome`.
  Useful for the paper statement; the trace theorem uses `to2` directly.

### Sequential layer

- **L6 `rtlSkidAbs4_init`**:
  `rtlSkidAbs4 rtlSkidInit4 = some (rtlSkidInit (α := Bool))`.  `rfl`.
- **L7 `rtlSkid_xfree_step`** (main proof obligation):
  ```lean
  theorem rtlSkid_xfree_step (s : RtlSkidState4) (i : SkidInput4)
      (s2 : RtlSkidState Bool) (i2 : SkidInput Bool)
      (hs : rtlSkidAbs4 s = some s2) (hi : (i).to2 = some i2) :
      rtlSkidAbs4 (rtlSkidStep4 s i) = some (rtlSkidStep s2 i2)
  ```
  Proof strategy:
  1. Use L3/L4 to turn `hs`/`hi` into the five known Boolean control values
     `s2.mainValid`, `s2.skidValid`, `i2.inValid`, `i2.outReady` and the data
     guards.
  2. `cases` on the five Booleans (32 goals), not on the four-valued fields.
  3. In each goal, `simp [rtlSkidStep4, rtlSkidStep, rtlSkidAbs4,
     SkidInput4.to2, isTrue, alpha, and4, not4]`; the data-copy branches use
     the corresponding guard from step 1, the `valid = 0` branches ignore the
     data.
  A naive `cases` on all seven four-valued fields is too slow for the kernel
  (it timed out at 900 s in the probe); the inversion lemmas are what keep it
  at 32 cases.
- **L8 `rtlSkid_xfree_trace`** (contract):
  ```lean
  theorem rtlSkid_xfree_trace (inp : Nat → SkidInput4)
      (inp2 : Nat → SkidInput Bool)
      (hinp : ∀ t, (inp t).to2 = some (inp2 t)) :
      ∀ t, rtlSkidAbs4 (rtlSkidRun4 inp t) = some (rtlSkidRun inp2 t)
  ```
  Induction on `t`: `L6` for the base, `L7` with `hinp t` for the step.
- **L9 `rtlSkid_xfree_out`** (optional corollary): if
  `(rtlSkidOut (rtlSkidRun inp2 t)).outValid = true`, then
  `alpha (rtlSkidOut4 (rtlSkidRun4 inp t)).outData =
   some ((rtlSkidOut (rtlSkidRun inp2 t)).outData.getD false)`.
  Follows from L8 and `rtlSkid_out_eq` at `α = Bool`.

### Witness layer

- **W1 `xInp`**: at `t = 0`, `{ inValid := .one, inData := .x,
  outReady := .zero }`; later, all zero.  `collapse k` maps `.one ↦ true`,
  `.zero ↦ false`, `.x ↦ k`, `.z ↦ k`; `collapseInput k` applies it to all
  three input fields.
- **W2 `rtlSkid_xfree_necessary`**:
  ```lean
  theorem rtlSkid_xfree_necessary :
      ∃ (inp : Nat → SkidInput4) (t : Nat),
        ¬ xfreeInput (inp 0) ∧
        rtlSkidAbs4 (rtlSkidRun4 inp t) = none ∧
        alpha (rtlSkidOut4 (rtlSkidRun4 inp t)).outData = none ∧
        (∀ k : Bool,
          (rtlSkidOut (rtlSkidRun (fun s => collapseInput k (inp s)) t)).outData
            = some k)
  ```
  Instantiate `inp := xInp`, `t := 1`.  All five conjuncts are `rfl`/`decide`:
  - at `t = 0` the empty buffer accepts `X` into `main`;
  - at `t = 1` `mainValid = 1`, `mainData = X`, so `rtlSkidAbs4` is `none`
    and the observed `outData` is unknown;
  - the `X ↦ 0` completion outputs `some false`, the `X ↦ 1` completion
    outputs `some true`.

## Non-vacuity and necessity

The trace theorem is not a restatement of `alpha_eval4`: it needs the
inductive invariant that `rtlSkidStep4` preserves the data guard.  The witness
W2 shows the invariant is not automatic.  Vacuity is exhibited by a concrete
all-known stream (e.g. `inValid = 1, inData = 1, outReady = 0` at `t = 0`,
then drain) on which both sides of L8 evaluate to the same non-trivial state;
the audit file also instantiates W2.

## Acceptance (G1–G4)

- `lake build` and `bash scripts/verify.sh` exit 0; no `sorry`/`admit`/custom
  `axiom`; `#print axioms` for L1, L7, L8, W2 is within
  `{propext, Classical.choice, Quot.sound}`.
- G4 vacuity (`audit/vacuity.lean`): the all-known trace instance and the
  `X` witness both compile.
- G4 mutants (all must fail `lake env lean`):
  1. `mutant_alpha_x_false.lean`: `alpha .x = some false`.  Kills
     `alpha_eval4` on `!X` and contradicts the witness (`rtlSkidAbs4 … = none`).
  2. `mutant_abs4_ignores_data.lean`: `rtlSkidAbs4` uses
     `(alpha s.mainData).getD false` when `mainValid = true`.  Kills the
     witness: `rtlSkidAbs4 (rtlSkidRun4 xInp 1)` becomes `some …`, not `none`.
  3. `mutant_init4_valid_x.lean`: `rtlSkidInit4.mainValid = .x`.  Kills
     `rtlSkidAbs4_init` and the trace base.
- Optional independent verifier: `scripts/crosscheck/xfree-refinement.py`
  enumerates the finite transition table (4-state states × inputs) in Python
  and checks L7 and the witness outputs, with no Lean import.  It is not
  required by this contract, but the Stage-4 auditor may add it.

## Honest scope

- One-bit signals only; no vectors, `Fin`-indexed words, multi-bit arithmetic,
  memories, or signedness.
- `Z` is treated as undriven and abstracted like `X`; tri-state resolution and
  multiple drivers are out of scope.
- Procedural `if` uses simulation semantics (`X`/`Z` falsey); the expression
  `?:` uses LRM merge.  This is a model, not a full Verilog semantics.
- The SystemVerilog-to-model transcription remains trusted; no parser and no
  Icarus claim.
- The witness is a model-level statement, not a co-simulation result.

# Blueprint: `xoptimism-check`

## Goal

On top of the frozen four-state semantics of
`SilicaMine/Spec/XFreeRefinement.lean`, define a **syntactic** X-optimism
checker for the expression layer and prove:

1. **Soundness** — if the checker does not return `top`, then the expression is
   X-free under every X-free environment.
2. **Conservativeness** — there is a concrete expression that is X-free for all
   inputs but that the checker rejects.
3. **A finite classification** — all expressions with at most five nodes,
   `decide`-checked, with zero unsound cases.

The checker is the four-point abstract interpretation of Stage 1.  This is
`REFORMALIZATION + artifact`: the soundness proof is textbook abstract
interpretation; the artifact is the domain, the syntactic merge rule, the
correlation witness and the table.

## Frozen definitions (`SilicaMine/Spec/XOptimismCheck.lean`)

The module imports `SilicaMine.Spec.XFreeRefinement`, which itself imports
`SilicaMine.Spec.RtlSkid`.  Neither frozen file may be modified.  The new
module adds no Lean dependency beyond what is already imported (no Mathlib
import).

```lean
inductive Dom
  | cst : Bool → Dom
  | taint : Dom
  | top : Dom
  deriving DecidableEq, Repr, Inhabited

def ofBool : Bool → FourState
  | true => .one
  | false => .zero

namespace Dom

def gamma : Dom → FourState → Prop
  | .cst b, v => v = ofBool b
  | .taint, v => v = .zero ∨ v = .one
  | .top, _ => True

def join : Dom → Dom → Dom
  | .top, _ => .top
  | _, .top => .top
  | .cst b, .cst b' => if b = b' then .cst b else .taint
  | .cst _, .taint => .taint
  | .taint, .cst _ => .taint
  | .taint, .taint => .taint

end Dom

def andA / orA / notA : ...
def muxTop : Dom → Dom → Dom
def muxA : Dom → Dom → Dom → Bool → Dom

def Expr.eq : Expr → Expr → Bool
theorem Expr.eq_iff (a : Expr) : ∀ b, Expr.eq a b = true ↔ a = b

def absE : Expr → (Nat → Dom) → Dom
def taint (e : Expr) : Dom := absE e (fun _ => .taint)
```

### Modelling choices

- **The four points.**  `cst false`/`cst true` are singleton sets,
  `taint` is `{0,1}` (known but not constant), and `top` is all four values
  including `X`/`Z`.  A non-`top` value is therefore always a set of known
  bits; this is `Dom.sound`.
- **Masking.**  `andA` returns `cst false` if either operand is `cst false`,
  even when the other operand is `top`.  This is exactly `0 & X = 0`.  `orA`
  symmetrically returns `cst true` for `1 | X = 1`.  `notA` preserves the
  known/unknown status.
- **Merge.**  If the condition is `taint` (`{0,1}`), both branches are possible,
  so the result is `Dom.join`.  If the condition may be `X`/`Z`, the LRM merge
  returns a branch only when the two branches are equal; therefore `muxA`
  carries a **syntactic** equality flag.  Equality of the *abstract values* is
  not enough: two branches may both be `taint` yet denote different concrete
  bits, in which case `mux X a b` can be `X`.  `muxA .top tA fA false` uses
  `muxTop`, which returns a constant only when both branch domains are the
  same constant; otherwise it returns `top`.
- **Syntactic equality.**  The frozen `Expr` has no `DecidableEq`.  Defining
  one in a downstream module would modify the frozen type's instance surface;
  instead the module defines `Expr.eq` and proves `Expr.eq_iff`.  This is the
  only syntactic operation used by the checker.
- **Variables.**  `taint` abstracts every variable by `taint` (`{0,1}`).  The
  environment hypothesis `∀ n, XFree (ρ n)` is exactly the side condition
  that makes this sound.

## Lemma DAG

### L0 — Boolean and equality helpers

- **`ofBool_false`, `ofBool_true`**: definitional.
- **`Expr.eq`** and **`Expr.eq_iff`**: induction on the first expression, case
  split on the second; `simp [Expr.eq, ih…, and_assoc]`.  Needed because the
  frozen `Expr` has no `DecidableEq` and because `muxA` needs syntax, not
  abstract-value equality.
- **`and4_zero_left/right`, `and4_one_left/right`**, and the `or4`/`not4`/`mux4`
  analogues: small `cases` lemmas tagged `[simp]`.  They keep the transfer
  proofs ground and avoid unfolding `and4`/`or4` in `simp` (which would
  re-introduce the raw `match` and defeat the lemmas).

### L1 — Domain lattice

- **`Dom.gamma`**, **`Dom.join`**.
- **`Dom.join_left`, `Dom.join_right`**: `gamma d v` implies
  `gamma (join d d') v` and symmetrically.  Proof by cases on `d`, `d'`, and
  the concrete value; the only non-trivial case is `cst b`/`cst b'` with
  `b ≠ b'`, where the result is `taint` and `v = ofBool b` (or `ofBool b'`) is
  one of `0`/`1`.

### L2 — Soundness of the concretisation

```lean
theorem Dom.sound {d : Dom} {v : FourState}
    (h : gamma d v) (hne : d ≠ .top) : XFree v
```

Cases on `d`.  For `cst b`, `h` gives `v = ofBool b`; for `taint`, `h` gives
`v = 0 ∨ v = 1`; for `top`, `hne` is a contradiction.

### L3 — Transfer soundness

For each operator, prove the set-image property:

```lean
theorem andA_sound {aA bA : Dom} {a b : FourState}
    (ha : Dom.gamma aA a) (hb : Dom.gamma bA b) :
    Dom.gamma (andA aA bA) (and4 a b)

theorem orA_sound  : ...
theorem notA_sound : ...
theorem muxA_sound {cA tA fA : Dom} {c t f : FourState} {same : Bool}
    (hsame : same = true → t = f)
    (hc : Dom.gamma cA c) (ht : Dom.gamma tA t) (hf : Dom.gamma fA f) :
    Dom.gamma (muxA cA tA fA same) (mux4 c t f)
```

- `andA`/`orA`: cases on the two domain elements, then on the concrete values;
  use the `[simp]` masking lemmas.
- `notA`: four domain cases.
- `muxA`: cases on `cA`.
  - `cst false`/`cst true`: the concrete condition is `0`/`1`, so the result is
    the false/true branch.
  - `taint`: the concrete condition is `0` or `1`; use `Dom.join_left`/
    `Dom.join_right`.
  - `top`: if `same = true`, the branches are equal and `mux4 c t t = t`;
    otherwise the result is `muxTop`.  For `c = 0`/`1`, use
    `muxTop_right`/`muxTop_left`.  For `c = X`/`Z`, `mux4` is `t` when `t = f`
    and `X` otherwise; in the latter case `muxTop` must be `top`, which is
    `muxTop_eq_top`.

Auxiliary lemmas:

- **`Dom.muxTop_left`, `Dom.muxTop_right`**: `muxTop` over-approximates each
  branch.
- **`Dom.muxTop_eq_top`**: if `t ≠ f`, `gamma tA t`, `gamma fA f`, then
  `muxTop tA fA = .top`.  (If `muxTop` were a constant, both branches would be
  that constant, contradicting `t ≠ f`.)
- **`mux4_same`**: `mux4 c t t = t` for every `c`.

### L4 — Abstract evaluation and the headline

```lean
theorem absE_sound (e : Expr) (ρ : Nat → FourState) (ρA : Nat → Dom)
    (hρ : ∀ n, Dom.gamma (ρA n) (ρ n)) :
    Dom.gamma (absE e ρA) (eval4 e ρ)

theorem taint_sound (e : Expr) (ρ : Nat → FourState)
    (hρ : ∀ n, XFree (ρ n)) (h : taint e ≠ .top) :
    XFree (eval4 e ρ)
```

`absE_sound` is induction on `e`, using L3 in the operator cases.  For `mux`,
`same := Expr.eq t f`; `Expr.eq_iff` turns `same = true` into `t = f`, which is
exactly the `hsame` premise of `muxA_sound`.

For `taint_sound`, apply `Dom.sound` and `absE_sound` with
`ρA := fun _ => .taint`.  The environment obligation is
`Dom.gamma .taint (ρ n)`, i.e. `ρ n = 0 ∨ ρ n = 1`; this follows from
`XFree (ρ n)` via `alpha_eq_some_iff` (from the frozen module) and
`Dom.gamma`.

### W1 — Conservativeness witness

```lean
def corrWitness : Expr :=
  .or (.var 0) (.and (.lit .x) (.var 0))

theorem taint_conservative :
    taint corrWitness = .top ∧
    ∀ a : Bool, XFree (eval4 corrWitness
      (fun n => if n = 0 then ofBool a else .zero))
```

The first conjunct is `by decide`; the second is `intro a; cases a; simp
[corrWitness, eval4, XFree, alpha, and4, or4]`.  For `a = 0` the value is `0`;
for `a = 1` it is `1`.  The checker returns `top` because `andA .top .taint`
is `top` (the exact set `{0,X}` is not representable in the four-point domain).
`x & 0` and `mux x 1 1` are accepted (`cst false` and `cst true`) and are not
witnesses.

### C1 — Finite classification

The enumerator must be **structural** so that the kernel can reduce it for
`decide`:

```lean
def leaves : List Expr :=
  [.lit .zero, .lit .one, .lit .x, .lit .z, .var 0, .var 1]

def exprsOfSizeList (prev : List (List Expr)) : Nat → List Expr
  | 0 => []
  | 1 => leaves
  | n + 1 =>
      let pick : Nat → List Expr := fun k => prev.getD (k - 1) []
      (pick n).map .not ++
      (List.range (n - 1)).flatMap (fun i =>
        (pick (i + 1)).flatMap (fun a =>
          (pick (n - 1 - i)).flatMap (fun b => [.and a b, .or a b]))) ++
      (List.range (n - 2)).flatMap (fun i =>
        (List.range (n - 2 - i)).flatMap (fun j =>
          (pick (i + 1)).flatMap (fun c =>
            (pick (j + 1)).flatMap (fun t =>
              (pick (n - 2 - i - j)).map (fun f => .mux c t f)))))

def exprsUpTo : Nat → List (List Expr)
  | 0 => []
  | n + 1 =>
      let prev := exprsUpTo n
      prev ++ [exprsOfSizeList prev (n + 1)]

def allExprs : List Expr := (exprsUpTo 5).flatten
```

`allExprs` has 3,558 elements.  Do **not** use the earlier well-founded
`exprsOfSize` with `termination_by`: `decide` gets stuck on
`WellFounded.fix`.  The structural version is kernel-reducible (the length
proof is `by decide` in a few seconds).

Oracle and classes:

```lean
def env2 (b0 b1 : Bool) : Nat → FourState
  | 0 => ofBool b0
  | 1 => ofBool b1
  | _ => .zero

def xfreeB : FourState → Bool
  | .zero => true
  | .one => true
  | _ => false

def oracleSafe (e : Expr) : Bool :=
  [true, false].all (fun b0 =>
    [true, false].all (fun b1 => xfreeB (eval4 e (env2 b0 b1))))

def acceptedExprs / rejectedExprs / conservativeExprs / unsoundExprs : List Expr
```

The `decide` table:

```lean
example : allExprs.length = 3558 := by decide
example : acceptedExprs.length = 1716 := by decide
example : conservativeExprs.length = 32 := by decide
example : unsoundExprs.length = 0 := by decide
example : rejectedExprs.length = 1842 := by decide
```

`rejectedExprs` is the 1,842 expressions with `taint e = .top`; the 32
conservative ones are a subset, so 1,810 are both rejected.

Do **not** use `native_decide`: it introduces `Lean.ofReduceBool`, which is
outside the axiom whitelist.  The `by decide` proofs use kernel reduction only.

### O1 — `N = 1` skid oracle (`audit/oracle.lean`, separate)

This is a regression, not a circuit-level theorem.

```lean
def allBits : List FourState := [.zero, .one, .x, .z]
def allStates4 : List RtlSkidState4   -- 4^4 = 256
def allInputs4 : List SkidInput4      -- 4^3 = 64

def stepAll (s) := allInputs4.map (rtlSkidStep4 s)
def dedup ...
def newStates (seen) := dedup ((seen.flatMap stepAll).filter (isNew seen))
def reach : Nat → List RtlSkidState4 → List RtlSkidState4
  | 0, seen => seen
  | k + 1, seen => reach k (seen ++ newStates seen)

def reachable := reach 5 [rtlSkidInit4]
```

- `reachable.length = 48` (`by decide`).
- `∀ s ∈ reachable, ∀ i ∈ allInputs4, rtlSkidStep4 s i ∈ reachable`
  (`by decide`; 48 × 64 = 3,072 checks).
- For the 144 output checks, abstract each reachable concrete state with
  `absVal : FourState → Dom` (`0 ↦ cst false`, `1 ↦ cst true`, `X/Z ↦ top`),
  evaluate the output expressions
  `outValid = .var 0`, `outData = .var 1`, `inReady = .not (.var 2)`
  with `absE`, and compare `absE e (absState s) ≠ .top` with `xfreeB` of the
  concrete `rtlSkidOut4 s` field.  The Stage-1 counts are 48 reachable states,
  3,072 closure checks and 144 output checks.

The oracle lives in `audit/`, not in the main module, so the production build
stays fast.  It is not a claim about a circuit-level checker.

## Proof pitfalls (learned in the probe)

1. **Do not unfold `and4`/`or4` in `simp`.**  `simp [and4, …]` expands the
   raw `match` before the `[simp]` masking lemmas can apply.  Use
   `simp [andA, Dom.gamma]` and let the `[simp]` lemmas fire.
2. **`subst` the concrete-value hypotheses before `simp`.**  A hypothesis
   `hb : Dom.gamma (.cst false) b` is definitionally `b = ofBool false`; after
   `subst hb`, the ground goal reduces.  Leaving it as a hypothesis makes
   `simp` leave a stuck `match`.
3. **`mux` needs syntactic equality.**  A pure `Dom` transfer that returns
   `tA` whenever `tA = fA` is unsound for `taint` (two `taint` values may be
   different bits).  The flag must come from `Expr.eq`.
4. **The `decide` table needs structural enumeration.**  Well-founded
   recursion is opaque to the kernel; the `exprsUpTo` formulation is not.
5. **No `native_decide`.**  The axiom audit would fail.
6. **`taut`/`omega` are not needed** in the final module; the only arithmetic
   is list indexing, and the enumerator is structural.

## Acceptance (G1–G5)

- **G1**: contract lint passes; no forbidden vacuous pattern in the target
  statement; `nl_spec` non-empty.
- **G2**: skeleton typechecks with `set_option autoImplicit false`.
- **G3**: `lake build SilicaMine.Spec.XOptimismCheck` exits 0; no
  `sorry`/`admit`/custom `axiom`; `#print axioms taint_sound` is within
  `[propext, Classical.choice, Quot.sound]`.
- **G4**: `audit_runner.py research/tasks/xoptimism-check`:
  - **Vacuity** (`audit/vacuity.lean`): `lit .zero` is X-free and accepted;
    `lit .x` and `var 0` at `ρ 0 = .x` are not X-free; `x & 0` and
    `mux x 1 1` are accepted; `a | (x & a)` is rejected for both `a = 0` and
    `a = 1`.
  - **Mutants** (all must fail `lake env lean`):
    1. `and` without masking: killed by the precision witness
       `taint_mut (.and (.lit .zero) (.lit .x)) = .cst false`.
    2. `mux` first branch: killed by soundness on
       `mux (lit .x) (lit .one) (lit .zero)` (the mutant accepts, `eval4` is
       `X`).
    3. `taint` always `top`: killed by `taint (.lit .zero) = .cst false` and
       by the accepted count `1716 ≠ 0`.
    The first and third are precision mutants; they stay sound and are killed
    by the precision/classification spec.  The second is a soundness mutant.
  - **Independent verifier** (optional):
    `scripts/crosscheck/xoptimism-check.py` enumerates the same 3,558
    expressions in Python and recomputes the four counts, no Lean import.
- **G5**: merge into `main`, wire the import in `SilicaMine.lean` and
  `#print axioms` in `scripts/check_axioms.lean`, run
  `bash scripts/verify.sh`, refresh indexes, push.

## Honest scope

- One-bit signals, no vectors, no parser, no tri-state resolution, no
  synthesis semantics.
- Expression layer only; the circuit-level `rtlSkidAbs4` is not re-checked.
- Detection only; no X-optimism removal.
- The `N = 1` skid oracle is a regression, not a soundness theorem.

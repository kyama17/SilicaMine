# G0 novelty check: `xoptimism-check` — a machine-checked syntactic X-optimism checker for the four-state expression layer

- **Task id**: `xoptimism-check` (issue [#40](https://github.com/kyama17/SilicaMine/issues/40))
- **Date**: 2026-12-02
- **Stage-1 source**: issue #40 comment
  <https://github.com/kyama17/SilicaMine/issues/40#issuecomment-7344577650>
- **Model base (frozen)**: `SilicaMine/Spec/XFreeRefinement.lean`
  (SHA-256 `a1667ac4e87ce921312975710b28eb5b270c2a412f1ee8be2a24e6f586f3390a`)
  and `SilicaMine/Spec/RtlSkid.lean`
  (SHA-256 `2f2fa4bef45c06520b868bb90ad2ca1bb515cc2c3cfc4b8589c1c3e12339e3d7`)
- **New module**: `SilicaMine/Spec/XOptimismCheck.lean` (created at Stage 3)

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION + artifact** (hardware-semantics checker); not `verified-novel-candidate` |
| Duplicate? | **No direct hit.** No paper, artifact or Lean development was found that machine-checks a syntactic X-optimism checker with a conservativeness witness |
| Mathematical novelty | **None claimed.** The soundness argument is textbook abstract interpretation over a four-element lattice; the value tables are LRM folklore. The content is the *domain*, the *syntactic merge rule*, the *correlation witness*, and the *finite classification* |
| Artifact novelty | (i) a four-point domain `{cst 0, cst 1, taint, top}` whose transfer functions reflect X-masking (`0 & X = 0`, `1 | X = 1`) and the `mux` merge rule; (ii) `taint_sound`, machine-checked soundness under an X-free environment; (iii) `taint_conservative`, a concrete correlation witness `a | (x & a)` that the checker rejects although the expression is X-free; (iv) a `decide` classification of all 3,558 expressions with ≤5 nodes, 0 unsound and 32 conservative; (v) the `N = 1` skid oracle (48 reachable states, 3,072 closure checks, 144 output checks) as a separate regression |
| Proceed to Stage 3? | **Yes** — G0 passes. The checker is sound and demonstrably not a restatement of `XFree`: it rejects 32 semantically safe expressions, and the classification has no unsound case |
| `mine_map.py check` | `SIMILAR_EXISTS` (exit 12); the only related target is our own `spec_xfree_refinement` |
| Scope | **Expression layer only.** No circuit-level checker, no parser, no vectors, no IEEE-conformant semantics, no X-optimism removal |

## 2. Query log (2026-12-02)

| # | Source | Query / DOI | Result |
| --- | --- | --- | --- |
| 1 | `scripts/mine_map.py check --external` | `syntactic X-optimism checker four-state expression layer` | `SIMILAR_EXISTS` (exit 12); only `spec_xfree_refinement` (this repo) |
| 2 | Crossref DOI | `10.1145/3622805` | *The Essence of Verilog: A Tractable and Tested Operational Semantics for Verilog* (λV), OOPSLA 2023 |
| 3 | Crossref DOI | `10.1145/3720484` | *The Simulation Semantics of Synthesisable Verilog*, OOPSLA 2025 |
| 4 | Crossref DOI | `10.1145/3763084` | *Revamping Verilog Semantics for Foundational Verification*, OOPSLA 2025 |
| 5 | Crossref DOI | `10.1145/3437992.3439916` | *Lutsig: a verified Verilog compiler for verified circuit development*, CPP 2021 |
| 6 | Web / SNUG archive | `Salz SNUG 2012 X-optimism T-merge X-merge` | *X-Optimism Elimination during RTL Verification*, SNUG 2012 (PDF, no DOI) |
| 7 | Web / DVCon archive | `Sutherland DVCon 2013 X-optimism` | *I'm Still In Love With My X! (but, do I want my X to be an optimist, a pessimist, or eliminated?)*, DVCon 2013 (PDF, no DOI) |
| 8 | Web / arXiv | `2601.11408` | *Qihe: A General-Purpose Static Analysis Framework for Verilog* (2026), including an x-prop analysis |
| 9 | GitHub code search | `FourState language:lean` | only a power-systems `FourState` and a phylogenetics `FourState`; **no Verilog four-state value type** |
| 10 | GitHub code search | `"X-optimism"` | prose docs (including a SystemVerilog design-target doc in `thomasnormal/proglib`), **no Lean checker** |
| 11 | GitHub code search | `"XFree" language:lean` | Wasm, Mathlib prefix-free codes, a concurrency `XFree`; **no hardware X-free predicate** |
| 12 | GitHub code search | `"four-state" Verilog Lean` | no hit |

The live search was deliberately narrow: the claim is not “first four-state
Verilog semantics” (λV, Lööw, Qihe already exist) and not “first X-optimism
taxonomy” (Salz, Sutherland).  The falsifier is “a machine-checked *syntactic*
checker with a soundness theorem and a conservativeness witness for the
expression layer”.  No such artifact was found.

## 3. Prior art and the exact gap

| Work | Venue / year | DOI / id | What it establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| Salz, *X-Optimism Elimination during RTL Verification* | SNUG 2012 | PDF only | T-merge / X-merge simulation modes eliminate incorrect X-optimistic behaviour; the same merge intuition as our `mux` rule | Simulator modes and tool recipes; no static checker, no theorem, no conservativeness witness |
| Sutherland, *I'm Still In Love With My X!* | DVCon 2013 | PDF only | Taxonomy of X-optimism/X-pessimism, assertion and coding guidance | Methodology and examples; no machine-checked soundness |
| Chen et al., λV | OOPSLA 2023 | `10.1145/3622805` | Four-value bit operational semantics, interpreter, Icarus conformance | Defines four-state *execution*; no static checker, no soundness theorem, no Lean 4 artifact |
| Lööw, *The Simulation Semantics of Synthesisable Verilog* | OOPSLA 2025 | `10.1145/3720484` | Repaired four-state simulation semantics, VV proofs | No X-optimism checker; mechanised metatheory left as future work |
| Choi–Kim–Kang, *Revamping Verilog Semantics for Foundational Verification* | OOPSLA 2025 | `10.1145/3763084` | Rocq cycle-level semantics, scheduling equivalence, modular verification | Values are two-state `SZ := (Z, width, signed)`; no X/Z, no four-state abstraction |
| Lööw–Myreen, Lutsig | CPP 2021 | `10.1145/3437992.3439916` | Verified Verilog → circuit compiler | Two-state + nondeterminism; no four-state source semantics |
| Chen et al., Qihe | arXiv 2026 | `2601.11408` | General-purpose Verilog static-analysis framework with an x-prop analysis | Rule/analysis based; no public machine-checked soundness theorem and no conservativeness witness for a taint domain |
| Commercial lint (SpyGlass, Ascent Lint, Jasper X-Prop) | current | — | Rule-based X-propagation / X-optimism detection | Proprietary; no public soundness proof or artifact |
| SilicaMine #14, `Spec.XFreeRefinement` | this repo, 2026 | — | Four-state semantics, scoped `XFree`, skid refinement, necessity witness | **No syntactic checker.** It is the semantic base, and Stage 1 established that a circuit-level checker would restate `rtlSkidAbs4` |

**Exact remaining claim.**  For the one-bit, parser-independent four-state
expression language of `Spec.XFreeRefinement`:

1. a four-point abstract domain `Dom = {cst 0, cst 1, taint, top}` with
   `γ(cst b) = {ofBool b}`, `γ(taint) = {0,1}`, `γ(top) = {0,1,X,Z}`, and
   transfer functions `andA`, `orA`, `notA`, `muxA` that are sound for the
   masking-aware `and4`, `or4`, `not4`, `mux4`;
2. a syntactic checker `taint e := absE e (fun _ => .taint)` and the
   machine-checked theorem
   `taint_sound : taint e ≠ .top → ∀ ρ, (∀ n, XFree (ρ n)) → XFree (eval4 e ρ)`;
3. a concrete **conservativeness witness**: `taint (a | (x & a)) = .top`,
   although the expression is X-free for every Boolean `a`;
4. a finite classification of all expressions with ≤5 nodes, `decide`-checked:
   `3558` total, `1716` accepted and safe, `32` conservative, **`0` unsound**,
   `1810` rejected and semantically unsafe;
5. the `N = 1` skid oracle as a separate check: `48` reachable four-state
   states, `48 × 64 = 3072` transition-closure checks, `48 × 3 = 144` output
   checks.

Items 1–2 are standard abstract interpretation; the artifact is 3–5.  No prior
work combines a machine-checked sound syntactic checker, a concrete
conservativeness witness, and a finite soundness/conservativeness table.

## 4. Frozen contract (probe-verified shapes)

Module `SilicaMine.Spec.XOptimismCheck`, importing the frozen
`SilicaMine.Spec.XFreeRefinement` (which imports `Spec.RtlSkid`).  The frozen
file is not modified.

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

theorem sound {d : Dom} {v : FourState}
    (h : gamma d v) (hne : d ≠ .top) : XFree v
end Dom
```

The transfer functions are the set-images with the masking rules:

```lean
def andA : Dom → Dom → Dom
  | .cst false, _ => .cst false
  | _, .cst false => .cst false
  | .cst true, d => d
  | d, .cst true => d
  | .taint, .taint => .taint
  | _, _ => .top

def orA : Dom → Dom → Dom
  | .cst true, _ => .cst true
  | _, .cst true => .cst true
  | .cst false, d => d
  | d, .cst false => d
  | .taint, .taint => .taint
  | _, _ => .top

def notA : Dom → Dom
  | .cst b => .cst (!b)
  | .taint => .taint
  | .top => .top

def muxTop : Dom → Dom → Dom
  | .cst b, .cst b' => if b = b' then .cst b else .top
  | _, _ => .top

-- `same` records *syntactic* equality of the two branch expressions.
def muxA : Dom → Dom → Dom → Bool → Dom
  | .cst false, _, f, _ => f
  | .cst true, t, _, _ => t
  | .taint, t, f, _ => Dom.join t f
  | .top, t, f, true => t
  | .top, t, f, false => muxTop t f
```

`muxA` is deliberately not a pure operation on `Dom`: when the condition may
be `X`/`Z`, the LRM merge returns a branch only if the two branches are the
**same expression**, and syntactic equality is stronger than equality of
abstract values (both `taint` values may denote different bits).  The checker
therefore uses a small syntactic equality `Expr.eq` with
`Expr.eq_iff : Expr.eq a b = true ↔ a = b`; this is the exact Stage-1 “構文等しい”
rule, not an approximation.

```lean
def absE : Expr → (Nat → Dom) → Dom
  | .lit .zero, _ => .cst false
  | .lit .one, _ => .cst true
  | .lit _, _ => .top
  | .var n, ρA => ρA n
  | .and a b, ρA => andA (absE a ρA) (absE b ρA)
  | .or a b, ρA => orA (absE a ρA) (absE b ρA)
  | .not a, ρA => notA (absE a ρA)
  | .mux c t f, ρA =>
      muxA (absE c ρA) (absE t ρA) (absE f ρA) (Expr.eq t f)

def taint (e : Expr) : Dom := absE e (fun _ => .taint)
```

### Headline

```lean
theorem taint_sound (e : Expr) (ρ : Nat → FourState)
    (hρ : ∀ n, XFree (ρ n)) (h : taint e ≠ .top) :
    XFree (eval4 e ρ)
```

The environment hypothesis `hρ` is **mandatory**: without it,
`taint (.var 0) = .taint ≠ .top` while `ρ 0 = .x` is not X-free.  The exact
acceptance predicate is `taint e ≠ .top`, which accepts `cst 0`, `cst 1` and
`taint`; the narrower form `taint e = .cst false ∨ taint e = .cst true` is a
corollary but would reject the 1,716 expressions whose result is `taint`.

### Conservativeness witness

```lean
def corrWitness : Expr :=
  .or (.var 0) (.and (.lit .x) (.var 0))

theorem taint_conservative :
    taint corrWitness = .top ∧
    ∀ a : Bool, XFree (eval4 corrWitness
      (fun n => if n = 0 then ofBool a else .zero))
```

For `a = 0` the expression is `0 | (X & 0) = 0`; for `a = 1` it is
`1 | (X & 1) = 1`.  The checker loses the correlation between the two
occurrences of `a` and returns `top`.  By contrast, `x & 0` and `mux x 1 1`
are **accepted** (`cst false` and `cst true`), so they are not witnesses for
this domain.

## 5. Finite classification (probe-verified)

The enumerator is structural (not well-founded recursion), so the kernel can
reduce it for `decide`:

```lean
def leaves : List Expr :=
  [.lit .zero, .lit .one, .lit .x, .lit .z, .var 0, .var 1]

def exprsOfSizeList (prev : List (List Expr)) : Nat → List Expr
  -- `pick k` is the list of expressions of exactly `k` nodes
def exprsUpTo : Nat → List (List Expr)   -- sizes 1..n
def allExprs : List Expr := (exprsUpTo 5).flatten
```

`allExprs` has **3,558** elements.  The oracle quantifies over the four
assignments of the two variables (`xfreeB` decides `XFree` on the concrete
result), and the four classes are computed by `List.filter`:

| Class | Count |
| --- | --- |
| accepted and semantically safe | **1,716** |
| conservative (checker `top`, oracle safe) | **32** |
| unsound (checker accepts, oracle unsafe) | **0** |
| rejected and semantically unsafe (both reject) | **1,810** |
| total | **3,558** |

The same table is a `decide` theorem (no `native_decide`, hence no
`Lean.ofReduceBool` axiom):

```lean
example : allExprs.length = 3558 := by decide
example : acceptedExprs.length = 1716 := by decide
example : conservativeExprs.length = 32 := by decide
example : unsoundExprs.length = 0 := by decide
example : rejectedExprs.length = 1842 := by decide
```

(`rejectedExprs` is the 1,842 expressions with `taint e = .top`; the 32
conservative ones are a subset, leaving 1,810 both-rejected.)

### Correction to the Stage-1 percentage

Stage 1 reported “conservativeness 32/3558 (1.8%)”.  The count is right; the
denominator in the percentage is not.  `32/3558 ≈ 0.90%` of **all** enumerated
expressions, while `32/1748 ≈ 1.83%` of **semantically safe** expressions
(`1748 = 1716 accepted + 32 conservative`).  The contract uses the explicit
counts, not a percentage.

### `N = 1` skid oracle (separate, `audit/oracle.lean`)

The expression-layer checker is also run against the concrete four-state skid
model; this is an oracle/regression, **not** a circuit-level soundness claim.

- `allStates4` has `4^4 = 256` states; `allInputs4` has `4^3 = 64` inputs.
- Closure from `rtlSkidInit4` reaches **48** states (maximum BFS depth 5).
- `48 × 64 = 3,072` transition checks: every successor of every reachable
  state is reachable.
- `48 × 3 = 144` output checks: for each reachable state, the abstract
  evaluation of each output expression agrees with `XFree` on the concrete
  output (`outValid` and `inReady` are safe; `outData` may be `X`).

The reachable-state, input and closure counts 48/64/3,072 were reproduced
exactly by an independent Python BFS and by a Lean `#eval`/`decide` probe; the
144 output checks are the Stage-3 `48 × 3` obligation, not yet a checked
agreement claim.

## 6. Acceptance plan (G1–G5)

- **G1**: contract lint passes; the target statement contains no
  `True`/`False`/`sorry`/`admit`; `nl_spec` is non-empty.
- **G2**: `lake env lean` on the skeleton with `set_option autoImplicit false`;
  all frozen signatures elaborate.
- **G3**: `lake build SilicaMine.Spec.XOptimismCheck` exits 0; zero
  `sorry`/`admit`/custom `axiom`; `#print axioms taint_sound` is within
  `[propext, Classical.choice, Quot.sound]` (probe:
  `taint_sound` uses exactly that set; `taint_conservative` uses
  `[propext, Quot.sound]`).
- **G4**: `scripts/audit_runner.py research/tasks/xoptimism-check`:
  - `audit/vacuity.lean`: a concrete X-free expression (`lit .zero`), a
    concrete X-tainted expression (`lit .x`, and `var 0` at `ρ 0 = .x`), the
    two accepted masking cases (`x & 0`, `mux x 1 1`), and the witness
    `a | (x & a)` at both `a = 0` and `a = 1`.
  - three mutants (all killable):
    1. `and` without the masking rule (`0 & top ↦ top`), killed by the
       precision witness `taint (.and (.lit .zero) (.lit .x)) = .cst false`
       (the mutant returns `top`);
    2. `mux` returning the first branch when the condition is `top`, killed
       by soundness on `mux (lit .x) (lit .one) (lit .zero)`: the mutant
       accepts as `cst true`, but `eval4` is `X` (not X-free);
    3. `taint` returning `top` for everything, killed by
       `taint (.lit .zero) = .cst false` and by the classification count
       (`1716 ≠ 0`).
    The first and third are *precision* mutants: they remain sound but are
    rejected by the precision/classification spec, not by `taint_sound`.
  - optional independent verifier: `scripts/crosscheck/xoptimism-check.py`
    enumerates the 3,558 expressions and recomputes the four counts in
    Python, with no Lean import.
- **G5**: merge into `main`, wire imports and `#print axioms`, run
  `bash scripts/verify.sh`, refresh indexes.

## 7. Non-claims (to be copied into `contract.json`)

- Expression layer only.  There is **no** `Circuit → Bool` checker; a
  circuit-level checker would restate `rtlSkidAbs4` and is deliberately out of
  scope.
- The semantics is our shallow one-bit four-state model, **not**
  IEEE-1800-conformant; no vectors, parser, tri-state resolution, delays,
  memories, or synthesis semantics.
- Detection only; **no X-optimism removal** and no claim that the checker
  improves a design.
- Soundness is standard abstract interpretation.  The novelty is the domain,
  the syntactic merge rule, the correlation witness and the classification.
- The `N = 1` skid oracle is a regression/oracle, **not** a circuit-level
  soundness claim.
- No full-Verilog claim and no claim of being the first four-state semantics.

## 8. Verdict

**G0 passes; proceed to Stage 3.**  The checker is sound (`taint_sound`), is
not a restatement of `XFree` (32 conservative expressions), has a concrete
witness (`a | (x & a)`), and the finite table has **0 unsound cases**.  The
exact counts and Lean shapes are reproduced in the probe and are ready to be
frozen in `contract.json`.

# G0 novelty check: `xfree-refinement` — four-state → two-state refinement with an X-free witness

- **Task id**: `xfree-refinement` (issue [#14](https://github.com/kyama17/SilicaMine/issues/14))
- **Date**: 2026-11-29
- **Source**: issue #14 "[theme] 4-state → 2-state refinement with an X-free witness",
  Stage-1 comment <https://github.com/kyama17/SilicaMine/issues/14#issuecomment-7257298862>
- **Model base**: `SilicaMine/Spec/RtlSkid.lean`
  (SHA-256 `2f2fa4bef45c06520b868bb90ad2ca1bb515cc2c3cfc4b8589c1c3e12339e3d7`)
  and its abstract target `SilicaMine/Protocol/SkidBuffer.lean`
  (SHA-256 `2c1017abe268fd9f8d2065b647069e102df7d618d0d1ee77286d797ef6e3c653`)
- **Plan position**: `docs/rtl_link_plan.md` §8.2, ladder version **V2**
  (4-state / X/Z → 2-state refinement) and §8.4 item 2.

## 1. Verdict

| Field | Value |
| --- | --- |
| Classification | **REFORMALIZATION + artifact** (hardware-semantics link); not `verified-novel-candidate` |
| Duplicate? | **No direct hit** — no paper or artifact was found that machine-checks a 4-state → 2-state abstraction theorem with a scoped X-free predicate and a necessity witness |
| Mathematical novelty | **None claimed.** The value tables are LRM folklore; the expression homomorphism is a finite table check. The content is the *scoped predicate*, the *sequential invariant*, and the *counterexample*. |
| Artifact novelty | (i) `alpha_eval4`: an unconditional expression homomorphism into a **masking-aware** `Option Bool` semantics; (ii) `rtlSkid_xfree_trace`: the 4-state skid-buffer trace abstracts to the existing 2-state `rtlSkidRun` under XFree on sampled controls, `valid = 1` registers and observed outputs; (iii) `rtlSkid_xfree_necessary`: a concrete X-optimism witness where the 4-state observation is unknown and the two total collapses `X ↦ 0` / `X ↦ 1` emit different bits. |
| Proceed to Stage 3? | **Yes** — G0 passes; the contract is non-vacuous and the witness shows the hypothesis cannot be dropped |
| `mine_map.py check` | `SIMILAR_EXISTS` (exit 12); the only related target is our own `spec_rtl_skid` |

## 2. Query log (2026-11-29)

| # | Source | Query | Result |
| --- | --- | --- | --- |
| 1 | `scripts/mine_map.py check --external` | `4-state Verilog semantics X-optimism two-state refinement` | `SIMILAR_EXISTS` (exit 12); only `spec_rtl_skid` (this repository). No external duplicate, no MINE lock |
| 2 | Crossref | `Revamping Verilog Semantics` | `10.1145/3763084`, *Revamping Verilog Semantics for Foundational Verification*, 2025 |
| 3 | Crossref | `Simulation semantics Verilog Lööw` | `10.1145/3720484`, *The Simulation Semantics of Synthesisable Verilog*, 2025; `10.1145/3437992.3439916`, *Lutsig*, 2021 |
| 4 | Crossref | `lambda V Verilog operational semantics` | only older operational-semantics papers; λV is cited from the Stage-1 DOI `10.1145/3622805` |
| 5 | GitHub code search | `FourState language:Lean` | only unrelated `FourState` (power-systems model, graphical zonotopes). **No Verilog 4-state value type** |
| 6 | GitHub code search | `"XFree" language:Lean` | only Wasm, category theory, PDL. **No hardware X-free predicate** |
| 7 | GitHub code search | `eval4 language:Lean` | only arithmetic/curve `eval4`; **no Verilog evaluator** |
| 8 | Stage-1 artifact inspection | Rocq 2025 artifact, `src/Lib/SZ.v` | `SZ := (Z, width, signed)` — a **2-state** value; no X/Z, no 4-state abstraction |
| 9 | Stage-1 arXiv/OpenAlex/Semantic Scholar | λV / Lööw / Lutsig / Sparkle / Rtl2lean / ARCH / VerilLean | see §3; none contains a 4-state → 2-state theorem |

The live searches were deliberately narrow: the claim is not "first 4-state
Verilog semantics" (λV and Lööw already have one) but "first machine-checked
*abstraction theorem plus necessity witness* for a concrete sequential RTL
block".  A search that only looks for "4-state Verilog" would therefore be the
wrong falsifier.

## 3. Prior art and the exact gap

| Work | Venue / year | DOI / id | What it establishes | Why it does not close the gap |
| --- | --- | --- | --- | --- |
| Choi–Kim–Kang, *Revamping Verilog Semantics for Foundational Verification* | OOPSLA 2025 | `10.1145/3763084` | LFP cycle semantics, scheduling equivalence/coherence, confluence, race-free predicate; RISC-V case study | The artifact value is `SZ := (Z, width, signed)`, i.e. **2-state**. No X/Z values, no 4-state execution, no `XFree` predicate, no abstraction theorem |
| Chen et al., λV | OOPSLA 2023 | `10.1145/3622805` | 4-value bit operational semantics, Java interpreter, Icarus conformance | Defines 4-state *execution*; no relation to a 2-state model, no X-free condition, no Lean 4 artifact |
| Lööw, *The Simulation Semantics of Synthesisable Verilog* | OOPSLA 2025 | `10.1145/3720484`, arXiv:2502.19348 | Repaired 4-state simulation semantics, VV proofs | No 2-state abstraction theorem; the paper explicitly leaves mechanised metatheory as future work |
| Lööw–Myreen, *Lutsig* | CPP 2021 | `10.1145/3437992.3439916` | Verified Verilog → circuit compiler | Discards 4-state and works with **2-state + nondeterminism**; no 4-state source semantics to abstract from |
| Bening, two-state methodology | DAC 1999 | `10.1145/309847.310024` | Methodology for 2-state simulation | No formal theorem, no X-free predicate |
| Zhao et al., formal X-propagation application | DVCon 2014 | PDF only | Tool for detecting X-optimism | No machine-checked refinement or necessity proof |
| Sutherland / Salz, X-optimism taxonomy | DVCon 2013 / SNUG 2012 | PDF only | Classification and removal recipes | Tool/methodology, not a theorem |
| Laeufer, PhD thesis | Berkeley 2024 | EECS-2024-157 | 4-state simulation is neither sound nor complete for synthesis; synthesis–simulation mismatch | Empirical/architectural; no formal abstraction relation |
| Sparkle / Rtl2lean / ARCH / VerilLean | 2024–2026 | arXiv:2607.16855, 2604.05983, etc. | Lean 4 HDLs, RTL→Lean translation, `BitVec` semantics | All 2-state (`BitVec` / `SZ`); no 4-state carrier and no X-free abstraction |
| SilicaMine `Spec.RtlSkid` | this repo | — | 2-state one-step and trace for the skid buffer | The **target** of the abstraction; it has no X/Z |

**Exact remaining claim.**  For a one-bit, parser-independent 4-state subset:

1. a **masking-aware** `Option Bool` semantics (`0 & X = 0`, `1 | X = 1`,
   `X ?: X = X`) and the *unconditional* homomorphism
   `alpha (eval4 e ρ) = eval2 e (alpha ∘ ρ)`;
2. a **scoped** `XFree` predicate — sampled `inValid`/`outReady`, every
   `valid = 1` register, and the observed output; data in a `valid = 0`
   register may be `X` — and the sequential theorem
   `rtlSkidAbs4 (rtlSkidRun4 inp t) = some (rtlSkidRun inp2 t)` for all `t`;
3. a **necessity witness**: with `inData = X` under `inValid = 1`, the
   4-state observation is unknown, while the two total collapses `X ↦ 0` and
   `X ↦ 1` emit `some false` and `some true` at the same cycle, so no single
   2-state trace agrees with both.

Items 1 and 3 are small; item 2 is the artifact.  No prior work combines them.

## 4. Frozen 4-state semantics and contract

Module `SilicaMine.Spec.XFreeRefinement` (new), importing the frozen
`SilicaMine.Spec.RtlSkid` and `SilicaMine.Protocol.SkidBuffer`.

### 4.1 Values and expression semantics

```lean
inductive FourState | zero | one | x | z

def alpha : FourState → Option Bool
  | .zero => some false
  | .one  => some true
  | .x    => none
  | .z    => none

def isTrue : FourState → Bool          -- simulation truth: only `.one`
  | .one => true
  | _    => false

def and4 / or4 / not4 / mux4 : ...     -- LRM tables, X-masking on 0/1
inductive Expr | lit | var | and | or | not | mux
def eval4 : Expr → (Nat → FourState) → FourState
def eval2 : Expr → (Nat → Option Bool) → Option Bool   -- masking-aware
```

`isTrue` is used for **procedural `if`** in the RTL step (Verilog simulation
treats `X`/`Z` as falsey); `mux4` is used for the expression-level `?:`, where
the LRM merges equal branches and yields `X` for different branches.

### 4.2 Signals and the 4-state skid transition

```lean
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

`rtlSkidStep4` mirrors `rtlSkidStep` branch for branch.  `rtlSkidAbs4` returns
`none` if a valid bit is unknown or if a register with `valid = 1` holds an
unknown value; the data of a `valid = 0` register is ignored, exactly as in
`rtlSkidAbs`.

### 4.3 Contract theorems

```lean
theorem alpha_eval4 (e : Expr) (ρ : Nat → FourState) :
    alpha (eval4 e ρ) = eval2 e (fun n => alpha (ρ n))

theorem rtlSkid_xfree_trace (inp : Nat → SkidInput4)
    (inp2 : Nat → SkidInput Bool)
    (hinp : ∀ t, (inp t).to2 = some (inp2 t)) :
    ∀ t, rtlSkidAbs4 (rtlSkidRun4 inp t) = some (rtlSkidRun inp2 t)

theorem rtlSkid_xfree_necessary :
    ∃ (inp : Nat → SkidInput4) (t : Nat),
      ¬ xfreeInput (inp 0) ∧
      rtlSkidAbs4 (rtlSkidRun4 inp t) = none ∧
      alpha (rtlSkidOut4 (rtlSkidRun4 inp t)).outData = none ∧
      (∀ k : Bool,
        (rtlSkidOut (rtlSkidRun (fun s => collapseInput k (inp s)) t)).outData = some k)
```

The witness stream is `xInp 0 = { inValid := 1, inData := X, outReady := 0 }`,
then idle.  At `t = 1` the main register is `(valid = 1, data = X)`, so
`rtlSkidAbs4` is `none`; the `X ↦ 0` and `X ↦ 1` completions output
`some false` and `some true`.  This is the property that **fails without
XFree**.

## 5. Non-claims

- **No parser and no full Verilog/SystemVerilog semantics.**  The AST is the
  existing `Expr`/`RtlSkid` subset; SV→model transcription remains trusted
  (see `docs/rtl_link_plan.md`).
- **One-bit values only.**  No vectors, `Fin`-indexed words, multi-bit
  arithmetic, part-selects, memories, or signedness.
- **`Z` is undriven only.**  `alpha` treats `Z` like `X`; tri-state resolution
  and multiple drivers are out of scope.
- **No synthesis semantics and no Icarus claim.**  The necessity witness is a
  statement about the Lean model, not a co-simulation result.
- **`alpha_eval4` is a table check.**  It is a supporting lemma, not the
  novelty.
- **No universal impossibility theorem.**  The witness shows the two natural
  total collapses disagree; it does not quantify over every conceivable
  2-state model.
- **No claim of mathematical novelty.**  Classification is
  `REFORMALIZATION + artifact`.

## 6. Kill criterion (checked)

The issue's kill criterion has three triggers; none fires:

1. **"A parser is needed."**  No: the target is the existing `RtlSkid` AST;
   the expression layer is a five-constructor `Expr`.
2. **"XFree is just 'no X anywhere', so the theorem is trivial."**  No:
   `XFree` deliberately allows `X` in `valid = 0` data, and the theorem is a
   sequential invariant over data routing.  The witness shows that dropping
   the `valid = 1` data condition breaks `rtlSkidAbs4` at `t = 1`.
3. **"The theorem collapses to `alpha_eval4`."**  No: the trace theorem needs
   the one-step case analysis `rtlSkid_xfree_step` over the five control bits
   (`mainValid`, `skidValid`, `inValid`, `outReady`, and the data guard), and
   the base/step induction.

If Stage 3 cannot close `rtlSkid_xfree_step` within budget, the fallback is to
keep `alpha_eval4` + the witness as a smaller artifact and **not** claim the
sequential trace; that fallback is still above the "table check only" kill
line, but it is weaker.

## 7. Feasibility evidence (Lean 4.36, Mathlib)

A standalone probe is at `/tmp/opencode/issue14/SeqProbe.lean`; it imports
`SilicaMine.Spec.RtlSkid` and typechecks with `lake env lean` (exit 0, only the
expected `sorry` warning on `rtlSkid_xfree_step`).  It fixes the exact names
above and proves:

- `alpha_eval4` (complete proof, table case split);
- `rtlSkidAbs4_init : rtlSkidAbs4 rtlSkidInit4 = some (rtlSkidInit (α := Bool))`;
- `rtlSkid_xfree_trace` by induction, assuming `rtlSkid_xfree_step`;
- the witness arithmetic by `rfl`:
  `¬ xfreeInput (xInp 0)`,
  `rtlSkidAbs4 (rtlSkidRun4 xInp 1) = none`,
  `alpha (rtlSkidOut4 …).outData = none`,
  and the two collapsed outputs `some false` / `some true`.

The one-step lemma is a finite case split, but the naive script
`cases` on all seven four-valued fields followed by `simp_all` is too slow for
the kernel (it timed out at 900 s in the probe).  The structured route is:

1. invert `hs : rtlSkidAbs4 s = some s2` into
   `alpha s.mainValid = some s2.mainValid`,
   `alpha s.skidValid = some s2.skidValid`, and the two data guards;
2. invert `hi : (i).to2 = some i2` into
   `alpha i.inValid = some i2.inValid`,
   `alpha i.outReady = some i2.outReady`, and the data guard;
3. `cases` only on the resulting **Booleans** (2⁵ control combinations) and
   `simp [rtlSkidStep4, rtlSkidStep, rtlSkidAbs4, SkidInput4.to2, isTrue,
   alpha, and4, not4]`.

The two inversion lemmas are the only extra work.  This is a proof-engineering
task, not a modelling risk; a 5-way `cases` probe already reduced every
control branch to the data-guard goals.

## 8. Decision

**Proceed to Stage 3 (`stage:3-mining`).**  The contract is pinned, the
prior-art gap is exact, the witness is concrete, and the Lean names are
typechecked.  The Stage-3 work is the one-step lemma, the audit (vacuity + three
mutants), and the integration into `SilicaMine.lean`.

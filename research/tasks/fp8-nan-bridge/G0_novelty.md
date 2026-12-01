# G0 novelty check: `fp8-nan-bridge` — a value-level bridge from the SilicaMine E4M3 surrogate to FloatLib

- Issue: [#36](https://github.com/kyama17/SilicaMine/issues/36) (`[theme] FP8 の NaN 意味論との橋渡し (C02)`)
- Stage 1 survey: [issue comment 7328395718](https://github.com/kyama17/SilicaMine/issues/36#issuecomment-7328395718)
- Depends on: `SilicaMine/Approx/FP8.lean` (the total surrogate `fp8ToReal`), `Approx/MXFP8.lean`
- External semantics: FloatLib `v4.2.0` = commit `977034049972c6d559debd6ba7603b9619ec98df` (MIT)
- Date: 2026-12-02

---

## 1. Verdict

**`REFORMALIZATION`, library-integration/artifact only. Proceed to Stage 3 with the small scope (2–4 days).**

The topic is not a mathematical theorem.  It is a **consistency certificate for a
surrogate that the repository already uses**: `SilicaMine.Approx.fp8ToReal` assigns
*every* one of the 256 E4M3 codes a finite real, including the two OCP NaN codes.
FloatLib's `Model.toReal` is total in the same way but follows OCP: E4M3 has no
infinity and only `0x7F`/`0xFF` are NaN.  The two decoders therefore agree on
**exactly 254 codes**, and the two exceptions are precisely
`0x7F ↦ 480` vs `0` and `0xFF ↦ −480` vs `0`.

The new content is:

1. `fp8ToReal_eq_toReal_of_nonNan` — for every code that is not one of the two NaN
   codes, the surrogate equals FloatLib's value **with no side condition other than
   non-NaN** (the E4M3FN format has no infinity, so there is no `Option`/`WithTop`
   case to discharge);
2. `fp8IsNaN_iff` — the complement is **exactly** `{0x7F, 0xFF}`, a machine-checked
   count of the disagreeing codes rather than a Python observation;
3. `abs_fp8ToReal_le_448` — the surrogate's non-NaN range is `[−448, 448]`, sharp at
   `0x7E`, with the failure witness `|fp8ToReal 0x7F| = 480 > 448`;
4. the **pinned and audited wiring** of an external semantics library: revision,
   licences, axioms, import closure, CI cost and a fallback chain.

None of this is new mathematics.  A value-level E4M3 decoder already exists in
FloatLib, in `mlc-ai/tx-verify`, in `hiloopai/silmaril-lean` and in
`compute-verification/verity` (§3).  What does not exist is a statement about
*this* surrogate, whose two NaN codes carry the out-of-format values `±480`.

Kill criterion (1) of the issue does **not** fire: the pinned external semantics is
fetchable and byte-identical across `v4.2.0` and `main` (§3.1).  Criterion (3) fires
on the *error-bound* half, exactly as Stage 1 found: transporting
`mx_block_dot_error_bound` through the equality is a `rw`, so it is **excluded from
the contribution** and recorded as a non-claim (§6, C5).

---

## 2. What is actually new

| Statement / artefact | Status | New? |
| --- | --- | --- |
| E4M3 layout, bias 7, subnormal grid `2^-9`, `0x7F`/`0xFF` NaN | OCP OFP8 1.0 §5.1, §5.2.3; FloatLib `FloatFormat.e4m3` | no |
| A finite value decoder for E4M3 in Lean | FloatLib `Model.toReal`; tx-verify `Layout.decode_field_e4m3`; silmaril `exactValue?` | no |
| The surrogate `fp8ToReal` (total, NaN codes ↦ `±480`) | `SilicaMine/Approx/FP8.lean`, pre-existing | no |
| `¬isNaN x → fp8ToReal x = Model.toReal (ofNatBits x.toNat)` | **this task** | **yes** (for this surrogate) |
| `fp8IsNaN x = true ↔ x = 0x7F ∨ x = 0xFF` (exactly 2 codes) | **this task** | **yes** (for this predicate) |
| `¬isNaN x → |fp8ToReal x| ≤ 448`, attained at `0x7E` | **this task** | **yes** (sharpens the `e ≤ 14` hypothesis of `fp8_e4m3_round_error_bound`) |
| `0x7F ↦ 480`, `0xFF ↦ −480` witnesses; bridge fails on them | `sketches/Skeleton.lean`, proved | no (Stage 1 probe), now machine-checked in place |
| "error bounds are preserved" | one `rw` through the equality | **explicitly not claimed** |
| IEEE-754 conformance of the surrogate; hardware behaviour; NaN arithmetic | — | not claimed |

The single sentence that must travel with the paper/README: *on the 254 non-NaN E4M3
codes, the repository's total surrogate `fp8ToReal` coincides with FloatLib's
OCP-conformant decoder; on the two NaN codes it does not, and the discrepancy is
`480` vs `0` in either sign, outside the format's `[−448, 448]` range.*

---

## 3. Prior art (checked through live APIs, 2026-12-02)

### 3.1 The external semantics: FloatLib

| Item | Value | How verified |
| --- | --- | --- |
| Repository | `https://github.com/lean-dojo/FloatLib` | `gh api repos/lean-dojo/FloatLib` |
| Licence | MIT | `gh api … --jq .license.spdx_id` |
| Tag `v4.2.0` | annotated tag `ce83a913…` → commit `977034049972c6d559debd6ba7603b9619ec98df` (2026-11-27) | `gh api …/git/ref/tags/v4.2.0`, `…/commits/9770340…` |
| `main` after the pin | 1 commit ahead, **`README.md` only** | `gh api …/compare/9770340…main` → `ahead_by = 1`, `README.md modified` |
| `lean-toolchain` | `leanprover/lean4:v4.36.0` | checkout `/tmp/opencode/FLv420/lean-toolchain` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`) | `lake-manifest.json`, identical to this repository |
| Axiom policy | only `propext`, `Classical.choice`, `Quot.sound`; no `native_decide` in library proofs | `TRUST.md`; `#print axioms` on our probe |

Relevant declarations (paths relative to `FloatLib/Floats/Formats/BinaryInterchange/`):

- `Format/Catalog.lean:183` — `e4m3 : FloatFormat := .finiteMaxNaN 4 3`
- `Format/Properties.lean:125` — `minSubnormalExponent fmt = 1 - bias - fracWidth = -9`
- `Format/Properties.lean:265` — `maxFiniteFracField .finiteMaxNaN = fracMaskNat - 1 = 6`
- `Model/Carrier.lean:172,218` — policy-aware `isNaN`, `isFinite`
- `Model/RealSemantics.lean:130` — total `toReal`, *NaN and infinity map to `0`*
- `Model/Fields/Proof.lean:418,430,449` — closed forms for subnormal / normal / finite-normal fields
- `Dyadic/Decode.lean:48` — `toDyadic?`, the field decoder behind `toReal`
- `Floats/Formats/OCP/MX/Standard/Values.lean:53` — `maxNorm .e4m3 = 448`

FloatLib uses E4M3 itself only through `Floats.Formats.OCP.FP8.E4M3` (static-byte
arithmetic tables) and `Floats.Formats.OCP.MX.Standard` (MX block arithmetic).  The
`Profile.toReal_ofNatBits` theorem Stage 1 mentions is an **intra-library** decode
consistency lemma; no theorem in FloatLib relates its decoder to a third-party
surrogate.

### 3.2 Other formalisations of E4M3 / FP8

| Artifact | What it has | What it does not have |
| --- | --- | --- |
| OCP *8-bit Floating Point Specification* rev. 1.0 (2023-12-01), §5.1, §5.2.3 | normative layout, bias 7, no infinity, NaN = `0x7F`/`0xFF`, max finite `448` | no machine-checked statements |
| `mlc-ai/tx-verify`, `Core/Float/Format.lean` | `Layout.decode_field_e4m3` (finite patterns decode to `fieldVal`), `decode_binary_inj`; E4M3 has no Inf and NaN at all-ones | no bridge to an outside surrogate; its `decode` returns a `FVal` sum type, not `ℝ` |
| `hiloopai/silmaril-lean`, `Silmaril/Numeric/LowPrecision/Formats.lean` | `isNaNBits` with the `.e4m3fn` case; `exactValue? : … → Option ℚ` (none on NaN) | no bridge; no `ℝ` semantics |
| `compute-verification/verity`, `security/Definitions/Pouw/Fp8Atom/Atom.lean` | `e4m3_product_total`, NaN propagation in a trusted Hopper tensor-core model | no decoder equality |
| `brettkoonce/lean4-mlir`, `LeanMlir/E4M3Quant.lean`; `google/anneal`, `…/MlFormats/Canaries.lean` | E4M3 quantisation canaries / round-trip tests | no value-level equality theorem |
| `rutgers-apl/FLoPS` (Lean 4, P3109) | `binaryKpN` formats of the P3109 standard | no OCP E4M3 (4/3) layout — Stage 1's kill criterion (1) correctly did not fire |
| Flocq (Coq) | generic `FLX`/`FLT`/`FLX` rounding, no concrete 8-bit encoding | not importable into Lean; a restatement would be a transcription |
| Lean core `Float`, Mathlib | binary32/binary64 | no FP8 |

**Query log.**

| Query | Endpoint | Result |
| --- | --- | --- |
| `repos/lean-dojo/FloatLib` | GitHub API | MIT, `main`, pushed 2026-11-27 |
| `repos/lean-dojo/FloatLib/git/ref/tags/v4.2.0` | GitHub API | tag object `ce83a91…` |
| `repos/lean-dojo/FloatLib/compare/9770340…main` | GitHub API | `ahead_by = 1`, `README.md` only |
| `"E4M3" "isNaN" language:Lean` | GitHub code search | 69 hits; checked the 6 independent projects in §3.2, none is a bridge |
| `"E4M3" "binaryKp" language:Lean` | GitHub code search | 0 hits (FLoPS is P3109, not OCP E4M3) |
| `search=E4M3 formal semantics` | OpenAlex | 10 hits, nearest are format catalogues / conformance vectors (`arXiv:2606.09686`), no Lean/Coq bridge |
| `all:"E4M3" AND all:"Lean"` | arXiv API | 0 hits |
| `repos/lean-dojo/FLoPS` | GitHub API | 404; the repository is `rutgers-apl/FLoPS` |

---

## 4. The honest claim shape (re-checked)

Stage 1's probe proved the **witnesses** (`0x7F ↦ 480`, `0xFF ↦ −480`, `448 < 480`)
and the field-extraction lemma, but **not** the headline equality.  This stage
re-ran the question in a workspace that imports FloatLib `v4.2.0`:

- `E4M3 = .finiteMaxNaN 4 3` has **no infinity**: `Model.isInfinite ≡ false`, so
  `¬ isNaN` already implies `isFinite`, and `toReal` is the dyadic denotation — no
  `Option`, `WithTop` or sub-range hypothesis is needed.  The construction in the
  probe is a three-way case split on `fp8Exp x`:
  - `e = 0, m = 0`: both sides are `0` (`toReal` of the signed zero; the sign is
    erased on both sides);
  - `e = 0, m ≠ 0`: subnormal, `m · 2^-9 = m/512`;
  - `e ≥ 1`: normal, `(8+m) · 2^(e-10) = 2^(e-7) · (1 + m/8)`, where `e = 15, m ≤ 6`
    is finite in E4M3 and the finiteness hypothesis is discharged **from the
    non-NaN hypothesis** via `fp8IsNaN_eq_model_isNaN`.
- The only "new" proof content is bit-field bookkeeping (`expField`, `fracField`,
  `signBit` of `ofNatBits x.toNat`), which is discharged by `decide` over the 256
  codes, and one `zpow` identity.
- The probe is **green**: 32 theorems + 1 definition, exit `0`, 277 lines,
  `#print axioms` = `[propext, Classical.choice, Quot.sound]` for both the headline
  and the bound.  It is checked in as `sketches/Skeleton.lean`.

Therefore the statement shape is confirmed: **no side condition beyond
`fp8IsNaN x = false`**, no conversion, no sub-range, no `Option`.  This is the whole
reason the task is small.

---

## 5. Falsifiers

The task is killed or re-scoped if any of the following holds:

1. an existing Lean/Coq/Isabelle artefact states the equality for **this** surrogate
   (`fp8ToReal`) — none found; the nearest are value decoders for other models;
2. the equality fails at a non-NaN code — it cannot: the probe proves it for all 256
   codes under the hypothesis, and the crosscheck re-derives the table in exact
   rational arithmetic;
3. the pinned revision `9770340…` becomes unreachable **and** the vendored fallback
   is rejected — then kill (contract `dependency.fallback`);
4. the cold build of the pinned dependency exceeds 15 min on CI and the
   `actions/cache` step does not bring it under that — downgrade to a separate
   research workspace (contract `dependency.option_B`) or kill;
5. the statement cannot be proved without adding a hypothesis that hides a code
   (a sub-range, a conversion, an `Option`) — it can, so this is closed.

---

## 6. Claim boundary (non-claims, mirrored in `contract.json`)

- **C1** value-level bridge only: no statement about arithmetic, rounding or
  code-level equality.  Round-half-up vs round-to-nearest-even is irrelevant here and
  is *not* reconciled.
- **C2** E4M3 has no infinity; no NaN/Inf arithmetic is modelled or claimed.
- **C3** no claim that `fp8ToReal` is IEEE/OCP-conformant beyond the equality on the
  254 non-NaN codes.  In particular `0x7F ↦ 480` and `0xFF ↦ −480` are **not** E4M3
  values and the bound `448` is not a property of the surrogate on NaN codes.
- **C4** no hardware claim, no claim about MX block arithmetic, no claim that
  FloatLib's `toReal` is the OCP reference beyond the citations in §3.
- **C5** error-bound preservation is **not** claimed as a contribution: transporting
  `mx_block_dot_error_bound` through the equality is a 3–5 line `rw`.  If it is
  included at all it is a corollary in the PR body, never a headline.
- **C6** the rounding rule is frozen.  `roundToInt x = ⌊x + 1/2⌋` is
  round-half-toward-`+∞`, **not** truncation and **not** round-to-nearest-even.  Two
  existing theorems are tie-sensitive and must not be touched:
  `SparseMask.roundToInt_asym` (`3/2 ↦ 2`, `−3/2 ↦ −1`) and
  `MXScaleGap.roundToInt_eq_one_of_mem` (closed at `1/2`).  The bridge does not
  depend on rounding, but the contract freezes the rule so Stage 3 cannot "fix" it.

---

## 7. Dependency decision (summary; exact edits in `contract.json`)

`SilicaMine` gains one pinned `require`:

```toml
[[require]]
name = "floatlib"
git = "https://github.com/lean-dojo/FloatLib"
rev = "977034049972c6d559debd6ba7603b9619ec98df"
```

Stage 3 runs `lake update floatlib`, commits the resulting single `floatlib` entry
in `lake-manifest.json` (and verifies that **`mathlib` still appears exactly once** at
`fc4f59e5…`), imports only the 41-module leaf closure
(`Format.Catalog`, `Model.RealSemantics`, `Model.Fields.Proof`, `Model.Lean`), and
adds an `actions/cache` step keyed on the FloatLib rev for `.lake/packages/floatlib/.lake/build`.

- **Why not zero-cost**: CI already downloads Mathlib's cache, so network is assumed;
  the new cost is compiling ~41 modules / 11.5k lines of FloatLib.  In the probe the
  **full** `OCP/FP8/E4M3` closure (4 440 Lake targets, including kernels, tables and
  backends) had built 4 403 targets after ≈ 12 min wall on this 8-core machine (the
  run was then stopped); the bridge closure is a strict
  subset and is budgeted at ≤ 5 min cold, ≤ 30 s warm.
- **Fallback chain**: F1 re-pin to another commit/tag whose seven relevant files hash
  identically (recorded in the contract); F2 vendor the closure under `external/floatlib/`
  with per-file SHA-256 and the MIT licence, switch the `require` to the path; F3 kill.
  A transcription into `SilicaMine` is **not** an acceptable fallback: it would move
  the external semantics into our TCB and defeat the point of the certificate.

---

## 8. Stage-1 corrections

1. **The probe did not prove the headline.**  Its 8 declarations were the two
   witnesses, `448 < |480|`, `fp8Exp_ofExpMant`, and two `roundToInt` examples.  The
   equality `fp8ToReal x = Model.toReal (ofNatBits x.toNat)` is proved here for the
   first time (32 theorems, exit 0, §4).
2. **"254/256" is now a theorem**, not just a `fractions` count: `fp8IsNaN_iff` says
   the complement of the hypothesis is exactly `{0x7F, 0xFF}`.
3. **`0x7E ↦ 448` is the sharpness witness** and was missing from Stage 1's list; the
   bound `≤ 448` is attained, so it cannot be lowered to `240` or `449`.
4. **`Model.toReal` maps NaN to `0`**, confirmed at `RealSemantics.lean:130`; on
   `0x7F`/`0xFF` the RHS is `0`, not `480`/`−480`.
5. **Line numbers and paths** in Stage 1 are correct for `v4.2.0` (`Carrier.lean:172,218`,
   `RealSemantics.lean:130`, `Dyadic/Decode.lean:48`); the only precision worth adding
   is that `toDyadic?` is at line 48, not 57.

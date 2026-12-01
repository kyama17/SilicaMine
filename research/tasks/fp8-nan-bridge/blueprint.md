# Blueprint: `fp8-nan-bridge` — the E4M3 surrogate meets FloatLib

## Goal

Prove, for **every one of the 256 E4M3 codes except the two NaN codes**, that the
repository's total surrogate `fp8ToReal` equals FloatLib's OCP E4M3 value, and record
the two exceptional codes as exact counterexamples.  Nothing else.

The deliverable is one small module plus an audited external dependency:

```
SilicaMine/Approx/FP8Bridge.lean      (~230 lines, 1 def + ~20 theorems)
lakefile.toml                         (+ 4 lines: the pinned floatlib require)
lake-manifest.json                    (+ 1 package entry, mathlib still ×1)
research/tasks/fp8-nan-bridge/audit/  (vacuity + mutants)
scripts/crosscheck/fp8-nan-bridge.py  (exact-arithmetic 256-code table)
```

A complete reference proof of the mathematical content already exists in
`sketches/Skeleton.lean` (32 theorems + 1 def, 277 lines, exit 0 in the probe
workspace; axioms `[propext, Classical.choice, Quot.sound]`).  Stage 3 ports it,
adds the docstrings and the file header, and wires it into the build.

## Frozen interface

```lean
import Mathlib.Tactic
import SilicaMine.Approx.FP8
import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics
import FloatLib.Floats.Formats.BinaryInterchange.Model.Fields.Proof
import FloatLib.Floats.Formats.BinaryInterchange.Model.Lean

namespace SilicaMine.Approx
noncomputable section
open FloatLib.Floats.Formats.BinaryInterchange

/-- Bit-level E4M3 NaN test: exponent field 15 and mantissa field 7. -/
def fp8IsNaN (x : BitVec 8) : Bool := (fp8Exp x == 15) && (fp8Mant x == 7)

theorem fp8ToReal_eq_toReal_of_nonNan (x : BitVec 8) (h : fp8IsNaN x = false) :
    fp8ToReal x = Model.toReal (Model.ofNatBits (fmt := FloatFormat.e4m3) x.toNat)

theorem abs_fp8ToReal_le_448 (x : BitVec 8) (h : fp8IsNaN x = false) :
    |fp8ToReal x| ≤ 448
```

The production module writes `FloatFormat.e4m3` inline (the `E4M3` abbreviation in
the sketch is probe-local).  Do **not** restate the headline as an `iff`: the `iff`
is false at `0x7F`/`0xFF`, and that failure must stay visible in
`bridge_fails_on_nanCode`.

## Lemma DAG (leaf-first)

```
fp8IsNaN (def, frozen)
 ├── D1 fp8IsNaN_iff ............................ exactly {0x7F, 0xFF}        [decide over 256]
 ├── D2 fp8IsNaN_eq_model_isNaN ................. equals FloatLib's isNaN     [decide over 256]
 ├── D3 model_isFinite_of_nonNan ............... non-NaN ⇒ FloatLib finite    [D2 + rfl]
 │
 ├── F0 fp8Exp_lt_sixteen, fp8Mant_lt_eight .... field ranges                 [omega]
 ├── F1 model_ofNatBits_eq ..................... ofNatBits x.toNat = ofBits x [BitVec.ofNat_toNat]
 ├── F2 model_expField_eq, model_fracField_eq,
 │    model_signBit_eq ......................... field extraction             [decide over 256]
 ├── F3 ofFields_eq_ofNatBits .................. word = ofFields s e m         [F1,F2 + ofFields_signBit_expField_fracField]
 ├── F4 constant reductions .................... expWidth=4, fracWidth=3,
 │                                               bias=7, pow2 3=8, minSub=-9  [rfl / norm_num]
 │
 ├── A0 sign_ite_eq ............................ (if sign then -1 else 1) = fp8Sign [by_cases]
 ├── A1 fp8Mag_of_ne, fp8Mag_of_eq_zero ....... unfold fp8Mag / ite_eq_right
 ├── A2 normal_arith, normal_arith' ........... (8+m)·2^(e-10) = 2^(e-7)(1+m/8)
 │                                               [zpow_add₀ + field_simp]
 ├── A3 bpow_binaryRadix (FloatLib) ........... bpow 2 k = 2^k
 ├── A4 abs_fp8ToReal_eq_mag .................. |fp8ToReal| = fp8Mag
 │
 ├── T0 toReal_ofFields_zero .................. signed zero ↦ 0              [toReal_eq_zero_of_isZero]
 ├── T1 Model.toReal_ofFields_subnormal ....... (FloatLib) m·2^-9
 ├── T2 Model.toReal_ofFields_normal_of_isFinite (FloatLib) (8+m)·2^(e-7-3)
 │
 ├── H fp8ToReal_eq_toReal_of_nonNan .......... HEADLINE (cases e=0/m=0, e=0/m≠0, e≠0)
 │
 ├── B1 fp8Mant_le_six_of_nonNan .............. e=15 ∧ non-NaN ⇒ m ≤ 6
 ├── B2 abs_fp8ToReal_le_448 .................. HEADLINE BOUND (cases e=0, 1≤e≤14, e=15)
 │    └── sharpness: fp8ToReal_maxFinite (0x7E ↦ 448)
 │
 └── W1 fp8ToReal_nanCode_pos / _neg .......... 0x7F ↦ 480, 0xFF ↦ -480
      W2 model_toReal_nanCode_pos / _neg ...... 0x7F, 0xFF ↦ 0 (FloatLib)
      W3 bridge_fails_on_nanCode .............. 480 ≠ 0
```

`decide` appears only on closed `Bool`/`Nat` statements over `BitVec 8`; it is
kernel reduction (`of_decide_eq_true (Eq.refl true)`), not `native_decide`, and adds
no axiom.  This is deliberate: the two 256-code facts are cheaper and more robust
than a hand-written bit blow-up.

## Proof notes

**Headline.**  Rewrite the RHS with `← ofFields_eq_ofNatBits`, so both sides are
about `Model.ofFields e4m3 s e m` with `s = decide (128 ≤ x.toNat)`, `e = fp8Exp x`,
`m = fp8Mant x`.  Then:

1. `e = 0, m = 0`: `toReal_ofFields_zero` gives `0`; the surrogate's `fp8Mag` is
   `0/512 = 0`.
2. `e = 0, m ≠ 0`: `Model.toReal_ofFields_subnormal` gives
   `(if s then -1 else 1) * m * bpow 2 (-9)`; `bpow_binaryRadix` + `norm_num` give
   `m/512`; `sign_ite_eq` and `fp8Mag_of_eq_zero` close it.
3. `e ≠ 0`: `Model.toReal_ofFields_normal_of_isFinite` gives
   `(if s then -1 else 1) * (8+m) * bpow 2 (e - 7 - 3)`.  Its `isFinite` premise is
   `model_isFinite_of_nonNan x h` (E4M3 is `.finiteMaxNaN`, so `isFinite = !isNaN`).
   `bpow_binaryRadix`, `mul_assoc`, `normal_arith'` and `fp8Mag_of_ne` reduce it to
   `fp8Sign x * (2^(e-7) * (1+m/8))` on both sides.

The only non-bookkeeping step is `normal_arith'`:
`(8+m) · 2^(e-10) = 2^(e-7) · (1+m/8)`, from
`e-10 = (e-7) + (-3)`, `zpow_add₀`, `2^(-3) = 1/8`, `push_cast`, `field_simp`.

**Bound.**  `abs_fp8ToReal_eq_mag` removes the sign.  Case `e = 0`: `m/512 ≤ 7/512`.
Case `e = 15`: `fp8Mant_le_six_of_nonNan` gives `m ≤ 6`, and
`fp8Scale 15 = 256`, so the value is `≤ 256·(1+6/8) = 448`.  Case `1 ≤ e ≤ 14`:
`fp8Scale e ≤ 128` by `zpow_le_zpow_right₀`, `m ≤ 7`, so `≤ 128·(1+7/8) = 240 ≤ 448`.
Sharpness: `0x7E ↦ 448`.

**Witnesses.**  `0x7F`: `fp8ToReal_ofExpMant 15 7` gives `480`;
`Model.toReal_eq` + `toDyadic?_eq_none_of_isFinite_eq_false` (with `decide`) give `0`.
`0xFF`: `fp8_neg_real` transports the sign.  `448 < 480` is `norm_num`.

## Dependency plan (the actual Stage-3 work)

1. Append to `lakefile.toml`:

   ```toml
   [[require]]
   name = "floatlib"
   git = "https://github.com/lean-dojo/FloatLib"
   rev = "977034049972c6d559debd6ba7603b9619ec98df"
   ```

2. `lake update floatlib`; commit `lake-manifest.json`.  Check:
   - exactly one `floatlib` entry at the pinned rev;
   - exactly one `mathlib` entry at `fc4f59e5…` (a second one is a G1 failure);
   - `lake build` succeeds from a clean `.lake/packages/floatlib`.

3. Add the CI cache step **before** `lake build`:

   ```yaml
   - name: Cache FloatLib build
     uses: actions/cache@v4
     with:
       path: |
         .lake/packages/floatlib/.lake/build
         .lake/packages/floatlib/.lake/packages
       key: floatlib-977034049972c6d559debd6ba7603b9619ec98df-${{ runner.os }}-${{ hashFiles('lake-manifest.json') }}
   ```

4. Add `#print axioms` lines to `scripts/check_axioms.lean` and the import to
   `SilicaMine.lean`.

5. Record cold and warm `lake build` times in `research/logs/proof_log.jsonl`.

**Fallback** (also in `contract.json → dependency.fallback`):

- F1 re-pin to a commit/tag whose seven files hash as recorded (verify first);
- F2 vendor the 41-module closure under `external/floatlib/` (path require, MIT
  licence copied, per-file SHA-256 manifest, generated by a script);
- F4 separate research workspace if the cold CI build exceeds 15 min;
- F3 kill.  A transcription of FloatLib's definitions into `SilicaMine` is **not**
  acceptable — it would move the external semantics into our TCB.

## Audit plan

- `audit/vacuity.lean`: hypothesis satisfiable at `0x38` (value `1`), subnormal branch
  inhabited at `0x01` (`1/512`), bound attained at `0x7E` (`448`), excluded set
  non-empty (`0x7F`, `0xFF`).  This is what kills `mut_isnan_true`.
- `audit/mutants/`: seven required mutants (see contract).  Each must fail to
  compile; `mut_isnan_true` is the exception — it compiles, and the vacuity file is
  its killer.  Stage 4 adds at least two `indep_*.lean` mutants from the contract
  only.
- `scripts/crosscheck/fp8-nan-bridge.py`: 256 codes in `fractions.Fraction`, no Lean
  import.  Asserts 254 equalities, the two mismatches, `max = 480` overall and
  `max = 448` on non-NaN, and the exact two-element NaN set.
- Axioms: every new theorem is a subset of
  `[propext, Classical.choice, Quot.sound]`.

## Risks

| Risk | Mitigation |
| --- | --- |
| Lake resolves a second Mathlib | The pinned FloatLib requires `v4.36.0`; both manifest entries must collapse to `fc4f59e5…`. G1 checks the count. |
| FloatLib rebuild makes CI slow | Minimal 41-module closure + `actions/cache`; measure; F4 if > 15 min. |
| `decide` proofs break on a Lean upgrade | They are 256-case Bool/Nat computations over a frozen definition; re-elaboration is the same `decide`. The toolchain is pinned. |
| Someone "fixes" `fp8IsNaN` to `e = 15` | `fp8IsNaN_iff` fails immediately at `0x7E`; the definition is frozen in the contract. |
| Someone "improves" the bound to `≤ 480` | `abs_bound_sharp`/`fp8ToReal_maxFinite` and the crosscheck kill it: `0x7E` attains `448`, and `0x7F` is excluded by the hypothesis. |
| FloatLib rev disappears | F1/F2 chain; transcription is forbidden. |

## Checklist for Stage 3

- [ ] dependency added, manifest single-mathlib check green
- [ ] `SilicaMine/Approx/FP8Bridge.lean` with docstrings, no `sorry`
- [ ] `lake build SilicaMine.Approx.FP8Bridge` exits 0
- [ ] import in `SilicaMine.lean`, `#print axioms` in `scripts/check_axioms.lean`
- [ ] vacuity + 7 mutants + crosscheck
- [ ] `bash scripts/verify.sh` 0
- [ ] PR body states the claim, the two counterexamples and all six non-claims

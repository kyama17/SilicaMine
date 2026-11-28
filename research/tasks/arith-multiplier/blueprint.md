# Blueprint: `arith-multiplier`

## Goal

Prove that the parameterized shift-add multiplier in
`SilicaMine/Arithmetic/Multiplier.lean` computes the exact `2W`-bit product,
for every width `W`, and that it agrees with the zero-extended native `BitVec`
product.  Reference RTL: `rtl/multiplier.sv`.

This is a **reformalization**: exact multiplication is textbook.  The value is
a width-generic, bit-level model with a machine-checked `toNat` specification
that the rest of the library (and the refinement paper) can import.

## Frozen definitions (do not change signatures)

```lean
def mulAcc : (W : Nat) -> BitVec W -> Nat -> Nat -> Nat
  | 0, _, _, acc => acc
  | W + 1, a, b, acc =>
      mulAcc W (tail a) (2 * b) (acc + (lsb a).toNat * b)

def mulNat (W : Nat) (a : BitVec W) (b : Nat) : Nat :=
  mulAcc W a b 0

def mul (W : Nat) (a b : BitVec W) : BitVec (2 * W) :=
  BitVec.ofNat (2 * W) (mulNat W a b.toNat)
```

`mulAcc` is the serial shift-add datapath: `b` is the current (doubled)
multiplicand and `acc` the partial sum.  The public word is the low `2W` bits
of the natural-number result; the theorems show that no truncation occurs.

## Lemma DAG (leaf first)

- **L1 `mulAcc_eq`** (value invariant):
  `mulAcc W a b acc = acc + a.toNat * b`, for all `W, a, b, acc`.
  - induction on `W`; the successor step rewrites with the induction
    hypothesis at `tail a`, `2*b`, and uses `lsb_add_two_tail a` plus
    `Nat.mul_left_comm` / `Nat.mul_assoc` to reassociate
    `(lsb a).toNat * b + (tail a).toNat * (2 * b)`.
  - zero case: `a.toNat = 0` from `a.isLt`.

- **L2 `mulAcc_lt`** (width fit):
  `mulAcc W a b 0 < 2 ^ (2 * W)` whenever `b < 2 ^ W`.
  - L1 leaves `a.toNat * b`; apply `Nat.mul_lt_mul''` to `a.isLt` and `hb`,
    then `2^W * 2^W = 2^(2*W)` by `Nat.pow_add`.

- **L3 `mulNat_eq`**:
  `mulNat W a b = a.toNat * b`.
  - L1 at `acc = 0`, then `Nat.zero_add`.

- **T1 `mul_toNat`** (contract theorem):
  `(mul W a b).toNat = a.toNat * b.toNat`.
  - unfold `mul`, `mulNat`; rewrite `BitVec.toNat_ofNat`, discharge the
    modulus with L3's bound (L2 at `b.toNat` with `b.isLt`), then L1.

- **T2 `mul_eq_mul`** (native-product agreement):
  `mul W a b = a.setWidth (2*W) * b.setWidth (2*W)`.
  - `BitVec.eq_of_toNat_eq`; rewrite T1, `BitVec.toNat_mul`,
    `BitVec.toNat_setWidth` twice; bound each operand by
    `2^W <= 2^(2*W)` (`Nat.pow_le_pow_right`), and the product by
    `Nat.mul_lt_mul''`; close with `Nat.mod_eq_of_lt` three times.

- **T3 `mul_comm`**:
  `mul W a b = mul W b a` (by `BitVec.eq_of_toNat_eq`, T1, `Nat.mul_comm`).

- **T4 `mul_zero`**:
  `mul W 0 b = 0` (by `BitVec.eq_of_toNat_eq`, T1).

- **T5 `mul_one`**:
  `mul W a 1 = a.setWidth (2*W)` (by `BitVec.eq_of_toNat_eq`, T1,
  `BitVec.toNat_setWidth`).

## Proof conventions

- Mathlib-free module: import only `SilicaMine.Core.BitVecExt`.  Use `simp`,
  `rw`, `omega`, `Nat.*` lemmas.  `ring`, `norm_num`, `linarith` are NOT
  available here unless Mathlib is imported; do not import Mathlib.
- Do not use the words `sorry` or `admit` anywhere, including comments:
  `scripts/verify.sh` greps the whole `SilicaMine/` tree for them.
- Keep the public surface at 3 definitions + the 8 theorems above.  If a
  helper is indispensable, make it `private` and report it; the lemma index
  counts every declaration, and the papers' counts are updated from it.

## Acceptance

- `lake build SilicaMine.Arithmetic.Multiplier` exits 0 (and `lake build`).
- `#print axioms` for T1 shows only `propext`, `Classical.choice`,
  `Quot.sound` (none should appear; the development is constructive).
- Gate G4: `audit/vacuity.lean` compiles; all three semantic mutants fail.

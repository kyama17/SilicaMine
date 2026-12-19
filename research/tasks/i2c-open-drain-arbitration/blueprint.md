# Blueprint — `i2c-open-drain-arbitration` (issue #124)

## Public claim / headline

Additively extend the frozen SilicaMine protocol library with a Boolean
open-drain multi-master wired-AND arbitration model in a new module only
(`SilicaMine/Protocol/I2cArbitration.lean`, module/namespace
`SilicaMine.Protocol.I2cArbitration`, no imports beyond the Lean prelude).
The model has arbitrary `N` masters, each with a total Boolean frame stream
`frame : Fin N → Nat → Bool` (`false` = dominant low, `true` = recessive high),
all `N` masters active from bit 0. Each bit, wired-AND bus high means every
active master drives high; active masters survive if they drove dominantly
(`false`) or the bus was high, so recessive-high masters drop whenever any
active master drives dominant-low. The bus wire at cycle `t` is high iff every
still-active master drives high at bit `t`.

The strengthened headline `i2c_open_drain_prefix_characterization` freezes,
for arbitrary `N`, `frame` and `t`:

```lean
theorem i2c_open_drain_prefix_characterization {N : Nat}
    (frame : Fin N → Nat → Bool) (t : Nat) :
    (∀ i : Fin N, I2cActiveRun frame t i ↔ ∀ j : Fin N, PrefixLe frame i j t) ∧
    (0 < N → ∃ i : Fin N, I2cActiveRun frame t i) ∧
    (I2cWireHigh frame t ↔
      ∀ i : Fin N, I2cActiveRun frame (t + 1) i → frame i t = true) ∧
    (0 < N → ∃ i : Fin N,
      (∀ j : Fin N, PrefixLe frame i j (t + 1)) ∧
      (I2cWireHigh frame t ↔ frame i t = true))
```

Here `PrefixLe frame i j t` is the length-`t` lexicographic prefix order with
`false < true`, implemented transparently by `prefixCode`:

```lean
def prefixCode {N : Nat} (frame : Fin N → Nat → Bool) (i : Fin N) : Nat → Nat
  | 0 => 0
  | t + 1 => 2 * prefixCode frame i t + (if frame i t then 1 else 0)

def PrefixLe {N : Nat} (frame : Fin N → Nat → Bool) (i j : Fin N) (t : Nat) : Prop :=
  prefixCode frame i t ≤ prefixCode frame j t
```

`prefixCode` encodes a length-`t` prefix as a `t`-bit binary number with the
earliest frame bit most significant; `false = 0 < true = 1`, so numeric `≤` is
exactly length-`t` lexicographic order. Edge cases: `t = 0` gives both codes
`0`; equal prefixes have equal codes; `N = 0` makes all quantifiers vacuous
(and is documented separately; the nonempty-survivor theorem requires
`0 < N`); `N = 1` trivially keeps the single master active.

The headline is **not** the Stage 0 probe's two short lemmas alone:
`i2c_distinct_loses` is only a 1-step Boolean contradiction at any differing
bit (via prefix agreement) and `i2c_wire_eq_survivor` is definitional `.symm`
of the one-step `i2c_kept_matches_wire`; both are retained as support /
corollaries only. The headline centerpieces are the arbitrary-`N` multi-cycle
prefix characterization, the nonempty survivor theorem for `0 < N`, and the
non-destructive wire correspondence tying the cycle-`t` wire value to all
post-bit survivors and to an existing prefix-minimal survivor at `t + 1`.

This is a **REFORMALIZATION / artifact-library extension**; there is **no
mathematical novelty** claim. Full non-claims are in `contract.json#non_claims`
and below.

## New definitions (new module only, frozen at G1)

```lean
def I2cActive (N : Nat) : Type := Fin N → Prop

def I2cBusHigh {N : Nat} (active : I2cActive N) (drives : Fin N → Bool) : Prop :=
  ∀ i, active i → drives i = true

def I2cNextActive {N : Nat} (active : I2cActive N) (drives : Fin N → Bool)
    (i : Fin N) : Prop :=
  active i ∧ (drives i = false ∨ I2cBusHigh active drives)

def I2cActiveRun {N : Nat} (frame : Fin N → Nat → Bool) :
    Nat → I2cActive N
  | 0 => fun _ => True
  | t + 1 => fun i => I2cNextActive (I2cActiveRun frame t) (fun j => frame j t) i

def I2cWireHigh {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat) : Prop :=
  I2cBusHigh (I2cActiveRun frame t) (fun i => frame i t)

def prefixCode {N : Nat} (frame : Fin N → Nat → Bool) (i : Fin N) : Nat → Nat
  | 0 => 0
  | t + 1 => 2 * prefixCode frame i t + (if frame i t then 1 else 0)

def PrefixLe {N : Nat} (frame : Fin N → Nat → Bool) (i j : Fin N) (t : Nat) : Prop :=
  prefixCode frame i t ≤ prefixCode frame j t

def i2cFrameDemo (i : Fin 2) (t : Nat) : Bool :=
  if i.val = 1 then (if t = 0 then true else false) else false

def i2cFrameHighDemo (i : Fin 2) (t : Nat) : Bool :=
  if i.val = 0 then (if t = 0 then true else false) else true
```

All masters are active at bit 0 (`I2cActiveRun frame 0 = fun _ => True`).
No staggered/subset start, no clock stretching, no analog timing, no 4-state
X/Z, no full I2C/CAN framing, no liveness/fairness — see non-claims.

## Supporting theorem signatures (frozen; G2 skeleton exit 0)

```lean
theorem i2c_active_iff_prefix_le {N : Nat} (frame : Fin N → Nat → Bool) :
    ∀ (t : Nat) (i : Fin N),
      I2cActiveRun frame t i ↔ ∀ j : Fin N, PrefixLe frame i j t

theorem i2c_active_monotone {N : Nat} (frame : Fin N → Nat → Bool) :
    ∀ {s t : Nat}, s ≤ t → ∀ i : Fin N,
      I2cActiveRun frame t i → I2cActiveRun frame s i

theorem i2c_nonempty_active {N : Nat} (hN : 0 < N)
    (frame : Fin N → Nat → Bool) :
    ∀ t : Nat, ∃ i : Fin N, I2cActiveRun frame t i

theorem i2c_kept_matches_wire {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat)
    (i : Fin N) (hi : I2cActiveRun frame (t + 1) i) :
    frame i t = true ↔
      I2cBusHigh (I2cActiveRun frame t) (fun j => frame j t)

theorem i2c_wire_eq_survivor {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat)
    (i : Fin N) (hi : I2cActiveRun frame (t + 1) i) :
    I2cWireHigh frame t ↔ frame i t = true

theorem i2c_wire_iff_all_survivors_high {N : Nat}
    (frame : Fin N → Nat → Bool) (t : Nat) :
    I2cWireHigh frame t ↔
      ∀ i : Fin N, I2cActiveRun frame (t + 1) i → frame i t = true

theorem i2c_wire_eq_prefix_min {N : Nat} (hN : 0 < N)
    (frame : Fin N → Nat → Bool) (t : Nat) :
    ∃ i : Fin N,
      (∀ j : Fin N, PrefixLe frame i j (t + 1)) ∧
      (I2cWireHigh frame t ↔ frame i t = true)

theorem i2c_active_agree {N : Nat} (frame : Fin N → Nat → Bool) :
    ∀ (t : Nat) (i j : Fin N), I2cActiveRun frame t i →
      I2cActiveRun frame t j → ∀ u, u < t → frame i u = frame j u

theorem i2c_distinct_loses {N : Nat} (frame : Fin N → Nat → Bool) (i j : Fin N)
    (hdiff : ∃ u, frame i u ≠ frame j u) :
    ∃ t, ¬ (I2cActiveRun frame t i ∧ I2cActiveRun frame t j)

theorem i2c_unique_survivor {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat) (i : Fin N)
    (hmin : ∀ j : Fin N, PrefixLe frame i j t)
    (huniq : ∀ j : Fin N, (∀ k : Fin N, PrefixLe frame j k t) → j = i) :
    I2cActiveRun frame t i ∧
      ∀ j : Fin N, I2cActiveRun frame t j → j = i

theorem i2c_eventual_unique_survivor {N : Nat} (hN : 0 < N)
    (frame : Fin N → Nat → Bool)
    (hsep : ∀ i j : Fin N, i ≠ j → ∃ u : Nat, frame i u ≠ frame j u) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t →
      ∃ i : Fin N, I2cActiveRun frame t i ∧
        ∀ j : Fin N, I2cActiveRun frame t j → j = i

theorem i2c_arbitration_witness :
    (∀ i : Fin 2, I2cActiveRun i2cFrameDemo 1 i ↔
      ∀ j : Fin 2, PrefixLe i2cFrameDemo i j 1) ∧
    (∃ i : Fin 2, I2cActiveRun i2cFrameDemo 1 i) ∧
    ¬ I2cActiveRun i2cFrameDemo 1 (1 : Fin 2) ∧
    I2cActiveRun i2cFrameDemo 1 (0 : Fin 2) ∧
    ¬ I2cWireHigh i2cFrameDemo 0

theorem i2c_wire_high_witness :
    I2cWireHigh i2cFrameHighDemo 0 ∧
    I2cActiveRun i2cFrameHighDemo 1 (0 : Fin 2) ∧
    I2cActiveRun i2cFrameHighDemo 1 (1 : Fin 2) ∧
    ¬ I2cActiveRun i2cFrameHighDemo 2 (1 : Fin 2) ∧
    I2cActiveRun i2cFrameHighDemo 2 (0 : Fin 2) ∧
    ¬ I2cWireHigh i2cFrameHighDemo 1
```

Proof status at Stage 2: all theorem statements typecheck in
`sketches/Skeleton.lean` (exit 0, 14 expected `sorry` warnings, `autoImplicit
false`). All closed proofs were independently checked in scratch outside the
repo (`/tmp/opencode/I2cCore.lean`, exit 0, no `sorry`, no Mathlib import);
Stage 3 will place the closed module under `SilicaMine/Protocol/`.

## Why the strengthened headline is non-trivial and not a probe wrapper

1. **Multi-cycle arbitrary-`N` induction, not 1-step Boolean collapse.** The
   semantic definition only says "survivor drives dominant or the bus was high".
   Showing `I2cActiveRun frame t i ↔ ∀ j, PrefixLe frame i j t` requires
   encoding prefix comparison, proving monotone step relations for the binary
   prefix code (`prefixLe_succ_of_lt`, `prefixLe_succ_of_left_false`,
   `prefixLe_of_succ_prefixLe`), and an induction over all `t` that combines
   the strict prefix order with nonemptiness/equality of prefixes at the
   current bit. The weak probe `i2c_distinct_loses` needed no `Nat.find`
   minimality and collapsed to a 1-step contradiction at any differing bit; it
   is now only a support corollary.
2. **Nonempty survivor is real content for `0 < N`.** `I2cBusHigh` is
   vacuously true on an empty active set; the probe had no nonempty theorem and
   left `N = 0` unaddressed. `i2c_nonempty_active` proves by induction on `t`
   (using `0 < N` to pick `⟨0, hN⟩` initially, and either bus-high survival or
   extracting an active dominant driver via classical logic) that every cycle
   has a survivor, eliminating empty-active vacuity of wire high. `N = 0` is
   documented as a vacuous edge, not used as positive evidence.
3. **Wire correspondence connects to the survivor set, not just `.symm`.**
   `i2c_wire_eq_survivor` is retained only as a one-step leaf.
   `i2c_wire_iff_all_survivors_high` equates cycle-`t` wire high with every
   post-bit survivor driving high (for all `N`, including the vacuous `N = 0`
   equivalence), and `i2c_wire_eq_prefix_min` uses nonempty survivors plus the
   prefix characterization to produce an actual prefix-minimal survivor at
   `t + 1` whose bit equals the cycle-`t` wire value. The headline packages
   both with the prefix characterization and nonempty survivor.
4. **Uniqueness modulo equal prefix and eventual uniqueness for distinct
   frames.** Equal-prefix/equal-frame masters legitimately co-survive, so the
   contract freezes uniqueness only when a unique prefix-minimal master exists
   (`i2c_unique_survivor` with explicit `huniq`). For `N > 0` and
   pairwise-distinct frames, finitely many pairs give a separation bound `T`
   (built with a `Fin.foldr` maximum of per-pair chosen differing-bit indices
   plus one, proved by `le_fin_foldr_max`), and monotonicity of active
   membership plus prefix agreement yields exactly one survivor at every
   `t ≥ T` (`i2c_eventual_unique_survivor`).
5. **Concrete non-vacuous witnesses with low and high wire values.**
   `i2cFrameDemo` (master 0 always `false`; master 1 `true` at bit 0 then
   `false`) gives cycle-0 wire low, master 1 dropout at cycle 1, master 0
   survivor and nonempty active set, plus an explicit headline instantiation.
   `i2cFrameHighDemo` (both `true` at bit 0; from bit 1 master 0 `false`,
   master 1 `true`) gives cycle-0 wire high with both masters active at cycle
   1, cycle-1 wire low, master 1 dropout at cycle 2, master 0 survival. Both
   are proved by closed kernel terms (small `N = 2`, no `native_decide`/
   `bv_decide`).

## Lemma DAG (leaf first)

```
  L0  frozen substrate / boundary anchors (no imports needed for new module;
      Lean prelude only; frozen protocol modules + SilicaMine.lean +
      scripts/check_axioms.lean are read-only anchors recorded by SHA-256)
       |
  L1  new definitions: I2cActive / I2cBusHigh / I2cNextActive /
      I2cActiveRun / I2cWireHigh / prefixCode / PrefixLe /
      i2cFrameDemo / i2cFrameHighDemo
       |
      +----------------------------+--------------------------------+
      |                            |                                |
  L2  prefix-order arithmetic     L3  active-set semantics       L4  concrete witness frames
      if_bool_le_one              i2c_active_iff_prefix_le           i2cFrameDemo
      prefixCode_succ             i2c_active_monotone                i2cFrameHighDemo
      prefixLe_succ_of_lt         i2c_nonempty_active
      prefixLe_succ_of_left_false
      prefixLe_of_succ_prefixLe
      (private helper lemmas)     i2c_active_agree
                                  i2c_distinct_loses
                                  i2c_unique_survivor
                                  le_fin_foldr_max / sepBound*
                                  i2c_eventual_unique_survivor
       |                            |                                |
      +----------------------------+--------------------------------+
                                   |
  L5  wire correspondence: i2c_kept_matches_wire / i2c_wire_eq_survivor /
      i2c_wire_iff_all_survivors_high / i2c_wire_eq_prefix_min
       |
  L6  HEADLINE: i2c_open_drain_prefix_characterization
      (prefix characterization + nonempty survivor + all-survivor wire iff +
      prefix-min survivor matching wire bit)
       |
  L7  concrete witness theorems: i2c_arbitration_witness /
      i2c_wire_high_witness (explicit generic instantiation)
       |
      F  falsifier decision node (wrapper collapse / frozen edit / audit)
       |
  L8  Stage 3 implementation + audit: vacuity / 5 implementer mutants +
      1 reviewer independent mutant / stdlib crosscheck with sabotage /
      axioms / G5 append-only integration
```

### L1 — Definitions

Frozen in `contract.json#frozen_definitions`; exact Lean bodies in the
Skeleton above. All declarations live in new namespace
`SilicaMine.Protocol.I2cArbitration`; new module has no imports beyond Lean
prelude. (`PrefixLe` via `prefixCode` is length-`t` lexicographic order with
`false < true`: binary digits with bit 0 most significant; `t = 0` codes both
0; equal prefixes have equal codes; `N = 0` quantifiers vacuous.)

### L2 — Prefix-order arithmetic helper lemmas (Stage 3 private/lemmas)

```lean
private theorem if_bool_le_one (b : Bool) : (if b then 1 else 0) ≤ 1
private theorem prefixCode_succ (frame : Fin N → Nat → Bool) (i : Fin N) (t : Nat) :
    prefixCode frame i (t + 1) = 2 * prefixCode frame i t + (if frame i t then 1 else 0)
private theorem prefixLe_succ_of_lt
    (h : prefixCode frame i t < prefixCode frame j t) : PrefixLe frame i j (t + 1)
private theorem prefixLe_succ_of_left_false
    (h : PrefixLe frame i j t) (hf : frame i t = false) : PrefixLe frame i j (t + 1)
private theorem prefixLe_of_succ_prefixLe
    (h : PrefixLe frame i j (t + 1)) : PrefixLe frame i j t
```

Proofs close in scratch Lean by `omega`/booleans; no Mathlib needed.

### L3 — Active-set semantics

- `i2c_active_iff_prefix_le` by induction on `t`:
  - `t = 0`: both active predicate and prefix relation are trivial/equal codes 0.
  - `t → t + 1`: from active + dominant-low use `prefixLe_succ_of_left_false`;
    from active + bus-high, split `prefixCode i t < prefixCode j t` (use
    `prefixLe_succ_of_lt`) vs equal code (then `j` is also active at `t`, so
    bus-high forces its bit `true`, and both successor codes are `2c + 1`).
    Backward: `prefixLe_of_succ_prefixLe` gives active at `t` by IH; if bit `i`
    is `true`, any active `k` with bit `false` contradicts the successor prefix
    inequality using equal codes at `t`, so bus was high.
- `i2c_active_monotone`: first projection of `I2cNextActive` one step plus
  induction on time.
- `i2c_nonempty_active (hN)`: base `⟨0, hN⟩`; step uses classical case split on
  `I2cBusHigh` (bus high preserves an active witness; otherwise some active
  master drives `false` and survives via the dominant branch).
- `i2c_active_agree`: induction on `t`; earlier bits by IH, bit `t` from
  survivor/wire condition: if bus high both bits true; otherwise every survivor
  must have bit false (if a survivor's bit were true, `i2c_kept_matches_wire`
  would force bus high). Alternatively derivable from equal prefix codes.
- `i2c_distinct_loses`: support corollary only; pick any differing bit `u` via
  classical choice and refute simultaneous activity at `u + 1` by
  `i2c_active_agree` at `u`.
- `i2c_unique_survivor`: immediate from `i2c_active_iff_prefix_le`: `hmin`
  makes `i` active; any active `j` is prefix-minimal, so `huniq` yields `j = i`.
- `i2c_eventual_unique_survivor`: for each ordered pair choose a differing bit
  via `Classical.choose`, set `sepBound i j = chosen + 1` (0 on diagonal);
  `le_fin_foldr_max` shows `sepBound i j ≤ T` where `T` is the nested
  `Fin.foldr` max over pairs. For any `t ≥ T` and any two distinct active
  masters, monotonicity gives both active at `sepBound - 1 + 1 ≤ t`, then
  `i2c_active_agree` at the chosen bit contradicts distinctness. Nonempty
  `i2c_nonempty_active` plus `hsep`/`hN` yields exactly one survivor.

### L4 — Concrete witness frames

`i2cFrameDemo`, `i2cFrameHighDemo` as in Skeleton; small `N = 2` evaluations
by `simp`/`decide` on concrete finite propositions, no `native_decide`.

### L5 — Wire correspondence

- `i2c_kept_matches_wire`: one-step case split; if survivor drove dominant
  `false` both sides false; if it drove `true`, must be on right of disjunction,
  so bus high. (Probe leaf.)
- `i2c_wire_eq_survivor`: `.symm` slice of `i2c_kept_matches_wire`; support leaf
  only, not headline.
- `i2c_wire_iff_all_survivors_high`: forward: any `t+1`-survivor was active at
  `t`, so bus high gives its bit `true`; backward: if `N = 0`, both sides
  vacuous; else use `i2c_nonempty_active` to pick a `t+1`-survivor `i`, its bit
  is `true`, then `i2c_kept_matches_wire` gives bus high.
- `i2c_wire_eq_prefix_min`: with `0 < N`, pick a nonempty survivor `i` at
  `t + 1`; `i2c_active_iff_prefix_le` gives `∀ j, PrefixLe frame i j (t + 1)`
  and `i2c_wire_eq_survivor` gives `wire ↔ frame i t = true`.

### L6 — Headline

Conjunction of the four clauses: `i2c_active_iff_prefix_le`,
`i2c_nonempty_active`, `i2c_wire_iff_all_survivors_high`,
`i2c_wire_eq_prefix_min`. No proof edits frozen definitions; signatures remain
exactly as in contract/skeleton.

### L7 — Concrete witnesses and vacuity plan

`i2c_arbitration_witness`: explicit generic instantiation at `N = 2`,
`i2cFrameDemo`, `t = 1`; master 1 dropout at cycle 1, master 0 survival,
nonempty active, cycle-0 wire low.
`i2c_wire_high_witness`: `i2cFrameHighDemo`; cycle-0 wire high, both masters
active at cycle 1, cycle-1 wire low, master 1 dropout at cycle 2, master 0
survival at cycle 2.
Stage 3 `audit/vacuity.lean` must compile exit 0 with concrete nonempty
hypotheses only, explicitly applying generic headline theorems at
`i2cFrameDemo`/`i2cFrameHighDemo` (not just separate concrete equalities),
plus a nontrivial prefix-min witness and concrete equal-prefix co-survival/
uniqueness note. No empty/`False` hypotheses; no frozen additions.

### L8 — Stage 3 implementation, audit, crosscheck, axioms, G5

- **Build/purity**: `lake build SilicaMine.Protocol.I2cArbitration` exit 0;
  zero `sorry`/`admit`/custom axiom/`native_decide`/`bv_decide`; only new
  module plus append-only `SilicaMine.lean` import line and
  `scripts/check_axioms.lean` `#print axioms` block at G5.
- **Vacuity**: `audit/vacuity.lean` per contract `acceptance.vacuity_witness`.
- **Mutants**: 5 implementer mutants, each must fail `lake env lean` (killed):
  1. `mutant_bus_high_inverts_drive_check` (`I2cBusHigh` `drives i = true`
     mutated to `false`/always false; killed by wire high witness and
     kept/survivor wire lemmas);
  2. `mutant_next_active_inverts_dominant` (dominant/recessive survival
     condition swapped; killed by `i2c_arbitration_witness` dropout/survival and
     prefix characterization);
  3. `mutant_next_active_drops_bus_high_or_active` (`I2cNextActive` drops
     `I2cBusHigh` disjunct or active conjunct; killed by high-wire co-survival,
     monotonicity and nonempty/prefix characterization);
  4. `mutant_active_run_init_false` (`I2cActiveRun frame 0` becomes
     `fun _ => False`; killed by nonempty/witness at `t = 0` or cycle 1);
  5. `mutant_frame_demo_wrong_bit` (concrete witness frame bit flipped; killed
     by witness theorem expected dropout/wire low).
  Stage 4 reviewer writes >=1 `indep_*.lean` from `contract.json` only
  (`--require-independent-mutants 1`), all killed.
- **Crosscheck**: `scripts/crosscheck/i2c-open-drain-arbitration.py` stdlib
  only, no Lean import; enumerates `N ∈ {2, 3, 4}` and multiple frame schedules,
  recomputes active sets, prefix agreement, lex-min prefix characterization,
  dropout, nonempty survivor, uniqueness/eventual uniqueness, wire high/low,
  survivor/wire equality, all-survivor wire iff, prefix-min wire witness,
  concrete demo frames and headline instantiation; checks explicit `N = 0`
  vacuous edge; runs sabotage variants (invert dominant/recessive, invert
  `I2cBusHigh`, drop `I2cBusHigh`/active conjunct, init false, wrong
  `PrefixLe` order `true < false` / `≤` flipped, wrong wire definition) that
  MUST fail and be detected; uses `_common.Checker`, final JSON
  `{"task_id": "i2c-open-drain-arbitration", "checks": ..., "failures": [],
  "pass": true}`.
- **Axioms**: `#print axioms` for headline + key companions; whitelist
  `[propext, Classical.choice, Quot.sound]`; `bash scripts/verify.sh` exit 0 at
  G5; no external publication or artifact-v1.6/Zenodo/alphaXiv metadata
  changes.

## Verification and acceptance recap

- **G2**: `lake env lean research/tasks/i2c-open-drain-arbitration/sketches/Skeleton.lean`
  exits 0 under `set_option autoImplicit false` with 14 expected `sorry`
  warnings only; contract lint PASS; no frozen file edited at Stage 2.
  Scratch closed feasibility `/tmp/opencode/I2cCore.lean` (outside repo, not
  committed) exits 0 with zero `sorry` and no Mathlib import for all
  definitions and 14 theorem statements.
- **G3**: closed module `SilicaMine/Protocol/I2cArbitration.lean` builds under
  `SilicaMine.Protocol.I2cArbitration` with exact frozen signatures; no frozen
  edits.
- **G4**: `audit/vacuity.lean` passes; 5 implementer mutants + >=1 reviewer
  independent mutant all killed; stdlib crosscheck PASS with sabotage detection;
  axioms within whitelist.
- **G5**: `bash scripts/verify.sh` exit 0; append-only anchors at G5 only; no
  unrelated dirty files swept into commits; no external publication/metadata
  changes.

## Falsifier decision node

| Trigger | Decision |
| --- | --- |
| **F1** — live re-check finds existing Lean 4 mechanized arbitrary-`N` open-drain prefix/survivor/wire theorem artifact | **Abort as DUPLICATE** and retract novelty claim. |
| **F2** — contract/result collapses to probe 1-step `i2c_distinct_loses`, definitional `.symm`, finite `N=2` only, or weak wrapper without genuine multi-cycle prefix characterization/nonempty survivor/prefix-min wire correspondence | **STOP and KILL**; do not freeze a weak wrapper. |
| **F3** — needs frozen edit, namespace collision, or out-of-scope analog/4-state X/full I2C/CAN/RTL/RoundRobin claims | **Stop and escalate**; scope violation. |
| **F4** — missing/vacuous witnesses, wrong prefix edges, mutant kill failure, crosscheck/sabotage failure, axiom outside whitelist | **Kill/fix**. |
| **F5** — overclaim or unapproved publication/metadata change | **Revise/kill**. |
| **F6** — cannot close frozen statement without weakening it | Report `STUCK`/KILL; never weaken. |
| None fires | Proceed to Stage 3 implementation/audit → G5. |

## X-step / non-claims

**Explicit non-claims** (also `contract.json#non_claims`): no mathematical
novelty (REFORMALIZATION / artifact-library extension); no analog rise/fall
delay, wire capacitance/voltage/current physics, clock stretching/clock
synchronization, metastability, or 4-value X/Z/tri-state; no full I2C/CAN
compliance (no START/STOP, address/ACK/byte framing, bus idle/busy, repeated
start, CRC); no liveness/fairness/starvation; no staggered/subset start (all
`N` masters active from bit 0); equal-prefix/equal-frame masters legitimately
co-survive so uniqueness is modulo equal prefix; `N = 0` is a vacuous edge
documented separately; no RTL/netlist/synthesis/timing/cost/observer claim; no
`RoundRobinArbiter` re-skin; no frozen-definition edit; no unrelated dirty
main-tree files or #112/#114/#123/#125/#126 files/worktrees touched; no external
publication or artifact-v1.6/Zenodo/alphaXiv metadata change without explicit
user approval.

## Honest scope

One new additive pure-prelude Lean module
`SilicaMine/Protocol/I2cArbitration.lean` defining a Boolean open-drain
multi-master wired-AND frame-stream model and proving its arbitrary-`N`
lexicographic-prefix survivor characterization, nonempty survivor for `0 < N`,
non-destructive wire correspondence, uniqueness modulo equal prefixes, eventual
uniqueness for pairwise-distinct frames, and concrete `N = 2` low-wire and
high-wire witnesses, with a stdlib exact crosscheck, implementer/independent
mutants, vacuity witness and axiom audit. **No mathematical novelty**; bounded
negative prior-art evidence only; no external publication.

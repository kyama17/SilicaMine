/-!
# G2 skeleton for `i2c-open-drain-arbitration` (issue #124)

Status: **Stage 2 typecheck sketch only — no Stage 3 proof exists yet.** The
frozen signatures from `contract.json` are reproduced verbatim with
intentionally open `by sorry` bodies.  This file lives outside `SilicaMine/`
and the closed production module will be
`SilicaMine.Protocol.I2cArbitration`
(`SilicaMine/Protocol/I2cArbitration.lean`, namespace
`SilicaMine.Protocol.I2cArbitration`) at Stage 3.

Additive artifact-library extension of the existing protocol library
(`RoundRobinArbiter`, `Axi4Lite`, `TileLinkUL`, `CdcFifo`, `XBusArbiter`);
no frozen definition, theorem, generated file or existing protocol module is
edited.  The new module has no imports beyond the Lean prelude and uses a
unique namespace and declaration prefix, so it can be imported later in
`SilicaMine.lean` without duplicate global declarations.

The strengthened headline is NOT the Stage 0 probe's two short lemmas
(`i2c_distinct_loses` / `i2c_wire_eq_survivor`): it freezes an arbitrary-`N`
lexicographic-prefix characterization of the active set at every cycle `t`, a
nonempty-survivor theorem for `0 < N`, and a non-destructive wired-AND wire
correspondence tying `I2cWireHigh` to prefix-minimal survivors.  Companion
theorems cover monotonicity, prefix agreement, dropout, uniqueness modulo
equal prefixes, eventual unique survival for pairwise-distinct frames, and
concrete `N = 2` witnesses (`i2cFrameDemo` low-wire dropout and
`i2cFrameHighDemo` high-wire co-survival then dropout).  `PrefixLe` is the
length-`t` lexicographic prefix order with `false < true`, represented by
`prefixCode`: a length-`t` prefix is encoded as a `t`-bit binary number with
the earliest frame bit most significant, so `PrefixLe frame i j t` is
`prefixCode frame i t ≤ prefixCode frame j t`.  At `t = 0` both codes are
`0`; equal prefixes have equal codes; `N = 0` is a vacuous edge and
`i2c_nonempty_active` requires `0 < N`.
-/

set_option autoImplicit false

namespace SilicaMine.Protocol.I2cArbitration.Skeleton

/-! ## Frozen new model definitions -/

/-- Active-master predicate over `N` masters. -/
def I2cActive (N : Nat) : Type := Fin N → Prop

/-- Wired-AND bus high: every active master drives recessively (`true`). -/
def I2cBusHigh {N : Nat} (active : I2cActive N) (drives : Fin N → Bool) : Prop :=
  ∀ i, active i → drives i = true

/-- A master survives a bit iff it was active and either drove dominantly
(`false`, pulling the wired-AND bus low) or the bus actually was high. -/
def I2cNextActive {N : Nat} (active : I2cActive N) (drives : Fin N → Bool)
    (i : Fin N) : Prop :=
  active i ∧ (drives i = false ∨ I2cBusHigh active drives)

/-- Active set after `t` bits: initially every master is active (`t = 0`), and
each cycle advances one bit with wired-AND dropout. -/
def I2cActiveRun {N : Nat} (frame : Fin N → Nat → Bool) :
    Nat → I2cActive N
  | 0 => fun _ => True
  | t + 1 => fun i => I2cNextActive (I2cActiveRun frame t) (fun j => frame j t) i

/-- Wired-AND bus value at cycle `t`: high iff every still-active master drives
high at bit `t`. -/
def I2cWireHigh {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat) : Prop :=
  I2cBusHigh (I2cActiveRun frame t) (fun i => frame i t)

/-- Binary value of a length-`t` frame prefix (`false` = 0, `true` = 1, bit 0
most significant), so numeric order is length-`t` lexicographic order with
`false < true`. -/
def prefixCode {N : Nat} (frame : Fin N → Nat → Bool) (i : Fin N) : Nat → Nat
  | 0 => 0
  | t + 1 => 2 * prefixCode frame i t + (if frame i t then 1 else 0)

/-- Length-`t` lexicographic prefix order with `false < true`:
`PrefixLe frame i j t` says the length-`t` prefix of master `i` is at most
that of master `j`. -/
def PrefixLe {N : Nat} (frame : Fin N → Nat → Bool) (i j : Fin N) (t : Nat) : Prop :=
  prefixCode frame i t ≤ prefixCode frame j t

/-- Concrete `N = 2` low-wire dropout witness: master 0 always drives low
(`false`); master 1 drives high at bit 0 and low afterwards. -/
def i2cFrameDemo (i : Fin 2) (t : Nat) : Bool :=
  if i.val = 1 then (if t = 0 then true else false) else false

/-- Concrete `N = 2` high-wire witness: at bit 0 both masters drive high; from
bit 1 onward master 0 drives low and master 1 drives high. -/
def i2cFrameHighDemo (i : Fin 2) (t : Nat) : Bool :=
  if i.val = 0 then (if t = 0 then true else false) else true

/-! ## Strengthened headline and companion signatures -/

/-- Strengthened arbitrary-`N` headline combining the prefix characterization,
nonempty survivor (`0 < N`), wire/survivor correspondence, and existence of a
prefix-minimal survivor matching the wire bit. -/
theorem i2c_open_drain_prefix_characterization {N : Nat}
    (frame : Fin N → Nat → Bool) (t : Nat) :
    (∀ i : Fin N, I2cActiveRun frame t i ↔ ∀ j : Fin N, PrefixLe frame i j t) ∧
    (0 < N → ∃ i : Fin N, I2cActiveRun frame t i) ∧
    (I2cWireHigh frame t ↔
      ∀ i : Fin N, I2cActiveRun frame (t + 1) i → frame i t = true) ∧
    (0 < N → ∃ i : Fin N,
      (∀ j : Fin N, PrefixLe frame i j (t + 1)) ∧
      (I2cWireHigh frame t ↔ frame i t = true)) := by
  sorry

/-- Active set at cycle `t` is exactly the set of prefix-minimal masters for
length `t`. -/
theorem i2c_active_iff_prefix_le {N : Nat} (frame : Fin N → Nat → Bool) :
    ∀ (t : Nat) (i : Fin N),
      I2cActiveRun frame t i ↔ ∀ j : Fin N, PrefixLe frame i j t := by
  sorry

/-- Active membership is monotone under decreasing time. -/
theorem i2c_active_monotone {N : Nat} (frame : Fin N → Nat → Bool) :
    ∀ {s t : Nat}, s ≤ t → ∀ i : Fin N,
      I2cActiveRun frame t i → I2cActiveRun frame s i := by
  sorry

/-- For every `N > 0`, every frame schedule and every cycle has at least one
active master (eliminating empty-active vacuity of wired-AND bus high). -/
theorem i2c_nonempty_active {N : Nat} (hN : 0 < N)
    (frame : Fin N → Nat → Bool) :
    ∀ t : Nat, ∃ i : Fin N, I2cActiveRun frame t i := by
  sorry

/-- One-step survivor/wire matching lemma. -/
theorem i2c_kept_matches_wire {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat)
    (i : Fin N) (hi : I2cActiveRun frame (t + 1) i) :
    frame i t = true ↔
      I2cBusHigh (I2cActiveRun frame t) (fun j => frame j t) := by
  sorry

/-- The bus waveform at cycle `t` equals the bit of any survivor into cycle
`t + 1`. -/
theorem i2c_wire_eq_survivor {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat)
    (i : Fin N) (hi : I2cActiveRun frame (t + 1) i) :
    I2cWireHigh frame t ↔ frame i t = true := by
  sorry

/-- Wire high at cycle `t` iff every survivor of bit `t` drove high. -/
theorem i2c_wire_iff_all_survivors_high {N : Nat}
    (frame : Fin N → Nat → Bool) (t : Nat) :
    I2cWireHigh frame t ↔
      ∀ i : Fin N, I2cActiveRun frame (t + 1) i → frame i t = true := by
  sorry

/-- For `N > 0`, some prefix-minimal survivor at `t + 1` has its bit at `t`
equal to the wire value at cycle `t`. -/
theorem i2c_wire_eq_prefix_min {N : Nat} (hN : 0 < N)
    (frame : Fin N → Nat → Bool) (t : Nat) :
    ∃ i : Fin N,
      (∀ j : Fin N, PrefixLe frame i j (t + 1)) ∧
      (I2cWireHigh frame t ↔ frame i t = true) := by
  sorry

/-- All survivors after `t` bits agree on every earlier bit. -/
theorem i2c_active_agree {N : Nat} (frame : Fin N → Nat → Bool) :
    ∀ (t : Nat) (i j : Fin N), I2cActiveRun frame t i →
      I2cActiveRun frame t j → ∀ u, u < t → frame i u = frame j u := by
  sorry

/-- Two masters whose frames differ at some bit cannot both remain active
after that bit. -/
theorem i2c_distinct_loses {N : Nat} (frame : Fin N → Nat → Bool) (i j : Fin N)
    (hdiff : ∃ u, frame i u ≠ frame j u) :
    ∃ t, ¬ (I2cActiveRun frame t i ∧ I2cActiveRun frame t j) := by
  sorry

/-- If a unique prefix-minimal master exists at `t`, it is the unique active
survivor at `t` (uniqueness modulo equal prefixes). -/
theorem i2c_unique_survivor {N : Nat} (frame : Fin N → Nat → Bool) (t : Nat) (i : Fin N)
    (hmin : ∀ j : Fin N, PrefixLe frame i j t)
    (huniq : ∀ j : Fin N, (∀ k : Fin N, PrefixLe frame j k t) → j = i) :
    I2cActiveRun frame t i ∧
      ∀ j : Fin N, I2cActiveRun frame t j → j = i := by
  sorry

/-- For `N > 0` and pairwise-distinct frames, eventually there is a unique
active survivor at every cycle `t ≥ T`. -/
theorem i2c_eventual_unique_survivor {N : Nat} (hN : 0 < N)
    (frame : Fin N → Nat → Bool)
    (hsep : ∀ i j : Fin N, i ≠ j → ∃ u : Nat, frame i u ≠ frame j u) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t →
      ∃ i : Fin N, I2cActiveRun frame t i ∧
        ∀ j : Fin N, I2cActiveRun frame t j → j = i := by
  sorry

/-- Concrete `N = 2` low-wire dropout witness with explicit headline
instantiation at cycle 1. -/
theorem i2c_arbitration_witness :
    (∀ i : Fin 2, I2cActiveRun i2cFrameDemo 1 i ↔
      ∀ j : Fin 2, PrefixLe i2cFrameDemo i j 1) ∧
    (∃ i : Fin 2, I2cActiveRun i2cFrameDemo 1 i) ∧
    ¬ I2cActiveRun i2cFrameDemo 1 (1 : Fin 2) ∧
    I2cActiveRun i2cFrameDemo 1 (0 : Fin 2) ∧
    ¬ I2cWireHigh i2cFrameDemo 0 := by
  sorry

/-- Concrete `N = 2` high-wire witness: cycle 0 wire high with both masters
active, cycle 1 wire low with master 1 dropping at cycle 2 and master 0
surviving. -/
theorem i2c_wire_high_witness :
    I2cWireHigh i2cFrameHighDemo 0 ∧
    I2cActiveRun i2cFrameHighDemo 1 (0 : Fin 2) ∧
    I2cActiveRun i2cFrameHighDemo 1 (1 : Fin 2) ∧
    ¬ I2cActiveRun i2cFrameHighDemo 2 (1 : Fin 2) ∧
    I2cActiveRun i2cFrameHighDemo 2 (0 : Fin 2) ∧
    ¬ I2cWireHigh i2cFrameHighDemo 1 := by
  sorry

end SilicaMine.Protocol.I2cArbitration.Skeleton

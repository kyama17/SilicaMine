import SilicaMine.Spec.RtlArbiter
import SilicaMine.Spec.Gen.ArbiterN4

/-!
# Generated `rr_arbiter` (`N_REQ = 4`) -> hand-written RTL arbiter

This is the bit-level control-block instance of the generated-model link.  The
module `SilicaMine.Spec.Gen.ArbiterN4` is emitted by `scripts/yosys_to_lean.py`
from the checked-in Yosys 0.33 JSON of `rtl/rr_arbiter.sv` at `N_REQ = 4`
(73 cells, including `$mod/$shiftx/$shift/$neg/$or/$logic_and` and the 4-bit
`$not/$and`).  Nothing in the generated file is hand-edited; a fresh `--check`
emission is byte-identical.

The link decodes the generated state into `RtlArbiterState` with `toRtl`, and
the request word into `ArbInput` with `arbInputOfBits`.  The table
`gStep_state` covers all 4 x 16 x 16 = 1,024 generated state/input pairs with
`decide +revert`; the headline `genArb_step` transfers the table to the
`Nat`-indexed `ArbInput` (only `req 0 .. req 3` is read) and needs no invariant
hypothesis.  `genArb_reset`, `genArb_init`, `genArb_out` and `genArb_trace`
are the reset/init/output/trace equalities, and the four RTL corollaries are
re-derived by composing `genArb_trace` with the existing RTL theorems.

The `$shiftx` amount is the 32-bit `(ptr + m) umod 4`; `shiftx_in_range` proves
it is always in `[0, 4)`, so the emitter's total 2-state completion (out of
range -> 0) and its negative-amount branch are never exercised.  This is a
statement about the checked-in netlist, not about Yosys' X semantics.

The helper definitions live in `SilicaMine.Spec.ArbiterLink` because the F3a
FIFO link already owns `toRtl`/`gStep`/`gOut`/`gInit`/`gRun` in
`SilicaMine.Spec`.  The file-local notations below keep the frozen theorem
statements (`toRtl`, `gStep`, ...) readable in this file; the theorem names
`genArb_*` are in `SilicaMine.Spec` as contracted.

Scope: `N_REQ = 4` only, Yosys 0.33, two-state values, reset deasserted on
every linked step, no synthesis or timing claim.  The 19
`Protocol.RoundRobinArbiter` theorems are re-instantiated, not new.
-/

set_option autoImplicit false
set_option maxRecDepth 1000

namespace SilicaMine.Spec.ArbiterLink

open SilicaMine.Protocol
open SilicaMine.Spec.Gen.ArbiterN4

/-- Decode the generated state into the hand-written RTL state. -/
def toRtl (s : GArbState) : RtlArbiterState :=
  { ptr := ⟨s.ptr.toNat, by have := s.ptr.isLt; omega⟩
    grant := fun k => s.grant.getLsbD k.val }

/-- Local decidable equality for the hand-written RTL state (it has no
`deriving` in `Spec/RtlArbiter.lean`).  The instance is constructive and adds
no axiom. -/
instance : DecidableEq RtlArbiterState :=
  fun a b => decidable_of_iff (a.ptr = b.ptr ∧ a.grant = b.grant) (by
    constructor
    · rintro ⟨h1, h2⟩
      cases a; cases b
      simp_all
    · intro h
      cases h
      exact ⟨rfl, rfl⟩)

/-- Decode a 4-bit request word into the `Nat -> Bool` RTL input; bits outside
the port read as `false`. -/
def arbInputOfBits (r : BitVec 4) : ArbInput :=
  { req := fun k => r.getLsbD k }

/-- Encode the RTL input into the 4-bit port word (LE: bit 0 is `req 0`). -/
def reqWord (i : ArbInput) : BitVec 4 :=
  BitVec.ofBoolListLE [i.req 0, i.req 1, i.req 2, i.req 3]

/-- The generated clock-edge transition with the reset deasserted. -/
def gStep (s : GArbState) (i : ArbInput) : GArbState :=
  step s true (reqWord i)

/-- The generated Moore output: the four-bit `grant` port. -/
def gOut (s : GArbState) : BitVec 4 := out s

/-- The generated post-reset state. -/
def gInit : GArbState := init

/-- Decode the generated 4-bit grant output into the `ArbOutput` interface. -/
def toOut (g : BitVec 4) : ArbOutput := { grant := fun k => g.getLsbD k }

/-- Generated trajectory, reset already applied. -/
def gRun (inp : Nat → ArbInput) : Nat → GArbState
  | 0 => gInit
  | t + 1 => gStep (gRun inp t) (inp t)

end SilicaMine.Spec.ArbiterLink

namespace SilicaMine.Spec

open SilicaMine.Protocol
open SilicaMine.Spec.Gen.ArbiterN4

-- The F3a FIFO link owns these names in `SilicaMine.Spec`; the local
-- notations keep the contracted statement text and point at the arbiter
-- helpers above.
local notation "toRtl" => SilicaMine.Spec.ArbiterLink.toRtl
local notation "arbInputOfBits" => SilicaMine.Spec.ArbiterLink.arbInputOfBits
local notation "reqWord" => SilicaMine.Spec.ArbiterLink.reqWord
local notation "gStep" => SilicaMine.Spec.ArbiterLink.gStep
local notation "gOut" => SilicaMine.Spec.ArbiterLink.gOut
local notation "gInit" => SilicaMine.Spec.ArbiterLink.gInit
local notation "toOut" => SilicaMine.Spec.ArbiterLink.toOut
local notation "gRun" => SilicaMine.Spec.ArbiterLink.gRun

/-! ## Index arithmetic -/

/-- The `$mod 4` result is in range: `(x umod 4).toNat < 4`.  This is the
kernel-checked reason the `$shiftx` x-fill path is unreachable here. -/
theorem shiftx_in_range (x : BitVec 32) : (x.umod (4 : BitVec 32)).toNat < 4 := by
  have h := Nat.mod_lt x.toNat (by decide : 0 < 4)
  simpa [BitVec.umod] using h

theorem reqWord_getLsbD (i : ArbInput) (k : Nat) (hk : k < 4) :
    (reqWord i).getLsbD k = i.req k := by
  simp only [SilicaMine.Spec.ArbiterLink.reqWord, BitVec.getLsbD_ofBoolListLE]
  interval_cases k <;> rfl

/-- The RTL step only reads `req 0 .. req 3`. -/
theorem rtlArbiterStep_req_congr (s : RtlArbiterState) {a b : ArbInput}
    (h : ∀ k, k < 4 → a.req k = b.req k) :
    rtlArbiterStep s a = rtlArbiterStep s b := by
  have h0 := h (s.ptr.val % 4) (Nat.mod_lt _ (by decide))
  have h1 := h ((s.ptr.val + 1) % 4) (Nat.mod_lt _ (by decide))
  have h2 := h ((s.ptr.val + 1 + 1) % 4) (Nat.mod_lt _ (by decide))
  have h3 := h ((s.ptr.val + 1 + 1 + 1) % 4) (Nat.mod_lt _ (by decide))
  have hscan : rtlArbiterScan s.ptr.val a.req = rtlArbiterScan s.ptr.val b.req := by
    simp [rtlArbiterScan, h0, h1, h2, h3]
  unfold rtlArbiterStep
  rw [hscan]
  congr 1
  apply Fin.ext
  simp [rtlArbiterNextPtr, arbNextPtr, findGrant, scanFrom, h0, h1, h2, h3]

/-! ## The 1,024-case table and the headline -/

/-- **The 1,024-case table.**  For every generated state (4 pointers x 16 grant
words) and every 4-bit request word (16), the emitted transition decodes to the
hand-written RTL step.  `decide +revert` enumerates 4 x 16 x 16 = 1,024 cases;
the old `grant` is dead in the cone but is still enumerated, so the statement
needs no reachability hypothesis. -/
theorem gStep_state (s : GArbState) (r : BitVec 4) :
    toRtl (step s true r) = rtlArbiterStep (toRtl s) (arbInputOfBits r) := by
  decide +revert

/-- **Headline.**  The emitted transition commutes with the state decode, for
every generated state and every `ArbInput` (only `req 0 .. req 3` is read).
There is no invariant hypothesis. -/
theorem genArb_step (s : GArbState) (i : ArbInput) :
    toRtl (gStep s i) = rtlArbiterStep (toRtl s) i := by
  change toRtl (step s true (reqWord i)) = rtlArbiterStep (toRtl s) i
  rw [gStep_state]
  exact rtlArbiterStep_req_congr (toRtl s)
    (a := arbInputOfBits (reqWord i)) (b := i)
    (fun k hk => reqWord_getLsbD i k hk)

/-! ## Reset, init, output and trace -/

/-- The asynchronous active-low reset clears both registers. -/
theorem genArb_reset (s : GArbState) (r : BitVec 4) :
    step s false r = init := by
  rfl

/-- The generated post-reset state decodes to the hand-written RTL init. -/
theorem genArb_init : toRtl init = rtlArbiterInit := by
  simp [SilicaMine.Spec.ArbiterLink.toRtl, init, rtlArbiterInit]

/-- The emitted Moore output decodes to the RTL output. -/
theorem genArb_out (s : GArbState) : toOut (out s) = rtlArbiterOut (toRtl s) := by
  show (⟨(toOut (out s)).grant⟩ : ArbOutput) = ⟨(rtlArbiterOut (toRtl s)).grant⟩
  congr 1
  funext k
  by_cases hk : k < 4
  · change s.grant.getLsbD k = (rtlArbiterOut (toRtl s)).grant k
    simp [rtlArbiterOut, SilicaMine.Spec.ArbiterLink.toRtl, hk]
  · change s.grant.getLsbD k = (rtlArbiterOut (toRtl s)).grant k
    have hk4 : 4 ≤ k := Nat.le_of_not_lt hk
    rw [BitVec.getLsbD_of_ge s.grant k hk4]
    simp [rtlArbiterOut, hk]

/-- **Trace equivalence.**  The decode of the generated trajectory is the
hand-written RTL trajectory at every cycle. -/
theorem genArb_trace (inp : Nat → ArbInput) (t : Nat) :
    toRtl (gRun inp t) = rtlArbiterRun inp t := by
  change toRtl (gRun inp t) = rtlArbiterCircuit.run inp t
  induction t with
  | zero =>
    change toRtl gInit = rtlArbiterInit
    rw [SilicaMine.Spec.ArbiterLink.gInit, genArb_init]
  | succ t ih =>
    change toRtl (gStep (gRun inp t) (inp t)) =
      rtlArbiterStep (rtlArbiterCircuit.run inp t) (inp t)
    rw [genArb_step, ih]

/-! ## The four RTL corollaries (re-derived, not new) -/

/-- **At most one grant (generated).** -/
theorem genArb_onehot0 (inp : Nat → ArbInput) (t : Nat) (i j : Fin 4)
    (hi : (toOut (gOut (gRun inp t))).grant i.val = true)
    (hj : (toOut (gOut (gRun inp t))).grant j.val = true) :
    i = j := by
  simp only [SilicaMine.Spec.ArbiterLink.gOut] at hi hj
  rw [genArb_out, genArb_trace] at hi hj
  exact rtlArbiter_onehot0 inp t i j hi hj

/-- **Grant implies request (generated).** -/
theorem genArb_grant_implies_req (inp : Nat → ArbInput) (t : Nat) (i : Fin 4)
    (h : (toOut (gOut (gRun inp (t + 1)))).grant i.val = true) :
    (inp t).req i.val = true := by
  simp only [SilicaMine.Spec.ArbiterLink.gOut] at h
  rw [genArb_out, genArb_trace] at h
  exact rtlArbiter_grant_implies_req inp t i h

/-- **Work conservation (generated).** -/
theorem genArb_work_conserving (inp : Nat → ArbInput) (t : Nat)
    (h : ∃ i : Fin 4, (inp t).req i.val = true) :
    ∃ j : Fin 4, (toOut (gOut (gRun inp (t + 1)))).grant j.val = true := by
  obtain ⟨j, hj⟩ := rtlArbiter_work_conserving inp t h
  refine ⟨j, ?_⟩
  simp only [SilicaMine.Spec.ArbiterLink.gOut]
  rw [genArb_out, genArb_trace]
  exact hj

/-- **Starvation freedom (generated).** -/
theorem genArb_starvation_free (inp : Nat → ArbInput) (i : Fin 4)
    (hreq : ∀ t, (inp t).req i.val = true) :
    ∃ t, t ≤ 5 ∧ (toOut (gOut (gRun inp t))).grant i.val = true := by
  obtain ⟨t, ht, hg⟩ := rtlArbiter_starvation_free inp i hreq
  refine ⟨t, ht, ?_⟩
  simp only [SilicaMine.Spec.ArbiterLink.gOut]
  rw [genArb_out, genArb_trace]
  exact hg

end SilicaMine.Spec

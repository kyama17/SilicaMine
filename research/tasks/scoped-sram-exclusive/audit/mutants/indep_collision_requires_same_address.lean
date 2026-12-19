/-
INDEPENDENT MUTANT (must be rejected; authored from contract.json semantics):
the frozen contract defines `SramExclusive` as

    ∀ t, ¬ (we = .one ∧ re = .one ∧ raddr = waddr),

so an asserted read and write at *different* addresses satisfies the protocol.
This mutant drops the `raddr = waddr` conjunct from the `memStep` collision
test (treating any simultaneous asserted read and write as a collision).  The
stream `cleanDiffAddrStream` below asserts a write to address 0 and a read from
address 1 on every cycle, satisfies `SramExclusiveKnownProtocol`, yet the mutant
misclassifies it as a collision and forces cell 0 to `.x`.  Hence the contract's
multi-cycle all-known invariant (`mem_scoped_exclusive_run_invariant`, hence
zero-error positive recovery) fails at cycle 1.  No production proof is edited.
-/
import SilicaMine.Spec.ScopedSramExclusive

set_option autoImplicit false

namespace SilicaMine.Spec.ScopedSramExclusive.Independent

open SilicaMine.Core
open SilicaMine.Spec

/-- Mutant `memStep`: collision test drops the same-address equality
`raddr = waddr`, so any asserted read plus asserted write is tainted. -/
def memStepMut {D : Nat} (s : XStateW D) (i : SRAMInput D) : XStateW D :=
  if i.we = .one then
    if i.re = .one then
      Function.update s i.waddr { reg := .x, underRst := false, muxX := false }
    else
      Function.update s i.waddr
        (xStep (s i.waddr) { inValid := .one, inData := i.din, outReady := i.re })
  else s

def memCircuitMut (D : Nat) : SeqCircuit (XStateW D) (SRAMInput D) (XStateW D) where
  init := fun _ => { reg := .zero, underRst := false, muxX := false }
  next s i := memStepMut s i
  out s := s

/-- Protocol-satisfying stream with read/write at different addresses:
`we = .one`, `re = .one`, `waddr = 0`, `raddr = 1`, known `din = .one`.
It satisfies `SramExclusiveKnownProtocol` because `raddr ≠ waddr`. -/
def cleanDiffAddrStream : Nat → SRAMInput 2 :=
  fun _ => { waddr := 0, raddr := 1, we := .one, re := .one, din := .one }

/-- The kill: the contract invariant requires every cell of the circuit state
under a protocol stream to be `.zero` or `.one`; the mutant's cell 0 is `.x`. -/
theorem indep_collision_requires_same_address :
    (((memCircuitMut 2).eval cleanDiffAddrStream 1) 0).reg = .zero ∨
      (((memCircuitMut 2).eval cleanDiffAddrStream 1) 0).reg = .one := by
  simp [SeqCircuit.eval, SeqCircuit.run, memCircuitMut, memStepMut,
    cleanDiffAddrStream]

end SilicaMine.Spec.ScopedSramExclusive.Independent

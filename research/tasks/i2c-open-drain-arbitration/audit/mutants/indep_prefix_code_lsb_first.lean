/-
INDEPENDENT MUTANT (Stage 4 reviewer, must be rejected): `prefixCode` appends
each new frame bit as the *least* significant bit instead of making the
earliest bit most significant.  This agrees at `t = 0` and `t = 1`, so it can
only be killed by genuine multi-cycle prefix content.  On `frameLSB`
(master 0 `true, false`, master 1 `false, true`), master 1 is the unique
survivor at cycle 2, hence by the contract's prefix characterization must be
prefix-minimal; under the LSB-first code master 0 has the smaller code (1 < 2),
so the characterization fails.

Written from `contract.json` only.  `lake env lean` must exit non-zero; the
audit counts this file as killed.
-/
import SilicaMine.Protocol.I2cArbitration

set_option autoImplicit false

namespace SilicaMine.Protocol.I2cArbitration.IndepMutants

open SilicaMine.Protocol.I2cArbitration

/-- Mutant length-t prefix encoding with bit 0 least significant. -/
def prefixCodeLSB {N : Nat} (frame : Fin N → Nat → Bool) (i : Fin N) : Nat → Nat
  | 0 => 0
  | t + 1 => prefixCodeLSB frame i t + (if frame i t then 2 ^ t else 0)

/-- Mutant prefix order induced by the LSB-first encoding. -/
def PrefixLeLSB {N : Nat} (frame : Fin N → Nat → Bool) (i j : Fin N) (t : Nat) : Prop :=
  prefixCodeLSB frame i t ≤ prefixCodeLSB frame j t

/-- Concrete N = 2 frames with master 0 `true, false, ...` and master 1
`false, true, true, ...`; master 1 dominates at bit 0 and survives at bit 1. -/
private def frameLSB (i : Fin 2) (t : Nat) : Bool :=
  if i.val = 0 then (if t = 0 then true else false)
  else (if t = 0 then false else true)

/-- The kill: master 1 is active at cycle 2 (contract semantics), so the
prefix characterization forces it to be prefix-minimal, but under the
LSB-first code master 0 has code 1 while master 1 has code 2. -/
theorem indep_prefix_code_lsb_first :
    I2cActiveRun frameLSB 2 (1 : Fin 2) →
      PrefixLeLSB frameLSB (1 : Fin 2) (0 : Fin 2) 2 := by
  intro _
  simp [PrefixLeLSB, prefixCodeLSB, frameLSB]

end SilicaMine.Protocol.I2cArbitration.IndepMutants

import SilicaMine.Approx.MXFP8Systolic

/-!
# Mutant: dropped `valid`/`ready` stall check

This mutant replaces the stall-guarded PE update by an unconditional one that
always accumulates the block dot product.  The accompanying lemma claims that a
stalled beat still leaves the state unchanged.  That claim is false for the
buggy datapath, so this file MUST FAIL `lake env lean`.
-/

open SilicaMine.Approx

namespace MutantDropStall

/-- Buggy chain update: ignores the handshake and always accumulates. -/
noncomputable def buggyNext {k : Nat} {Ma εa Sa : ℝ} {N : Nat} (W : MXWeights N k)
    (s : MXChainState N) (i : MXAdmissibleInput k Ma εa Sa) (j : Fin N) : ℝ :=
  s j + mxBlockDot i.actBlock (W.block j)

/-- Mutant claim: a stalled beat leaves the buggy state unchanged. -/
theorem buggy_stall_invariance {k : Nat} {Ma εa Sa : ℝ} {N : Nat}
    (W : MXWeights N k) (s : MXChainState N) (i : MXAdmissibleInput k Ma εa Sa)
    (hstall : mxFire i = false) (j : Fin N) :
    buggyNext W s i j = s j := by
  simp [buggyNext]

end MutantDropStall

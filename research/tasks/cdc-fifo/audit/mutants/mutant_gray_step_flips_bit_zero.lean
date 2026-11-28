/-
MUTANT (must be rejected): the claim that incrementing the pointer always
flips only bit 0 of the Gray code.

It is true for even `n`, but for `n = 1` the code goes `1 -> 3`, so the two
codes differ in bit 1, not bit 0.
-/
import SilicaMine.Protocol.CdcFifo

namespace SilicaMine.Protocol

theorem mutant_gray_step_flips_bit_zero : gray 2 ^^^ gray 1 = 1 := by
  decide

end SilicaMine.Protocol

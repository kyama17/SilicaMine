/-
MUTANT (must be rejected): the claim that the synchronizer always delivers the
old pointer.

When the pointer advances (`5 -> 6`, codes `7 -> 5`), a metastable sample can
resolve to the new code `5`, which decodes to `6`, not `5`.  The mutant
asserts the old value and the proof obligation `6 = 5` is false.
-/
import SilicaMine.Protocol.CdcFifo

namespace SilicaMine.Protocol

theorem mutant_sample_is_old : grayDecode 4 (gray 6) = 5 := by
  rw [grayDecode_gray (W := 4) (n := 6) (by norm_num)]
  norm_num

end SilicaMine.Protocol

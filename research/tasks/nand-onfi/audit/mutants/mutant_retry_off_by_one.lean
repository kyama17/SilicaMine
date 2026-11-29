/-
MUTANT (must be rejected): the claim that the retry loop costs `r` attempts
instead of `r + 1`.

Even the zero-failure case executes one program attempt (616 cycles in the
concrete profile), so the claimed cost 0 is false.
-/
import SilicaMine.Spec.OnfiTiming

namespace SilicaMine.Spec

def docProfile : OnfiProfile where
  tR := 40
  tPROG := 600
  tERS := 4000
  cmdCycles := 1
  addrCycles := 5
  pageBytes := 8
  cyclePerByte := 1
  statusCycles := 2
  maxRetry := 3

theorem mutant_retry_off_by_one : programLoop docProfile 600 0 = 0 := by
  decide

end SilicaMine.Spec

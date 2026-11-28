import Mathlib

set_option autoImplicit false

/-!
# G2 skeleton: `cdc-fifo`

Frozen signatures for the two-clock FIFO.  Bodies are left open; this file
lives outside `SilicaMine/` so the production build never sees a placeholder.
Typecheck with:

    lake env lean research/tasks/cdc-fifo/sketches/Skeleton.lean
-/

namespace SilicaMine.Protocol

variable {α : Type}

/-! ## Gray code -/

def gray (n : Nat) : Nat := n ^^^ (n >>> 1)

theorem gray_inj_on {W n m : Nat} (hn : n < 2 ^ W) (hm : m < 2 ^ W)
    (h : gray n = gray m) : n = m := sorry

theorem gray_step_oneBit (n : Nat) : ∃ k, gray (n + 1) ^^^ gray n = 2 ^ k := sorry

theorem sample_old_or_new {n k s : Nat}
    (hk : gray (n + 1) ^^^ gray n = 2 ^ k)
    (hs : ∀ i, i ≠ k → s.testBit i = (gray n).testBit i) :
    s = gray n ∨ s = gray (n + 1) := sorry

noncomputable def grayDecode (W g : Nat) : Nat :=
  if h : ∃ n, n < 2 ^ W ∧ gray n = g then Classical.choose h else 0

theorem grayDecode_sample {W n k s : Nat} (hn : n + 1 < 2 ^ W)
    (hk : gray (n + 1) ^^^ gray n = 2 ^ k)
    (hs : ∀ i, i ≠ k → s.testBit i = (gray n).testBit i) :
    grayDecode W s = n ∨ grayDecode W s = n + 1 := sorry

theorem sampled_pointer_conservative {W n r k s : Nat} (hn : n + 1 < 2 ^ W)
    (hk : gray (n + 1) ^^^ gray n = 2 ^ k)
    (hs : ∀ i, i ≠ k → s.testBit i = (gray n).testBit i)
    (hr : n + 1 ≤ r) : grayDecode W s ≤ r := sorry

/-! ## Two clock domains -/

inductive Clock where
  | writer
  | reader
  deriving DecidableEq

def wTime (sched : Nat → Clock) : Nat → Nat
  | 0 => 0
  | t + 1 => if sched t = Clock.writer then wTime sched t + 1 else wTime sched t

def rTime (sched : Nat → Clock) : Nat → Nat
  | 0 => 0
  | t + 1 => if sched t = Clock.reader then rTime sched t + 1 else rTime sched t

theorem time_split (sched : Nat → Clock) (t : Nat) :
    wTime sched t + rTime sched t = t := sorry

/-! ## FIFO -/

structure CdcState (α : Type) where
  pushed : List α
  pops : List α

def cdcStep (depth : Nat) (sched : Nat → Clock) (inp : Nat → α) (t : Nat)
    (s : CdcState α) : CdcState α :=
  match sched t with
  | Clock.writer =>
      if s.pushed.length - s.pops.length < depth then
        { s with pushed := s.pushed ++ [inp s.pushed.length] }
      else s
  | Clock.reader =>
      match s.pushed[s.pops.length]? with
      | some d => { s with pops := s.pops ++ [d] }
      | none => s

def cdcRun (depth : Nat) (sched : Nat → Clock) (inp : Nat → α) :
    Nat → CdcState α
  | 0 => ⟨[], []⟩
  | t + 1 => cdcStep depth sched inp t (cdcRun depth sched inp t)

def PushedOk (inp : Nat → α) (s : CdcState α) : Prop :=
  s.pushed = (List.range s.pushed.length).map inp

def PopsOk (inp : Nat → α) (s : CdcState α) : Prop :=
  s.pops = (List.range s.pops.length).map inp

def Bounded (depth : Nat) (s : CdcState α) : Prop :=
  s.pops.length ≤ s.pushed.length ∧ s.pushed.length - s.pops.length ≤ depth

theorem no_underflow (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) :
    (cdcRun depth sched inp t).pops.length ≤
      (cdcRun depth sched inp t).pushed.length := sorry

theorem no_overflow (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) :
    (cdcRun depth sched inp t).pushed.length -
      (cdcRun depth sched inp t).pops.length ≤ depth := sorry

theorem pops_prefix (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t : Nat) :
    (cdcRun depth sched inp t).pops =
      (cdcRun depth sched inp t).pushed.take
        (cdcRun depth sched inp t).pops.length := sorry

theorem kth_pop (depth : Nat) (sched : Nat → Clock) (inp : Nat → α)
    (t k : Nat) (hk : k < (cdcRun depth sched inp t).pops.length) :
    (cdcRun depth sched inp t).pops[k] = inp k := sorry

theorem stale_pointer_no_overflow {depth w r p : Nat} (hp : p ≤ r)
    (h : w - p < depth) : w - r < depth := sorry

theorem stale_pointer_nonempty {w r q : Nat} (hq : q ≤ w) (h : r < q) :
    r < w := sorry

end SilicaMine.Protocol

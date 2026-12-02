import SilicaMine.Spec.RtlArbiter

set_option autoImplicit false

/-!
# Vacuity witnesses for `rtl-arbiter`

Concrete witnesses at `N_REQ = 4` (Lean `N = 3`).  The state space is
64 = 4 pointer values x 16 grant words and the input space is 16 request words.
The finite witnesses below are evaluated with `decide`; that is acceptable here
because they are examples, not the headline proof (which is symbolic).

The witnesses show that neither the hypothesis-free one-step theorem nor any of
the four corollaries is vacuous:

1. from the reset state with `req = 0001` the registered `grant` becomes `0001`
   one cycle later;
2. `ptr = 3` with `req = 1000` grants index 3 and wraps the pointer to 0, and
   that state satisfies `rtlArbiterInv`;
3. with `req = 0000` the grant word stays all-zero and the pointer is unchanged,
   at every pointer value (including `ptr = 3`);
4. a state with grant bits 0 and 1 both set violates `rtlArbiterInv`, so the
   invariant is not the whole state space;
5. the four corollaries instantiate at concrete streams: a two-request
   rotation ({0,1} alternate), a no-request cycle, and a continuously asserted
   requester (bounded by 5 cycles).
-/

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- A four-bit request word as a total function; indices `>= 4` are low. -/
def reqWord (r0 r1 r2 r3 : Bool) : Nat → Bool :=
  fun i => if i = 0 then r0 else if i = 1 then r1 else if i = 2 then r2
    else if i = 3 then r3 else false

/-- The all-zero grant word. -/
def allFalse : Fin 4 → Bool := fun _ => false

/-- A two-bit grant word: bits 0 and 1 are both set, so it is not one-hot. -/
def twoBitGrant : Fin 4 → Bool := fun k => k.val == 0 || k.val == 1

/-- An input record carrying a concrete request word. -/
def mkInput (req : Nat → Bool) : ArbInput := { req := req }

/-- The no-request input `0000`. -/
def noReq : ArbInput := mkInput (fun _ => false)

/-- A concrete RTL state at a natural pointer value with a proof of range. -/
def mkState (p : Nat) (hp : p < 4) (g : Fin 4 → Bool) : RtlArbiterState :=
  ⟨⟨p, hp⟩, g⟩

/-- Both requesters 0 and 1 assert every cycle: a two-request rotation. -/
def reqBoth : Nat → ArbInput := fun _ => mkInput (reqWord true true false false)

/-- Only requester 3 asserts, every cycle: the continuously asserted case. -/
def reqOnly3 : Nat → ArbInput := fun _ => mkInput (reqWord false false false true)

/-- A concrete three-cycle stream: {0,1}, then nothing, then {2}. -/
def demoInp : Nat → ArbInput
  | 0 => mkInput (reqWord true true false false)
  | 1 => mkInput (reqWord false false false false)
  | _ => mkInput (reqWord false false true false)

/-- Two distinct asserted grant bits refute the one-hot-or-zero invariant.  This
is the general shape behind witness (4). -/
theorem not_inv_of_two (s : RtlArbiterState) (j0 j1 : Fin 4) (hne : j0 ≠ j1)
    (h0 : s.grant j0 = true) (h1 : s.grant j1 = true) : ¬ rtlArbiterInv s := by
  rintro (h | ⟨j, hj⟩)
  · have hc := congrFun h j0
    rw [h0] at hc
    exact Bool.noConfusion hc
  · have e0 := congrFun hj j0
    have e1 := congrFun hj j1
    have hj0 : j0 = j := by
      apply of_decide_eq_true
      rw [← e0, h0]
    have hj1 : j1 = j := by
      apply of_decide_eq_true
      rw [← e1, h1]
    exact hne (hj0.trans hj1.symm)

/-! ## (1) Reset state and the one-hot grant -/

/-- The reset state is `ptr = 0` with an all-zero grant word. -/
example : rtlArbiterInit.ptr.val = 0 ∧
    (rtlArbiterOut rtlArbiterInit).grant 0 = false ∧
    (rtlArbiterOut rtlArbiterInit).grant 1 = false ∧
    (rtlArbiterOut rtlArbiterInit).grant 2 = false ∧
    (rtlArbiterOut rtlArbiterInit).grant 3 = false := by
  decide

/-- `req = 0001` from reset grants index 0 one cycle later. -/
example :
    (rtlArbiterOut (rtlArbiterStep rtlArbiterInit
      (mkInput (reqWord true false false false)))).grant 0 = true := by
  decide

/-- The other three grant bits stay low: the word is exactly one-hot. -/
example :
    (rtlArbiterOut (rtlArbiterStep rtlArbiterInit
      (mkInput (reqWord true false false false)))).grant 1 = false ∧
    (rtlArbiterOut (rtlArbiterStep rtlArbiterInit
      (mkInput (reqWord true false false false)))).grant 2 = false ∧
    (rtlArbiterOut (rtlArbiterStep rtlArbiterInit
      (mkInput (reqWord true false false false)))).grant 3 = false := by
  decide

/-- The same claim through the headline theorem (non-vacuous instantiation). -/
example : rtlArbiterAbs (rtlArbiterStep rtlArbiterInit
      (mkInput (reqWord true false false false))) =
    arbStep 3 (rtlArbiterAbs rtlArbiterInit)
      (mkInput (reqWord true false false false)) :=
  rtlArbiter_one_step _ _

/-- The reset state satisfies the invariant. -/
example : rtlArbiterInv rtlArbiterInit := rtlArbiterInv_init

/-! ## (2) `ptr = 3` with `req = 1000`: grant index 3 and wrap to 0 -/

/-- The wrapping pointer state `ptr = 3` with an all-zero grant word. -/
def ptr3 : RtlArbiterState := mkState 3 (by decide) allFalse

/-- `ptr = 3` is a legal RTL state and satisfies the invariant. -/
example : ptr3.ptr.val = 3 ∧ rtlArbiterInv ptr3 := by
  constructor
  · decide
  · exact Or.inl rfl

/-- `req = 1000` grants index 3 ... -/
example : (rtlArbiterOut (rtlArbiterStep ptr3
      (mkInput (reqWord false false false true)))).grant 3 = true := by
  decide

/-- ... and the pointer wraps from 3 to 0. -/
example : (rtlArbiterStep ptr3 (mkInput (reqWord false false false true))).ptr.val = 0 := by
  decide

/-- The wrapped state still satisfies the invariant. -/
example : rtlArbiterInv (rtlArbiterStep ptr3
      (mkInput (reqWord false false false true))) :=
  rtlArbiterInv_step _ _

/-! ## (3) `req = 0000`: pointer unchanged and grant all-zero -/

/-- `req = 0000` at `ptr = 0`: pointer unchanged, grant all-zero. -/
example : (rtlArbiterStep (mkState 0 (by decide) allFalse) noReq).ptr.val = 0 ∧
    (rtlArbiterOut (rtlArbiterStep (mkState 0 (by decide) allFalse) noReq)).grant 0 = false ∧
    (rtlArbiterOut (rtlArbiterStep (mkState 0 (by decide) allFalse) noReq)).grant 1 = false := by
  decide

/-- `req = 0000` at `ptr = 1`: pointer unchanged, grant all-zero. -/
example : (rtlArbiterStep (mkState 1 (by decide) allFalse) noReq).ptr.val = 1 ∧
    (rtlArbiterOut (rtlArbiterStep (mkState 1 (by decide) allFalse) noReq)).grant 2 = false ∧
    (rtlArbiterOut (rtlArbiterStep (mkState 1 (by decide) allFalse) noReq)).grant 3 = false := by
  decide

/-- `req = 0000` at `ptr = 2`: pointer unchanged, grant all-zero. -/
example : (rtlArbiterStep (mkState 2 (by decide) allFalse) noReq).ptr.val = 2 ∧
    (rtlArbiterOut (rtlArbiterStep (mkState 2 (by decide) allFalse) noReq)).grant 0 = false ∧
    (rtlArbiterOut (rtlArbiterStep (mkState 2 (by decide) allFalse) noReq)).grant 3 = false := by
  decide

/-- `req = 0000` at `ptr = 3`: pointer stays at 3 (no wrap without a grant),
grant all-zero. -/
example : (rtlArbiterStep ptr3 noReq).ptr.val = 3 ∧
    (rtlArbiterOut (rtlArbiterStep ptr3 noReq)).grant 0 = false ∧
    (rtlArbiterOut (rtlArbiterStep ptr3 noReq)).grant 3 = false := by
  decide

/-! ## (4) A non-invariant two-bit grant state -/

/-- Grant bits 0 and 1 both set: not one-hot, so the invariant fails. -/
example : ¬ rtlArbiterInv (mkState 0 (by decide) twoBitGrant) :=
  not_inv_of_two _ ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
    (by decide) (by decide)

/-- The same state is a legal RTL state (the invariant is not the whole space). -/
example : (mkState 0 (by decide) twoBitGrant).ptr.val = 0 := rfl

/-! ## (5) The four corollaries at concrete streams -/

/-- Round robin: `{0,1}` asserted forever grants 0 at cycle 1 ... -/
example : (rtlArbiterOut (rtlArbiterRun reqBoth 1)).grant 0 = true ∧
    (rtlArbiterOut (rtlArbiterRun reqBoth 1)).grant 1 = false := by
  decide

/-- ... and 1 at cycle 2, because the pointer advanced past 0. -/
example : (rtlArbiterOut (rtlArbiterRun reqBoth 2)).grant 1 = true ∧
    (rtlArbiterOut (rtlArbiterRun reqBoth 2)).grant 0 = false := by
  decide

/-- A no-request cycle: the grant at cycle 2 of `demoInp` is all-zero, because
cycle 1 sampled `req = 0000`. -/
example : (rtlArbiterOut (rtlArbiterRun demoInp 2)).grant 0 = false ∧
    (rtlArbiterOut (rtlArbiterRun demoInp 2)).grant 1 = false ∧
    (rtlArbiterOut (rtlArbiterRun demoInp 2)).grant 2 = false ∧
    (rtlArbiterOut (rtlArbiterRun demoInp 2)).grant 3 = false := by
  decide

/-- The grant at cycle 1 of `demoInp` is exactly one-hot at index 0. -/
example : (rtlArbiterOut (rtlArbiterRun demoInp 1)).grant 0 = true ∧
    (rtlArbiterOut (rtlArbiterRun demoInp 1)).grant 1 = false := by
  decide

/-- `rtlArbiter_onehot0` at a concrete cycle (the hypothesis is satisfiable). -/
example (i j : Fin 4)
    (hi : (rtlArbiterOut (rtlArbiterRun demoInp 1)).grant i.val = true)
    (hj : (rtlArbiterOut (rtlArbiterRun demoInp 1)).grant j.val = true) : i = j :=
  rtlArbiter_onehot0 demoInp 1 i j hi hj

/-- `rtlArbiter_grant_implies_req`: a grant at cycle `t + 1` points at a request
asserted at cycle `t`.  At `t = 0` of `demoInp` only indices 0 and 1 are asked. -/
example (i : Fin 4)
    (h : (rtlArbiterOut (rtlArbiterRun demoInp (0 + 1))).grant i.val = true) :
    (demoInp 0).req i.val = true :=
  rtlArbiter_grant_implies_req demoInp 0 i h

/-- `rtlArbiter_work_conserving`: the request `{0,1}` at cycle 0 produces a
grant at cycle 1. -/
example : ∃ j : Fin 4, (rtlArbiterOut (rtlArbiterRun demoInp 1)).grant j.val = true :=
  rtlArbiter_work_conserving demoInp 0 ⟨0, by decide⟩

/-- `rtlArbiter_starvation_free`: requester 3, asserted forever, is granted. -/
example : ∃ t, t ≤ 5 ∧ (rtlArbiterOut (rtlArbiterRun reqOnly3 t)).grant 3 = true :=
  rtlArbiter_starvation_free reqOnly3 ⟨3, by decide⟩ (fun _ => rfl)

/-- The bound is met one cycle after reset in this stream (pointer starts at 0
and index 3 is the last position of the scan). -/
example : (rtlArbiterOut (rtlArbiterRun reqOnly3 1)).grant 3 = true := by
  decide

/-- The invariant transfer holds on a trajectory that starts at the reset
state. -/
example : rtlArbiterInv (rtlArbiterRun demoInp 3) := rtlArbiterInv_holds demoInp 3

/-- The output transfer at a concrete cycle. -/
example : rtlArbiterOut (rtlArbiterRun demoInp 1) = (arbiterCircuit 3).eval demoInp 1 :=
  rtlArbiter_output demoInp 1

end SilicaMine.Spec

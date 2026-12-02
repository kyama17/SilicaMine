import SilicaMine.Spec.XOptimismCheck

/-!
# `N = 1` four-state skid oracle for `xoptimism-check` (issue #40)

This is a regression/oracle, **not** a circuit-level soundness claim.

The concrete four-state skid model of `SilicaMine.Spec.XFreeRefinement` has
`4^4 = 256` states and `4^3 = 64` input tuples.  Closure from
`rtlSkidInit4` reaches **48** states.  We check

* `48 × 64 = 3,072` transition-closure checks: every successor of every
  reachable state is reachable;
* `48 × 3 = 144` output checks: for every reachable state and every output
  expression (`outValid = var 0`, `outData = var 1`, `inReady = !(var 2)`),
  the abstract checker accepts exactly when the concrete output is X-free.

The expression-layer `taint_sound` theorem is *not* applied to the circuit;
this file only exercises the checker against the concrete state space.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace SilicaMine.Spec

/-- All four one-bit four-state values. -/
def allBits : List FourState := [.zero, .one, .x, .z]

/-- All `4^4 = 256` four-state skid states. -/
def allStates4 : List RtlSkidState4 :=
  allBits.flatMap (fun mv =>
    allBits.flatMap (fun md =>
      allBits.flatMap (fun sv =>
        allBits.map (fun sd =>
          { mainValid := mv, mainData := md, skidValid := sv, skidData := sd }))))

/-- All `4^3 = 64` four-state input tuples. -/
def allInputs4 : List SkidInput4 :=
  allBits.flatMap (fun iv =>
    allBits.flatMap (fun id =>
      allBits.map (fun or =>
        { inValid := iv, inData := id, outReady := or })))

/-- Order-preserving deduplication, structural in the list argument. -/
def dedupStates (l : List RtlSkidState4) : List RtlSkidState4 :=
  l.foldr (fun x acc => if x ∈ acc then acc else x :: acc) []

/-- All successors of a state. -/
def stepAll (s : RtlSkidState4) : List RtlSkidState4 :=
  allInputs4.map (rtlSkidStep4 s)

/-- The states newly reached from `seen` in one round. -/
def newStates (seen : List RtlSkidState4) : List RtlSkidState4 :=
  dedupStates ((seen.flatMap stepAll).filter (fun s => s ∉ seen))

/-- Breadth-first closure from a seed list. -/
def reach : Nat → List RtlSkidState4 → List RtlSkidState4
  | 0, seen => seen
  | k + 1, seen => reach k (seen ++ newStates seen)

/-- The reachable set: closure from reset in five rounds (the maximum BFS
depth is five). -/
def reachable : List RtlSkidState4 := reach 5 [rtlSkidInit4]

/-- The raw state space has `256` elements. -/
theorem allStates4_length : allStates4.length = 256 := by decide

/-- The input space has `64` elements. -/
theorem allInputs4_length : allInputs4.length = 64 := by decide

/-- Closure from reset reaches `48` states. -/
theorem reachable_length : reachable.length = 48 := by decide

/-- The `48 × 64 = 3,072` transition-closure checks. -/
theorem closure_check_count :
    (reachable.flatMap (fun _ => allInputs4)).length = 3072 := by decide

/-- Every successor of every reachable state is reachable. -/
theorem reachable_closed :
    (reachable.all (fun s =>
      allInputs4.all (fun i => rtlSkidStep4 s i ∈ reachable))) = true := by
  decide

/-- Abstract value of a concrete four-state bit (`X`/`Z` map to `top`). -/
def absVal : FourState → Dom
  | .zero => .cst false
  | .one => .cst true
  | _ => .top

/-- Abstract state: the four registers are `var 0` … `var 3`. -/
def absState (s : RtlSkidState4) : Nat → Dom
  | 0 => absVal s.mainValid
  | 1 => absVal s.mainData
  | 2 => absVal s.skidValid
  | 3 => absVal s.skidData
  | _ => .top

/-- The three output expressions, in the order `outValid`, `outData`,
`inReady`. -/
def outExprs : List Expr := [.var 0, .var 1, .not (.var 2)]

/-- The three concrete output values, in the same order. -/
def outVals (s : RtlSkidState4) : List FourState :=
  [(rtlSkidOut4 s).outValid, (rtlSkidOut4 s).outData, (rtlSkidOut4 s).inReady]

/-- The checker's verdict for an output expression agrees with concrete
X-freedom. -/
def outAgrees (s : RtlSkidState4) : Bool :=
  (outExprs.zip (outVals s)).all (fun p =>
    ((absE p.1 (absState s)) != .top) == xfreeB p.2)

/-- The `48 × 3 = 144` output checks. -/
theorem output_check_count :
    (reachable.flatMap (fun _ => outExprs)).length = 144 := by decide

/-- Every abstract output verdict agrees with concrete X-freedom. -/
theorem reachable_outputs :
    (reachable.all outAgrees) = true := by decide

end SilicaMine.Spec

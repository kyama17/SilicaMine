import SilicaMine.Core.ApproxRefinement

set_option autoImplicit false

/-!
# G2 skeleton: `latency-refinement`

Frozen signatures for latency-indexed refinement.  Bodies are left open; this
file lives outside `SilicaMine/` so the production build never sees a
placeholder.  Typecheck with:

    lake env lean research/tasks/latency-refinement/sketches/Skeleton.lean
-/

namespace SilicaMine.Core

open scoped BigOperators

abbrev StreamSpec (I O : Type) := (Nat → I) → Nat → O

def LatencyRefines {S I O : Type} (obs : O → ℝ) (ε : ℝ) (l : Nat)
    (C : SeqCircuit S I O) (F : StreamSpec I O) : Prop :=
  ∀ (inp : Nat → I) (t : Nat),
    |obs (C.eval inp (t + l)) - obs (F inp t)| ≤ ε

def register {α : Type} (init : α) : SeqCircuit α α α where
  init := init
  next _ i := i
  out s := s

def mapApprox (f : ℝ → ℝ) (e init : ℝ) : SeqCircuit ℝ ℝ ℝ where
  init := init
  next _ i := i
  out s := f s + e

abbrev PipeState : Nat → Type
  | 0 => ℝ
  | k + 1 => PipeState k × ℝ

def pipeApprox : (k : Nat) → (ℝ → ℝ) → (Nat → ℝ) → ℝ →
    SeqCircuit (PipeState k) ℝ ℝ
  | 0, f, e, init => mapApprox f (e 0) init
  | k + 1, f, e, init =>
      (pipeApprox k f e init).seq (mapApprox f (e (k + 1)) init)

theorem latencyRefines_mono {S I O : Type} (obs : O → ℝ) {ε ε' : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs ε l C F) (hε : ε ≤ ε') :
    LatencyRefines obs ε' l C F := sorry

theorem latencyRefines_weaken {S I O : Type} (obs : O → ℝ)
    {ε δ : ℝ} {l : Nat} {C : SeqCircuit S I O} {F G : StreamSpec I O}
    (h : LatencyRefines obs ε l C F)
    (hFG : ∀ (inp : Nat → I) (t : Nat), |obs (F inp t) - obs (G inp t)| ≤ δ) :
    LatencyRefines obs (ε + δ) l C G := sorry

theorem register_eval_succ {α : Type} (init : α) (inp : Nat → α) (t : Nat) :
    (register init).eval inp (t + 1) = inp t := sorry

theorem latencyRefines_register {S I O : Type} (obs : O → ℝ) {ε : ℝ} {l : Nat}
    {C : SeqCircuit S I O} {F : StreamSpec I O}
    (h : LatencyRefines obs ε l C F) (init : O) :
    LatencyRefines obs ε (l + 1) (C.seq (register init)) F := sorry

theorem latencyRefines_seq {S₁ S₂ I M O : Type}
    (C₁ : SeqCircuit S₁ I M) (F₁ : StreamSpec I M)
    (C₂ : SeqCircuit S₂ M O) (f₂ : M → O)
    (obsM : M → ℝ) (obsO : O → ℝ) (ε₁ ε₂ L : ℝ) (l₁ l₂ : Nat)
    (h₁ : LatencyRefines obsM ε₁ l₁ C₁ F₁)
    (h₂ : LatencyRefines obsO ε₂ l₂ C₂ (fun u t => f₂ (u t)))
    (hL : 0 ≤ L)
    (hlip : ∀ a b, |obsO (f₂ a) - obsO (f₂ b)| ≤ L * |obsM a - obsM b|) :
    LatencyRefines obsO (L * ε₁ + ε₂) (l₁ + l₂) (C₁.seq C₂)
      (fun inp t => f₂ (F₁ inp t)) := sorry

theorem mapApprox_latency (f : ℝ → ℝ) (e init : ℝ) (he : 0 ≤ e) :
    LatencyRefines id e 1 (mapApprox f e init) (fun inp t => f (inp t)) := sorry

theorem pipeApprox_latency (k : Nat) (f : ℝ → ℝ) (e : Nat → ℝ) (init : ℝ)
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (he : ∀ i, 0 ≤ e i) :
    LatencyRefines id (∑ i ∈ Finset.range (k + 1), e i) (k + 1)
      (pipeApprox k f e init) (fun inp t => (f^[k + 1]) (inp t)) := sorry

end SilicaMine.Core

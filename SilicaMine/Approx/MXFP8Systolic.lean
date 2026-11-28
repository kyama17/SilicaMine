import SilicaMine.Approx.MXFP8
import SilicaMine.Approx.SystolicArray
import SilicaMine.Core.ApproxRefinement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified MXFP8 systolic array: an end-to-end `ApproxRefines` error theory

This file composes three previously separate developments:

* `SilicaMine.Approx.MXFP8` — block-scaled MXFP8 semantics with one shared
  E8M0 exponent per block of `k` FP8 E4M3 words, its factored dot product
  (`mxBlockDot_eq_factored`) and the block-coupled dot error bound
  (`mx_block_dot_error_bound`); and the outlier/scale-coupling law
  (`mx_outlier_scale_coupling`);
* `SilicaMine.Approx.SystolicArray` — a cycle-accurate weight-stationary
  `N`-PE PE chain with `valid`/`ready` handshake, stall invariance, and a
  bounded local MAC error (`peLocalError`);
* `SilicaMine.Core.ApproxRefinement` — compositional approximate refinement
  (`ApproxRefines`), including the accumulator rule and the contractive
  leaky-feedback uniform bound.

The main object is an `N`-PE MXFP8 systolic datapath.  Every PE owns a
stationary weight block `W.block j : MXBlock k` together with the true real
weight vector `W.real j`.  Every beat carries an activation block plus the true
real activation vector.  An admissible input relates the two by the usual
block-scale hypotheses: the shared exponent is uniformly bounded by `Sa`, the
true entries by `e8m0ToReal scale * Ma`, and the block entries approximate the
true entries within `e8m0ToReal scale * εa`.

The approximate datapath replaces the exact block dot product
`mxBlockDot actBlock (W.block j)` by an arbitrary local MAC operator `mac`
whose arithmetic error is bounded by `ε_pe`.  We prove:

* `mxfp8_beat_dot_error`: the single-PE MXFP8 beat dot error, through the
  factored form and `mx_block_dot_error_bound`;
* `mxfp8_systolic_stall_invariance`: stalled beats leave every exact and
  approximate state untouched;
* `mxfp8_systolic_step_error`: one active beat, one PE, combined MXFP8
  quantization plus PE arithmetic error `peStepErr`;
* `mxfp8_systolic_accum_error`: the arbitrary-cycle accumulator chain error
  `activeCount * stepErr`;
* `mxfp8_systolic_leaky_approxRefines`: a compositional `ApproxRefines`
  instance for the systolic datapath wired into a contractive leaky feedback
  loop, giving the uniform `∀ t` bound `stepErr / (1 - α)`;
* `mxfp8_systolic_outlier_impact`: an outlier that raises the shared E8M0
  exponent from `s_before` to `s_after` rescales the whole accumulated bound
  by `e8m0ToReal s_after / e8m0ToReal s_before`, exactly as the per-element
  quantization step is rescaled by `mx_outlier_scale_coupling`.
-/

namespace SilicaMine.Approx

open scoped BigOperators
open SilicaMine.Core

noncomputable section

/-! ### Beats, inputs, stationary weights -/

/-- One raw MXFP8 systolic beat: handshake lines plus an activation block and
the true real activation vector it is supposed to represent. -/
structure MXInput (k : Nat) where
  /-- Upstream valid line. -/
  valid : Bool
  /-- Downstream ready line. -/
  ready : Bool
  /-- The transmitted MXFP8 activation block. -/
  actBlock : MXBlock k
  /-- The true real activation vector encoded by `actBlock`. -/
  actReal : Fin k → ℝ

/-- An admissible MXFP8 input: the shared E8M0 exponent is bounded by `Sa`, the
true real activation entries by `e8m0ToReal scale * Ma`, and the block entries
approximate the true entries within `e8m0ToReal scale * εa`. -/
structure MXAdmissibleInput (k : Nat) (Ma εa Sa : ℝ) where
  /-- Upstream valid line. -/
  valid : Bool
  /-- Downstream ready line. -/
  ready : Bool
  /-- The transmitted MXFP8 activation block. -/
  actBlock : MXBlock k
  /-- The true real activation vector encoded by `actBlock`. -/
  actReal : Fin k → ℝ
  /-- Uniform bound on the shared E8M0 activation scale. -/
  scale_le : e8m0ToReal actBlock.scale ≤ Sa
  /-- Bound on the true real activation entries. -/
  real_bounded : ∀ l : Fin k, |actReal l| ≤ e8m0ToReal actBlock.scale * Ma
  /-- MXFP8 quantization error of the activation entries. -/
  quant_error :
    ∀ l : Fin k,
      |mxElemToReal actBlock l - actReal l| ≤ e8m0ToReal actBlock.scale * εa

/-- The handshake fires when both `valid` and `ready` are asserted. -/
def mxFire {k : Nat} {Ma εa Sa : ℝ} (i : MXAdmissibleInput k Ma εa Sa) : Bool :=
  SilicaMine.Protocol.fire i.valid i.ready

@[simp]
theorem mxFire_mk {k : Nat} {Ma εa Sa : ℝ} (v r : Bool) (a : MXBlock k)
    (u : Fin k → ℝ) (hs : e8m0ToReal a.scale ≤ Sa)
    (hu : ∀ l : Fin k, |u l| ≤ e8m0ToReal a.scale * Ma)
    (hq : ∀ l : Fin k, |mxElemToReal a l - u l| ≤ e8m0ToReal a.scale * εa) :
    mxFire ⟨v, r, a, u, hs, hu, hq⟩ = SilicaMine.Protocol.fire v r := rfl

/-- Stationary weights of an `N`-PE MXFP8 systolic chain: one MXFP8 block and
the true real weight vector per PE. -/
structure MXWeights (N k : Nat) where
  /-- The stationary MXFP8 weight block of each PE. -/
  block : Fin N → MXBlock k
  /-- The true real weight vector of each PE. -/
  real : Fin N → Fin k → ℝ

/-- Admissibility of the stationary weights: shared exponents bounded by `Sb`,
true weights by `e8m0ToReal scale * Mb`, and MXFP8 quantization error within
`e8m0ToReal scale * εb`. -/
structure MXWeightAdmissible {N k : Nat} (W : MXWeights N k) (Mb εb Sb : ℝ) : Prop where
  /-- Uniform bound on every PE's shared E8M0 weight scale. -/
  scale_le : ∀ j : Fin N, e8m0ToReal (W.block j).scale ≤ Sb
  /-- Bound on the true real stationary weights. -/
  real_bounded : ∀ (j : Fin N) (l : Fin k), |W.real j l| ≤ e8m0ToReal (W.block j).scale * Mb
  /-- MXFP8 quantization error of the stationary weights. -/
  quant_error :
    ∀ (j : Fin N) (l : Fin k),
      |mxElemToReal (W.block j) l - W.real j l| ≤ e8m0ToReal (W.block j).scale * εb

/-! ### Error parameters -/

/-- Per-PE, per-active-beat error: MXFP8 block-scale quantization of both
operands plus the local PE arithmetic error `εpe`. -/
def peStepErr (k : Nat) (Sa Sb Ma Mb εa εb εpe : ℝ) : ℝ :=
  (k : ℝ) * (Sa * Sb) * (εa * Mb + Ma * εb + εa * εb) + εpe

/-- Chain-level per-active-beat error of an `N`-PE systolic chain. -/
def stepErr (N k : Nat) (Sa Sb Ma Mb εa εb εpe : ℝ) : ℝ :=
  (N : ℝ) * peStepErr k Sa Sb Ma Mb εa εb εpe

/-- The factor by which a shared-exponent change `s_before → s_after` rescales
every element's quantization step. -/
def outlierScaleFactor (s_before s_after : BitVec 8) : ℝ :=
  e8m0ToReal s_after / e8m0ToReal s_before

theorem peStepErr_nonneg {k : Nat} {Sa Sb Ma Mb εa εb εpe : ℝ}
    (hSa : 0 ≤ Sa) (hSb : 0 ≤ Sb) (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb)
    (hεa : 0 ≤ εa) (hεb : 0 ≤ εb) (hεpe : 0 ≤ εpe) :
    0 ≤ peStepErr k Sa Sb Ma Mb εa εb εpe := by
  unfold peStepErr
  have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hbr : 0 ≤ εa * Mb + Ma * εb + εa * εb := by
    have h1 : 0 ≤ εa * Mb := mul_nonneg hεa hMb
    have h2 : 0 ≤ Ma * εb := mul_nonneg hMa hεb
    have h3 : 0 ≤ εa * εb := mul_nonneg hεa hεb
    linarith
  have hprod : 0 ≤ Sa * Sb := mul_nonneg hSa hSb
  have hmain : 0 ≤ (k : ℝ) * (Sa * Sb) * (εa * Mb + Ma * εb + εa * εb) :=
    mul_nonneg (mul_nonneg hk hprod) hbr
  linarith

theorem stepErr_nonneg {N k : Nat} {Sa Sb Ma Mb εa εb εpe : ℝ}
    (hSa : 0 ≤ Sa) (hSb : 0 ≤ Sb) (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb)
    (hεa : 0 ≤ εa) (hεb : 0 ≤ εb) (hεpe : 0 ≤ εpe) :
    0 ≤ stepErr N k Sa Sb Ma Mb εa εb εpe := by
  unfold stepErr
  exact mul_nonneg (by positivity)
    (peStepErr_nonneg hSa hSb hMa hMb hεa hεb hεpe)

/-! ### The systolic circuits -/

/-- Accumulator state of an `N`-PE systolic chain. -/
abbrev MXChainState (N : Nat) := Fin N → ℝ

/-- The exact real-valued weight-stationary systolic accumulator chain: on a
firing beat each PE adds the exact real dot product of the true activation and
true weight vectors. -/
def exactSystolic (Ma εa Sa : ℝ) {N k : Nat} (W : MXWeights N k) :
    SeqCircuit (MXChainState N) (MXAdmissibleInput k Ma εa Sa) ℝ where
  init := fun _ => 0
  next := fun s i j =>
    if mxFire i then
      s j + ∑ l : Fin k, i.actReal l * W.real j l
    else s j
  out := fun s => ∑ j : Fin N, s j

/-- The approximate MXFP8 systolic accumulator chain.  Each PE computes the
MXFP8 block dot product of the received activation block with its stationary
weight block, passes it through a local MAC operator `mac` whose arithmetic
error is bounded by `εpe`, and accumulates.  Stalled beats leave the state
untouched. -/
def approxSystolic (Ma εa Sa : ℝ) {N k : Nat} (mac : ℝ → ℝ → ℝ → ℝ)
    (W : MXWeights N k) :
    SeqCircuit (MXChainState N) (MXAdmissibleInput k Ma εa Sa) ℝ where
  init := fun _ => 0
  next := fun s i j =>
    if mxFire i then
      mac (s j) (mxBlockDot i.actBlock (W.block j)) 1
    else s j
  out := fun s => ∑ j : Fin N, s j

/-- The exact real-valued systolic datapath as a streaming stage: on a firing
beat each PE latches the exact real dot product; a stalled beat holds the
previous value.  The observed output is the sum over PEs, so one output vector
is produced per beat (and hence one real number per cycle). -/
def exactMXStage (Ma εa Sa : ℝ) {N k : Nat} (W : MXWeights N k) :
    SeqCircuit (MXChainState N) (MXAdmissibleInput k Ma εa Sa) ℝ where
  init := fun _ => 0
  next := fun s i j =>
    if mxFire i then
      ∑ l : Fin k, i.actReal l * W.real j l
    else s j
  out := fun s => ∑ j : Fin N, s j

/-- The approximate MXFP8 systolic datapath as a streaming stage: each PE
latches the (locally erroneous) MXFP8 block dot product on firing beats and
holds it under backpressure. -/
def approxMXStage (Ma εa Sa : ℝ) {N k : Nat} (mac : ℝ → ℝ → ℝ → ℝ)
    (W : MXWeights N k) :
    SeqCircuit (MXChainState N) (MXAdmissibleInput k Ma εa Sa) ℝ where
  init := fun _ => 0
  next := fun s i j =>
    if mxFire i then
      mac 0 (mxBlockDot i.actBlock (W.block j)) 1
    else s j
  out := fun s => ∑ j : Fin N, s j

/-- Number of firing (non-stalled) MXFP8 systolic beats in the first `t`
cycles. -/
def mxActiveCount {k : Nat} {Ma εa Sa : ℝ}
    (inp : Nat → MXAdmissibleInput k Ma εa Sa) (t : Nat) : Nat :=
  ∑ k' ∈ Finset.range t, if mxFire (inp k') then 1 else 0

/-! ### L1: the single-beat MXFP8 dot error -/

/-- **L1** (`mxfp8_beat_dot_error`) — single-PE MXFP8 block dot product error
bound.

The right-hand side is written through the factored dot product so that the
shared E8M0 scales appear explicitly.  The proof first rewrites
`mxFactoredDot` back to `mxBlockDot` with `mxBlockDot_eq_factored` and then
invokes `mx_block_dot_error_bound`. -/
theorem mxfp8_beat_dot_error {k : Nat} (a b : MXBlock k)
    (u v : Fin k → ℝ) (Ma Mb εa εb : ℝ)
    (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) (hεa : 0 ≤ εa) (hεb : 0 ≤ εb)
    (hu : ∀ i : Fin k, |u i| ≤ e8m0ToReal a.scale * Ma)
    (hv : ∀ i : Fin k, |v i| ≤ e8m0ToReal b.scale * Mb)
    (ha : ∀ i : Fin k, |mxElemToReal a i - u i| ≤ e8m0ToReal a.scale * εa)
    (hb : ∀ i : Fin k, |mxElemToReal b i - v i| ≤ e8m0ToReal b.scale * εb) :
    |mxFactoredDot a b - ∑ i : Fin k, u i * v i| ≤
      (k : ℝ) * (e8m0ToReal a.scale * e8m0ToReal b.scale) *
        (εa * Mb + Ma * εb + εa * εb) := by
  rw [← mxBlockDot_eq_factored]
  exact mx_block_dot_error_bound a b u v Ma Mb εa εb
    (mul_nonneg (le_of_lt (e8m0ToReal_pos a.scale)) hMa)
    (mul_nonneg (le_of_lt (e8m0ToReal_pos b.scale)) hMb)
    (mul_nonneg (le_of_lt (e8m0ToReal_pos a.scale)) hεa)
    (mul_nonneg (le_of_lt (e8m0ToReal_pos b.scale)) hεb)
    hu hv ha hb

/-- A single approximate MXFP8 MAC beat: the MXFP8 block dot error plus the
local PE arithmetic error, with the block dot kept in `mxBlockDot` form. -/
theorem mxfp8_pe_beat_error {k : Nat} (mac : ℝ → ℝ → ℝ → ℝ)
    (a b : MXBlock k) (u v : Fin k → ℝ) (acc : ℝ)
    (Ma Mb εa εb εpe : ℝ)
    (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) (hεa : 0 ≤ εa) (hεb : 0 ≤ εb)
    (_hεpe : 0 ≤ εpe)
    (hmac : ∀ acc x w : ℝ, |peLocalError mac acc x w| ≤ εpe)
    (hu : ∀ i : Fin k, |u i| ≤ e8m0ToReal a.scale * Ma)
    (hv : ∀ i : Fin k, |v i| ≤ e8m0ToReal b.scale * Mb)
    (ha : ∀ i : Fin k, |mxElemToReal a i - u i| ≤ e8m0ToReal a.scale * εa)
    (hb : ∀ i : Fin k, |mxElemToReal b i - v i| ≤ e8m0ToReal b.scale * εb) :
    |mac acc (mxBlockDot a b) 1 - (acc + ∑ i : Fin k, u i * v i)| ≤
      (k : ℝ) * (e8m0ToReal a.scale * e8m0ToReal b.scale) *
        (εa * Mb + Ma * εb + εa * εb) + εpe := by
  have hdot := mxfp8_beat_dot_error a b u v Ma Mb εa εb hMa hMb hεa hεb
    hu hv ha hb
  have hpe : |peLocalError mac acc (mxBlockDot a b) 1| ≤ εpe :=
    hmac acc (mxBlockDot a b) 1
  have hdecomp :
      mac acc (mxBlockDot a b) 1 - (acc + ∑ i : Fin k, u i * v i) =
        peLocalError mac acc (mxBlockDot a b) 1 +
          (mxBlockDot a b - ∑ i : Fin k, u i * v i) := by
    unfold peLocalError
    ring
  have hdot' : |mxBlockDot a b - ∑ i : Fin k, u i * v i| ≤
      (k : ℝ) * (e8m0ToReal a.scale * e8m0ToReal b.scale) *
        (εa * Mb + Ma * εb + εa * εb) := by
    simpa [mxBlockDot_eq_factored] using hdot
  rw [hdecomp]
  calc
    |peLocalError mac acc (mxBlockDot a b) 1 +
        (mxBlockDot a b - ∑ i : Fin k, u i * v i)|
        ≤ |peLocalError mac acc (mxBlockDot a b) 1| +
            |mxBlockDot a b - ∑ i : Fin k, u i * v i| := abs_add_le _ _
    _ ≤ εpe + (k : ℝ) * (e8m0ToReal a.scale * e8m0ToReal b.scale) *
          (εa * Mb + Ma * εb + εa * εb) := add_le_add hpe hdot'
    _ = (k : ℝ) * (e8m0ToReal a.scale * e8m0ToReal b.scale) *
          (εa * Mb + Ma * εb + εa * εb) + εpe := by ring

/-- The single-beat error with the block scale widened to the uniform bounds
`Sa`, `Sb`: this is the exact `peStepErr` used by all downstream theorems. -/
theorem mxfp8_pe_beat_error_uniform {k : Nat} (mac : ℝ → ℝ → ℝ → ℝ)
    (a b : MXBlock k) (u v : Fin k → ℝ) (acc : ℝ)
    (Ma Mb εa εb εpe Sa Sb : ℝ)
    (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb) (hεa : 0 ≤ εa) (hεb : 0 ≤ εb)
    (hεpe : 0 ≤ εpe)
    (hSa : e8m0ToReal a.scale ≤ Sa) (hSb : e8m0ToReal b.scale ≤ Sb)
    (hmac : ∀ acc x w : ℝ, |peLocalError mac acc x w| ≤ εpe)
    (hu : ∀ i : Fin k, |u i| ≤ e8m0ToReal a.scale * Ma)
    (hv : ∀ i : Fin k, |v i| ≤ e8m0ToReal b.scale * Mb)
    (ha : ∀ i : Fin k, |mxElemToReal a i - u i| ≤ e8m0ToReal a.scale * εa)
    (hb : ∀ i : Fin k, |mxElemToReal b i - v i| ≤ e8m0ToReal b.scale * εb) :
    |mac acc (mxBlockDot a b) 1 - (acc + ∑ i : Fin k, u i * v i)| ≤
      peStepErr k Sa Sb Ma Mb εa εb εpe := by
  have h := mxfp8_pe_beat_error mac a b u v acc Ma Mb εa εb εpe
    hMa hMb hεa hεb hεpe hmac hu hv ha hb
  have hscale : e8m0ToReal a.scale * e8m0ToReal b.scale ≤ Sa * Sb := by
    have ha0 : 0 ≤ e8m0ToReal a.scale := le_of_lt (e8m0ToReal_pos a.scale)
    have hb0 : 0 ≤ e8m0ToReal b.scale := le_of_lt (e8m0ToReal_pos b.scale)
    exact mul_le_mul hSa hSb hb0 (le_trans ha0 hSa)
  have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hbr : 0 ≤ εa * Mb + Ma * εb + εa * εb := by
    have h1 : 0 ≤ εa * Mb := mul_nonneg hεa hMb
    have h2 : 0 ≤ Ma * εb := mul_nonneg hMa hεb
    have h3 : 0 ≤ εa * εb := mul_nonneg hεa hεb
    linarith
  have hmono :
      (k : ℝ) * (e8m0ToReal a.scale * e8m0ToReal b.scale) *
          (εa * Mb + Ma * εb + εa * εb) ≤
        (k : ℝ) * (Sa * Sb) * (εa * Mb + Ma * εb + εa * εb) := by
    apply mul_le_mul_of_nonneg_right _ hbr
    exact mul_le_mul_of_nonneg_left hscale hk
  unfold peStepErr
  linarith

/-! ### L2: stall invariance -/

/-- **L2** (`mxfp8_systolic_stall_invariance`) — a stalled beat (`!fire`)
leaves the exact accumulator chain, the approximate accumulator chain, and both
streaming stages unchanged, so it contributes no numerical error at all. -/
theorem mxfp8_systolic_stall_invariance (Ma εa Sa : ℝ) {N k : Nat}
    (mac : ℝ → ℝ → ℝ → ℝ) (W : MXWeights N k)
    (s : MXChainState N) (i : MXAdmissibleInput k Ma εa Sa)
    (hstall : mxFire i = false) :
    (exactSystolic Ma εa Sa W).next s i = s ∧
      (approxSystolic Ma εa Sa mac W).next s i = s ∧
      (exactMXStage Ma εa Sa W).next s i = s ∧
      (approxMXStage Ma εa Sa mac W).next s i = s := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    funext j <;>
    simp [exactSystolic, approxSystolic, exactMXStage, approxMXStage, hstall]

/-! ### L3: single active-beat error -/

/-- **L3** (`mxfp8_systolic_step_error`) — one active beat at one PE combines
the MXFP8 block-scale quantization error of both operands with the local PE
arithmetic error `εpe`, giving the uniform per-PE bound `peStepErr`. -/
theorem mxfp8_systolic_step_error (Ma εa Sa : ℝ) {N k : Nat}
    (mac : ℝ → ℝ → ℝ → ℝ) (W : MXWeights N k)
    (s : MXChainState N) (i : MXAdmissibleInput k Ma εa Sa)
    (Mb εb εpe Sb : ℝ)
    (hMa : 0 ≤ Ma) (hεa : 0 ≤ εa) (_hSa : 0 ≤ Sa)
    (hMb : 0 ≤ Mb) (hεb : 0 ≤ εb) (hεpe : 0 ≤ εpe)
    (hmac : ∀ acc x w : ℝ, |peLocalError mac acc x w| ≤ εpe)
    (hW : MXWeightAdmissible W Mb εb Sb)
    (hfire : mxFire i = true) (j : Fin N) :
    |(approxSystolic Ma εa Sa mac W).next s i j -
        (exactSystolic Ma εa Sa W).next s i j| ≤
      peStepErr k Sa Sb Ma Mb εa εb εpe := by
  simp only [approxSystolic, exactSystolic, hfire, ite_true]
  exact mxfp8_pe_beat_error_uniform mac i.actBlock (W.block j)
    i.actReal (W.real j) (s j) Ma Mb εa εb εpe Sa Sb
    hMa hMb hεa hεb hεpe i.scale_le (hW.scale_le j) hmac
    i.real_bounded (hW.real_bounded j) i.quant_error (hW.quant_error j)

/-! ### T1: arbitrary-cycle accumulated error -/

/-- The per-cycle error contribution of one PE: the local MAC error plus the
MXFP8 quantization mismatch of the block dot product.  It is zero on stalled
beats. -/
def mxBeatError {N k : Nat} {Ma εa Sa : ℝ} (mac : ℝ → ℝ → ℝ → ℝ)
    (W : MXWeights N k) (s : MXChainState N) (i : MXAdmissibleInput k Ma εa Sa) :
    Fin N → ℝ :=
  fun j =>
    if mxFire i then
      peLocalError mac (s j) (mxBlockDot i.actBlock (W.block j)) 1 +
        (mxBlockDot i.actBlock (W.block j) -
          ∑ l : Fin k, i.actReal l * W.real j l)
    else 0

/-- A single beat's per-PE error contribution is bounded by `peStepErr`. -/
theorem mxBeatError_abs_le (Ma εa Sa : ℝ) {N k : Nat}
    (mac : ℝ → ℝ → ℝ → ℝ) (W : MXWeights N k)
    (s : MXChainState N) (i : MXAdmissibleInput k Ma εa Sa)
    (Mb εb εpe Sb : ℝ)
    (hMa : 0 ≤ Ma) (hεa : 0 ≤ εa) (_hSa : 0 ≤ Sa)
    (hMb : 0 ≤ Mb) (hεb : 0 ≤ εb) (hεpe : 0 ≤ εpe)
    (hmac : ∀ acc x w : ℝ, |peLocalError mac acc x w| ≤ εpe)
    (hW : MXWeightAdmissible W Mb εb Sb)
    (hfire : mxFire i = true) (j : Fin N) :
    |mxBeatError mac W s i j| ≤ peStepErr k Sa Sb Ma Mb εa εb εpe := by
  have h := mxfp8_pe_beat_error_uniform mac i.actBlock (W.block j)
    i.actReal (W.real j) (s j) Ma Mb εa εb εpe Sa Sb
    hMa hMb hεa hεb hεpe i.scale_le (hW.scale_le j) hmac
    i.real_bounded (hW.real_bounded j) i.quant_error (hW.quant_error j)
  have hdecomp :
      mxBeatError mac W s i j =
        mac (s j) (mxBlockDot i.actBlock (W.block j)) 1 -
          (s j + ∑ l : Fin k, i.actReal l * W.real j l) := by
    unfold mxBeatError peLocalError
    simp only [hfire, ite_true]
    ring
  rw [hdecomp]
  exact h

/-- Componentwise error recursion: the approximate-minus-exact accumulator
difference after a cycle is the previous difference plus this beat's error
contribution. -/
theorem mx_component_error_succ (Ma εa Sa : ℝ) {N k : Nat}
    (mac : ℝ → ℝ → ℝ → ℝ) (W : MXWeights N k)
    (inp : Nat → MXAdmissibleInput k Ma εa Sa) (t : Nat) (j : Fin N) :
    ((approxSystolic Ma εa Sa mac W).run inp (t + 1)) j -
        ((exactSystolic Ma εa Sa W).run inp (t + 1)) j =
      (((approxSystolic Ma εa Sa mac W).run inp t) j -
          ((exactSystolic Ma εa Sa W).run inp t) j) +
        mxBeatError mac W ((approxSystolic Ma εa Sa mac W).run inp t) (inp t) j := by
  rw [SeqCircuit.run_succ, SeqCircuit.run_succ]
  by_cases h : mxFire (inp t)
  · simp only [approxSystolic, exactSystolic, mxBeatError, h, ite_true]
    unfold peLocalError
    ring
  · simp [approxSystolic, exactSystolic, mxBeatError, h]

/-- Componentwise closed form: the accumulated error of one PE is the sum of
the per-beat error contributions over the first `t` cycles. -/
theorem mx_component_error_eq_sum (Ma εa Sa : ℝ) {N k : Nat}
    (mac : ℝ → ℝ → ℝ → ℝ) (W : MXWeights N k)
    (inp : Nat → MXAdmissibleInput k Ma εa Sa) (t : Nat) (j : Fin N) :
    ((approxSystolic Ma εa Sa mac W).run inp t) j -
        ((exactSystolic Ma εa Sa W).run inp t) j =
      ∑ k' ∈ Finset.range t,
        mxBeatError mac W ((approxSystolic Ma εa Sa mac W).run inp k') (inp k') j := by
  induction t with
  | zero => simp [SeqCircuit.run, approxSystolic, exactSystolic]
  | succ t ih =>
      rw [mx_component_error_succ, ih, Finset.sum_range_succ]

/-- A sum weighted by the firing indicator equals the active-beat count times
the constant. -/
theorem mxActiveCount_spec {k : Nat} {Ma εa Sa : ℝ}
    (inp : Nat → MXAdmissibleInput k Ma εa Sa) (t : Nat) (c : ℝ) :
    (mxActiveCount inp t : ℝ) * c =
      ∑ k' ∈ Finset.range t, (if mxFire (inp k') then c else 0) := by
  unfold mxActiveCount
  rw [Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k' _
  by_cases h : mxFire (inp k') <;> simp [h]

/-- **T1** (`mxfp8_systolic_accum_error`) — after an arbitrary number `t` of
cycles, the `N`-PE MXFP8 approximate systolic accumulator differs from the
exact real-valued systolic accumulator by at most the number of active beats
times the chain-level step error.  Stalls contribute nothing. -/
theorem mxfp8_systolic_accum_error (Ma εa Sa : ℝ) {N k : Nat}
    (mac : ℝ → ℝ → ℝ → ℝ) (W : MXWeights N k)
    (inp : Nat → MXAdmissibleInput k Ma εa Sa) (t : Nat)
    (Mb εb εpe Sb : ℝ)
    (hMa : 0 ≤ Ma) (hεa : 0 ≤ εa) (hSa : 0 ≤ Sa)
    (hMb : 0 ≤ Mb) (hεb : 0 ≤ εb) (hεpe : 0 ≤ εpe)
    (hmac : ∀ acc x w : ℝ, |peLocalError mac acc x w| ≤ εpe)
    (hW : MXWeightAdmissible W Mb εb Sb) :
    |(approxSystolic Ma εa Sa mac W).eval inp t -
        (exactSystolic Ma εa Sa W).eval inp t| ≤
      (mxActiveCount inp t : ℝ) * stepErr N k Sa Sb Ma Mb εa εb εpe := by
  have hcomp : ∀ j : Fin N,
      |((approxSystolic Ma εa Sa mac W).run inp t) j -
          ((exactSystolic Ma εa Sa W).run inp t) j| ≤
        (mxActiveCount inp t : ℝ) * peStepErr k Sa Sb Ma Mb εa εb εpe := by
    intro j
    rw [mx_component_error_eq_sum]
    calc
      |∑ k' ∈ Finset.range t,
          mxBeatError mac W ((approxSystolic Ma εa Sa mac W).run inp k') (inp k') j|
          ≤ ∑ k' ∈ Finset.range t,
              |mxBeatError mac W
                ((approxSystolic Ma εa Sa mac W).run inp k') (inp k') j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k' ∈ Finset.range t,
            (if mxFire (inp k') then peStepErr k Sa Sb Ma Mb εa εb εpe else 0) := by
            apply Finset.sum_le_sum
            intro k' _
            by_cases h : mxFire (inp k')
            · simp only [h, ite_true]
              exact mxBeatError_abs_le Ma εa Sa mac W
                ((approxSystolic Ma εa Sa mac W).run inp k') (inp k')
                Mb εb εpe Sb hMa hεa hSa hMb hεb hεpe hmac hW h j
            · simp [mxBeatError, h]
      _ = (mxActiveCount inp t : ℝ) *
            peStepErr k Sa Sb Ma Mb εa εb εpe := (mxActiveCount_spec inp t _).symm
  unfold SeqCircuit.eval
  change
    |(∑ j : Fin N, ((approxSystolic Ma εa Sa mac W).run inp t) j) -
        (∑ j : Fin N, ((exactSystolic Ma εa Sa W).run inp t) j)| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ j : Fin N,
        (((approxSystolic Ma εa Sa mac W).run inp t) j -
          ((exactSystolic Ma εa Sa W).run inp t) j)|
        ≤ ∑ j : Fin N,
            |((approxSystolic Ma εa Sa mac W).run inp t) j -
              ((exactSystolic Ma εa Sa W).run inp t) j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N,
          (mxActiveCount inp t : ℝ) * peStepErr k Sa Sb Ma Mb εa εb εpe :=
        Finset.sum_le_sum (fun j _ => hcomp j)
    _ = (mxActiveCount inp t : ℝ) * stepErr N k Sa Sb Ma Mb εa εb εpe := by
        simp [stepErr]
        ring

/-! ### T2: contractive leaky `ApproxRefines` -/

/-- The streaming stage error is uniformly bounded by `peStepErr` per PE at
every cycle: firing beats latch a fresh bounded error, stalled beats hold the
previous one. -/
theorem mx_stage_component_error_bound (Ma εa Sa : ℝ) {N k : Nat}
    (mac : ℝ → ℝ → ℝ → ℝ) (W : MXWeights N k)
    (Mb εb εpe Sb : ℝ)
    (hMa : 0 ≤ Ma) (hεa : 0 ≤ εa) (hSa : 0 ≤ Sa) (hSb : 0 ≤ Sb)
    (hMb : 0 ≤ Mb) (hεb : 0 ≤ εb) (hεpe : 0 ≤ εpe)
    (hmac : ∀ acc x w : ℝ, |peLocalError mac acc x w| ≤ εpe)
    (hW : MXWeightAdmissible W Mb εb Sb)
    (inp : Nat → MXAdmissibleInput k Ma εa Sa) (t : Nat) (j : Fin N) :
    |((approxMXStage Ma εa Sa mac W).run inp t) j -
        ((exactMXStage Ma εa Sa W).run inp t) j| ≤
      peStepErr k Sa Sb Ma Mb εa εb εpe := by
  induction t with
  | zero =>
      simpa [SeqCircuit.run, approxMXStage, exactMXStage] using
        peStepErr_nonneg hSa hSb hMa hMb hεa hεb hεpe
  | succ t ih =>
      rw [SeqCircuit.run_succ, SeqCircuit.run_succ]
      by_cases h : mxFire (inp t)
      · simp only [approxMXStage, exactMXStage, h, ite_true]
        have hstep := mxfp8_pe_beat_error_uniform mac (inp t).actBlock
          (W.block j) (inp t).actReal (W.real j) 0 Ma Mb εa εb εpe Sa Sb
          hMa hMb hεa hεb hεpe (inp t).scale_le (hW.scale_le j) hmac
          (inp t).real_bounded (hW.real_bounded j) (inp t).quant_error
          (hW.quant_error j)
        simpa using hstep
      · simpa [approxMXStage, exactMXStage, h] using ih

/-- Chain-level streaming stage error: summed over the `N` PEs it is bounded
by the chain-level `stepErr`. -/
theorem mxfp8_systolic_stage_error (Ma εa Sa : ℝ) {N k : Nat}
    (mac : ℝ → ℝ → ℝ → ℝ) (W : MXWeights N k)
    (inp : Nat → MXAdmissibleInput k Ma εa Sa) (t : Nat)
    (Mb εb εpe Sb : ℝ)
    (hMa : 0 ≤ Ma) (hεa : 0 ≤ εa) (hSa : 0 ≤ Sa) (hSb : 0 ≤ Sb)
    (hMb : 0 ≤ Mb) (hεb : 0 ≤ εb) (hεpe : 0 ≤ εpe)
    (hmac : ∀ acc x w : ℝ, |peLocalError mac acc x w| ≤ εpe)
    (hW : MXWeightAdmissible W Mb εb Sb) :
    |(approxMXStage Ma εa Sa mac W).eval inp t -
        (exactMXStage Ma εa Sa W).eval inp t| ≤
      stepErr N k Sa Sb Ma Mb εa εb εpe := by
  unfold SeqCircuit.eval
  change
    |(∑ j : Fin N, ((approxMXStage Ma εa Sa mac W).run inp t) j) -
        (∑ j : Fin N, ((exactMXStage Ma εa Sa W).run inp t) j)| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ j : Fin N,
        (((approxMXStage Ma εa Sa mac W).run inp t) j -
          ((exactMXStage Ma εa Sa W).run inp t) j)|
        ≤ ∑ j : Fin N,
            |((approxMXStage Ma εa Sa mac W).run inp t) j -
              ((exactMXStage Ma εa Sa W).run inp t) j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, peStepErr k Sa Sb Ma Mb εa εb εpe :=
        Finset.sum_le_sum (fun j _ =>
          mx_stage_component_error_bound Ma εa Sa mac W Mb εb εpe Sb
            hMa hεa hSa hSb hMb hεb hεpe hmac hW inp t j)
    _ = stepErr N k Sa Sb Ma Mb εa εb εpe := by
        simp [stepErr]

/-- The approximate MXFP8 streaming stage refines the exact real-valued
systolic stage with the uniform per-cycle bound `stepErr`. -/
theorem mxfp8_systolic_stage_approxRefines (Ma εa Sa : ℝ) {N k : Nat}
    (mac : ℝ → ℝ → ℝ → ℝ) (W : MXWeights N k)
    (Mb εb εpe Sb : ℝ)
    (hMa : 0 ≤ Ma) (hεa : 0 ≤ εa) (hSa : 0 ≤ Sa) (hSb : 0 ≤ Sb)
    (hMb : 0 ≤ Mb) (hεb : 0 ≤ εb) (hεpe : 0 ≤ εpe)
    (hmac : ∀ acc x w : ℝ, |peLocalError mac acc x w| ≤ εpe)
    (hW : MXWeightAdmissible W Mb εb Sb) :
    ApproxRefines (fun x : ℝ => x) (fun x : ℝ => x)
      (stepErr N k Sa Sb Ma Mb εa εb εpe)
      (approxMXStage Ma εa Sa mac W) (exactMXStage Ma εa Sa W) := by
  intro inp t
  exact mxfp8_systolic_stage_error Ma εa Sa mac W inp t Mb εb εpe Sb
    hMa hεa hSa hSb hMb hεb hεpe hmac hW

/-- **T2** (`mxfp8_systolic_leaky_approxRefines`) — compositional end-to-end
`ApproxRefines` theorem.

The MXFP8 systolic stage is wired into a contractive leaky feedback loop
`s_{t+1} = α s_t + x_t` with `0 ≤ α < 1`.  Composing the stage refinement with
the contraction rule `approxRefines_feedback_contraction` turns the per-cycle
bound `stepErr` into the uniform, unbounded-horizon (`∀ t`) bound
`stepErr / (1 - α)`. -/
theorem mxfp8_systolic_leaky_approxRefines (Ma εa Sa : ℝ) {N k : Nat}
    (mac : ℝ → ℝ → ℝ → ℝ) (W : MXWeights N k)
    (Mb εb εpe Sb α : ℝ)
    (hMa : 0 ≤ Ma) (hεa : 0 ≤ εa) (hSa : 0 ≤ Sa) (hSb : 0 ≤ Sb)
    (hMb : 0 ≤ Mb) (hεb : 0 ≤ εb) (hεpe : 0 ≤ εpe)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hmac : ∀ acc x w : ℝ, |peLocalError mac acc x w| ≤ εpe)
    (hW : MXWeightAdmissible W Mb εb Sb) :
    ApproxRefines (fun x : ℝ => x) (fun x : ℝ => x)
      (stepErr N k Sa Sb Ma Mb εa εb εpe / (1 - α))
      ((approxMXStage Ma εa Sa mac W).seq (leakyFeedbackCircuit α 0))
      ((exactMXStage Ma εa Sa W).seq (leakyFeedbackCircuit α 0)) := by
  intro inp t
  exact approxRefines_feedback_contraction
    (approxMXStage Ma εa Sa mac W) (exactMXStage Ma εa Sa W) α
    (stepErr N k Sa Sb Ma Mb εa εb εpe) hα0 hα1
    (stepErr_nonneg hSa hSb hMa hMb hεa hεb hεpe)
    (by
      intro inp' t'
      exact mxfp8_systolic_stage_error Ma εa Sa mac W inp' t' Mb εb εpe Sb
        hMa hεa hSa hSb hMb hεb hεpe hmac hW)
    inp t

/-! ### T3: outlier impact through the shared E8M0 scale -/

/-- **T3** (`mxfp8_systolic_outlier_impact`) — an outlier that forces the
shared E8M0 weight exponent from `s_before` to `s_after` rescales the whole
accumulated systolic error bound by
`outlierScaleFactor s_before s_after = e8m0ToReal s_after / e8m0ToReal s_before`,
and (via `mx_outlier_scale_coupling`) rescales every element's quantization
step by the same factor. -/
theorem mxfp8_systolic_outlier_impact (N k : Nat) (Sa : ℝ)
    (s_before s_after : BitVec 8) (Ma Mb εa εb εpe : ℝ) (e : Nat) :
    stepErr N k Sa (e8m0ToReal s_after) Ma Mb εa εb εpe =
        stepErr N k Sa
          (outlierScaleFactor s_before s_after * e8m0ToReal s_before)
          Ma Mb εa εb εpe ∧
      mxStep s_after e = outlierScaleFactor s_before s_after * mxStep s_before e := by
  constructor
  · unfold stepErr peStepErr outlierScaleFactor
    have h : e8m0ToReal s_after / e8m0ToReal s_before * e8m0ToReal s_before =
        e8m0ToReal s_after :=
      div_mul_cancel₀ (e8m0ToReal s_after)
        (ne_of_gt (e8m0ToReal_pos s_before))
    rw [h]
  · unfold outlierScaleFactor
    exact mx_outlier_scale_coupling s_before s_after e

/-- Monotonicity form of the outlier impact: if the outlier only increases the
shared exponent (`s_before.toNat ≤ s_after.toNat`), then the whole accumulated
error bound can only grow. -/
theorem mxfp8_systolic_outlier_impact_mono (N k : Nat) (Sa : ℝ)
    (s_before s_after : BitVec 8) (Ma Mb εa εb εpe : ℝ)
    (hSa : 0 ≤ Sa) (hMa : 0 ≤ Ma) (hMb : 0 ≤ Mb)
    (hεa : 0 ≤ εa) (hεb : 0 ≤ εb)
    (hst : s_before.toNat ≤ s_after.toNat) :
    stepErr N k Sa (e8m0ToReal s_before) Ma Mb εa εb εpe ≤
      stepErr N k Sa (e8m0ToReal s_after) Ma Mb εa εb εpe := by
  have hs : e8m0ToReal s_before ≤ e8m0ToReal s_after := by
    unfold e8m0ToReal
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  unfold stepErr peStepErr
  have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hbr : 0 ≤ εa * Mb + Ma * εb + εa * εb := by
    have h1 : 0 ≤ εa * Mb := mul_nonneg hεa hMb
    have h2 : 0 ≤ Ma * εb := mul_nonneg hMa hεb
    have h3 : 0 ≤ εa * εb := mul_nonneg hεa hεb
    linarith
  have hSB : Sa * e8m0ToReal s_before ≤ Sa * e8m0ToReal s_after :=
    mul_le_mul_of_nonneg_left hs hSa
  have hkSB : (k : ℝ) * (Sa * e8m0ToReal s_before) ≤
      (k : ℝ) * (Sa * e8m0ToReal s_after) :=
    mul_le_mul_of_nonneg_left hSB hk
  have hmain := mul_le_mul_of_nonneg_right hkSB hbr
  have hN : (0 : ℝ) ≤ (N : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hmain hN]

end

end SilicaMine.Approx

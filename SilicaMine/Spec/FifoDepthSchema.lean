import SilicaMine.Spec.RtlSyncFifo

/-!
# The `2^k` schema boundary for the generated `sync_fifo`

Hand schema of the **netlist-styled** transition that the per-depth emitter
writes (`SilicaMine/Spec/Gen/FifoD{2,3,4}.lean`), and the one transcription
lemma of task `fifo-depth-harness`: at a power-of-two depth the `BitVec`
pointer comparison wrap, the `BitVec` counter `+1`/`-1` and the `%`-indexed
memory agree with the `Nat` model `Spec/RtlSyncFifo`.

* the pointers are `BitVec (ptrW (fifoDepth N))` and advance by
  `(p == DEPTH-1) ? 0 : p+1` (the comparison wrap, exactly as elaborated);
* the counter is `BitVec (cntW (fifoDepth N))` with the `$add`/`$sub` update;
* the memory write is `Function.update` at `tail.toNat % DEPTH`;
* `sToRtl` decodes the three control words by `BitVec.toNat` and keeps `mem`.

`fifoSchema_step_pow2` proves `sToRtl (sStep s i) = rtlFifoStep N (sToRtl s) i`
for `1 ≤ k` and `fifoDepth N = 2^k`, with **no invariant**.  The hypothesis is
kept as `fifoDepth N = 2^k` rather than rewritten through the `BitVec` type:
the proof carries the `Nat` facts `2 ^ ptrW (fifoDepth N) = 2^k` and
`fifoDepth N - 1 = 2^k - 1`, which is the only form that typechecks.

`fifoSchema_step_fails_d3` is the negative half: at `DEPTH = 3` the state
`head = tail = 3, count = 0` makes the 2-bit pointer compute `3 + 1 = 0` while
`rtlFifoWrap 2 3 = 4`.  So the inv-free equality is false off `2^k`, and
`rtlFifoInv` is the RTL's own defined domain, not a proof convenience.

Non-claims: this is a lemma about a hand schema (a transcription), not about a
netlist and not `rfl`; no statement here quantifies over the generated model at
an arbitrary `DEPTH`.  `ptrW`/`cntW` are the RTL's `$clog2` parameters, not
Yosys semantics.
-/

set_option autoImplicit false

namespace SilicaMine.Spec

open SilicaMine.Protocol

/-- RTL `PTR_W = max 1 ($clog2 DEPTH)`. -/
def ptrW (D : Nat) : Nat := max 1 (Nat.clog 2 D)

/-- RTL `COUNT_W = $clog2 (DEPTH + 1)`. -/
def cntW (D : Nat) : Nat := Nat.clog 2 (D + 1)

/-- Generated-model-styled state at Lean `N` (`DEPTH = N + 1`) and data width `W`:
`BitVec` pointers and counter, and the `Fin (fifoDepth N)`-indexed memory. -/
structure SState (N W : Nat) where
  /-- `head_q`. -/
  head : BitVec (ptrW (fifoDepth N))
  /-- `tail_q`. -/
  tail : BitVec (ptrW (fifoDepth N))
  /-- `count_q`. -/
  count : BitVec (cntW (fifoDepth N))
  /-- `mem[0:DEPTH-1]`. -/
  mem : Fin (fifoDepth N) → BitVec W

/-- The netlist pointer update `(p == DEPTH-1) ? 0 : p + 1` at `PTR_W` bits. -/
def ptrNext {N : Nat} (p : BitVec (ptrW (fifoDepth N))) : BitVec (ptrW (fifoDepth N)) :=
  if p = BitVec.ofNat (ptrW (fifoDepth N)) (fifoDepth N - 1) then 0 else p + 1

/-- `push = in_valid & in_ready`, with `in_ready = (count_q < DEPTH)`. -/
def sPush {N W : Nat} (s : SState N W) (i : FifoInput (BitVec W)) : Bool :=
  i.inValid && decide (s.count.toNat < fifoDepth N)

/-- `pop = out_ready & out_valid`, with `out_valid = (count_q != 0)`. -/
def sPop {N W : Nat} (s : SState N W) (i : FifoInput (BitVec W)) : Bool :=
  i.outReady && decide (0 < s.count.toNat)

/-- The netlist-styled clock-edge transition: the comparison-wrap pointers, the
`BitVec` counter update and the `Function.update` memory write at
`tail.toNat % DEPTH`. -/
def sStep {N W : Nat} (s : SState N W) (i : FifoInput (BitVec W)) : SState N W :=
  let push := sPush s i
  let pop := sPop s i
  { head := if pop then ptrNext s.head else s.head
    tail := if push then ptrNext s.tail else s.tail
    count := if push && !pop then s.count + 1
             else if pop && !push then s.count - 1
             else s.count
    mem := if push then
        Function.update s.mem ⟨s.tail.toNat % fifoDepth N,
          Nat.mod_lt _ (fifoDepth_pos N)⟩ i.inData
      else s.mem }

/-- Decode the schema into the hand model: the three control words by
`BitVec.toNat`, the memory unchanged. -/
def sToRtl {N W : Nat} (s : SState N W) : RtlFifoState (BitVec W) N where
  head := s.head.toNat
  tail := s.tail.toNat
  count := s.count.toNat
  mem := s.mem

/-! ## Width facts -/

/-- `$clog2` of a positive power of two. -/
theorem clog_two_pow (k : Nat) : Nat.clog 2 (2 ^ k) = k :=
  Nat.clog_pow 2 k (by decide)

/-- At `fifoDepth N = 2^k` the pointer width is exactly `k`. -/
theorem ptrW_eq_of_pow2 {N k : Nat} (hk : 1 ≤ k) (hD : fifoDepth N = 2 ^ k) :
    ptrW (fifoDepth N) = k := by
  have hlog : Nat.clog 2 (fifoDepth N) = k := by
    rw [hD, clog_two_pow]
  simp [ptrW, hlog, hk]

/-- The occupancy counter is at least one bit wide. -/
theorem cntW_pos (N : Nat) : 0 < cntW (fifoDepth N) := by
  have hle : fifoDepth N + 1 ≤ 2 ^ Nat.clog 2 (fifoDepth N + 1) :=
    Nat.le_pow_clog (by decide) _
  have h2 : 2 ≤ fifoDepth N + 1 := by simp [fifoDepth]
  have hpos : 0 < Nat.clog 2 (fifoDepth N + 1) := by
    by_contra h
    have h0 : Nat.clog 2 (fifoDepth N + 1) = 0 := by omega
    rw [h0] at hle
    simp at hle
    omega
  simpa [cntW] using hpos

/-- The literal `1` of `BitVec w` is `1` in `Nat` when `w > 0`. -/
theorem toNat_one_of_pos {w : Nat} (hw : 0 < w) : BitVec.toNat (1 : BitVec w) = 1 := by
  simpa using BitVec.toNat_one (w := w) hw

/-! ## L1: the pointer comparison wrap at `2^k` -/

/-- At `fifoDepth N = 2^k` the `BitVec` comparison wrap is the hand model's
`rtlFifoWrap`, on `Nat`.  The width stays `ptrW (fifoDepth N)`: the power-of-two
equation is carried as the `Nat` facts `2 ^ ptrW (fifoDepth N) = fifoDepth N`
and `fifoDepth N - 1 = 2^k - 1`, never rewritten through the `BitVec` type. -/
theorem ptrWrap_toNat {N k : Nat} (p : BitVec (ptrW (fifoDepth N)))
    (hk : 1 ≤ k) (hD : fifoDepth N = 2 ^ k) :
    (ptrNext p).toNat = rtlFifoWrap N p.toNat := by
  have hW : ptrW (fifoDepth N) = k := ptrW_eq_of_pow2 hk hD
  have hpow : 2 ^ ptrW (fifoDepth N) = fifoDepth N := by
    rw [hW]
    exact hD.symm
  have hpos : 0 < fifoDepth N := fifoDepth_pos N
  have hof : (BitVec.ofNat (ptrW (fifoDepth N)) (fifoDepth N - 1)).toNat =
      fifoDepth N - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    omega
  have hchar : p = BitVec.ofNat (ptrW (fifoDepth N)) (fifoDepth N - 1) ↔
      p.toNat = fifoDepth N - 1 := by
    rw [BitVec.toNat_eq, hof]
  unfold ptrNext rtlFifoWrap
  by_cases h : p.toNat = fifoDepth N - 1
  · rw [ite_eq_left (hchar.mpr h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun hc => h (hchar.mp hc)), ite_eq_right h]
    rw [BitVec.toNat_add, toNat_one_of_pos (by omega), Nat.mod_eq_of_lt]
    have hp : p.toNat < 2 ^ ptrW (fifoDepth N) := p.isLt
    omega

/-! ## L2/L3: the counter update on `Nat` -/

/-- A `$add` `+1` at `COUNT_W` does not wrap while `count < DEPTH`. -/
theorem count_add_toNat {N : Nat} (c : BitVec (cntW (fifoDepth N)))
    (h : c.toNat < fifoDepth N) : (c + 1).toNat = c.toNat + 1 := by
  have hw : 0 < cntW (fifoDepth N) := cntW_pos N
  rw [BitVec.toNat_add, toNat_one_of_pos hw, Nat.mod_eq_of_lt]
  have hc : c.toNat < 2 ^ cntW (fifoDepth N) := c.isLt
  have hD : fifoDepth N < 2 ^ cntW (fifoDepth N) := by
    simpa [cntW] using rtlFifo_countW_spec (fifoDepth N)
  omega

/-- A `$sub` `-1` at `COUNT_W` agrees with `Nat` subtraction when non-empty. -/
theorem count_sub_toNat {N : Nat} (c : BitVec (cntW (fifoDepth N)))
    (h : 0 < c.toNat) : (c - 1).toNat = c.toNat - 1 := by
  have hw : 0 < cntW (fifoDepth N) := cntW_pos N
  have h1 : BitVec.toNat (1 : BitVec (cntW (fifoDepth N))) = 1 := toNat_one_of_pos hw
  rw [BitVec.toNat_sub_of_le (x := c) (y := (1 : BitVec (cntW (fifoDepth N)))) ?_]
  · rw [h1]
  · show BitVec.toNat (1 : BitVec (cntW (fifoDepth N))) ≤ c.toNat
    rw [h1]
    omega

/-! ## Field lemmas at `2^k` -/

/-- The pointer field: the `BitVec` wrap and the `Nat` wrap agree, conditional
on the same `push`/`pop` bit. -/
theorem ptr_ite_toNat {N k : Nat} (hk : 1 ≤ k) (hD : fifoDepth N = 2 ^ k)
    (p : BitVec (ptrW (fifoDepth N))) (b : Bool) :
    (if b then ptrNext p else p).toNat =
      (if b then rtlFifoWrap N p.toNat else p.toNat) := by
  cases b <;> simp [ptrWrap_toNat (N := N) (k := k) p hk hD]

/-- The counter field: the `push && !pop` / `pop && !push` `BitVec` update and
the `Nat` update agree, given the two guard facts. -/
theorem count_ite_toNat {N : Nat}
    (c : BitVec (cntW (fifoDepth N))) (push pop : Bool)
    (hpush : push = true → c.toNat < fifoDepth N)
    (hpop : pop = true → 0 < c.toNat) :
    (if push && !pop then c + 1 else if pop && !push then c - 1 else c).toNat =
      (if push then (if pop then c.toNat else c.toNat + 1)
       else (if pop then c.toNat - 1 else c.toNat)) := by
  cases push <;> cases pop
  · simp
  · simp only [Bool.false_and, Bool.not_true, Bool.true_and, ite_true]
    exact count_sub_toNat (N := N) c (hpop rfl)
  · simp only [Bool.true_and, Bool.not_false, Bool.false_and, ite_true]
    exact count_add_toNat (N := N) c (hpush rfl)
  · simp

/-! ## T1: the `2^k` transcription equality -/

/-- **The `2^k` schema theorem.**  For every `k ≥ 1`, every `N` with
`fifoDepth N = 2^k`, every state and every input, the netlist-styled schema
decodes to the hand model's transition, with **no invariant**.  This is the
regime where the pointer space is total (`DEPTH = 2^PTR_W`) and the read
`$pmux` one-hot decode covers every representable pointer. -/
theorem fifoSchema_step_pow2 {N W k : Nat} (hk : 1 ≤ k) (hD : fifoDepth N = 2 ^ k)
    (s : SState N W) (i : FifoInput (BitVec W)) :
    sToRtl (sStep s i) = rtlFifoStep N (sToRtl s) i := by
  obtain ⟨h, t, c, m⟩ := s
  obtain ⟨iv, id, ory⟩ := i
  have hpush : sPush ⟨h, t, c, m⟩ ⟨iv, id, ory⟩ = true → c.toNat < fifoDepth N := by
    intro hp
    have hp' : iv && decide (c.toNat < fifoDepth N) = true := hp
    exact of_decide_eq_true ((Bool.and_eq_true ..).mp hp').2
  have hpop : sPop ⟨h, t, c, m⟩ ⟨iv, id, ory⟩ = true → 0 < c.toNat := by
    intro hq
    have hq' : ory && decide (0 < c.toNat) = true := hq
    exact of_decide_eq_true ((Bool.and_eq_true ..).mp hq').2
  simp only [sStep, sToRtl, rtlFifoStep, RtlFifoState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ptr_ite_toNat (N := N) (k := k) hk hD h (sPop ⟨h, t, c, m⟩ ⟨iv, id, ory⟩)
  · exact ptr_ite_toNat (N := N) (k := k) hk hD t (sPush ⟨h, t, c, m⟩ ⟨iv, id, ory⟩)
  · exact count_ite_toNat (N := N) c
      (sPush ⟨h, t, c, m⟩ ⟨iv, id, ory⟩) (sPop ⟨h, t, c, m⟩ ⟨iv, id, ory⟩)
      hpush hpop
  · rfl

/-! ## T2: the `DEPTH = 3` failure witness -/

/-- The out-of-range `DEPTH = 3` state: `head = tail = 3` (`PTR_W = 2`), empty. -/
def d3Witness : SState 2 1 where
  head := 3
  tail := 3
  count := 0
  mem := fun _ => 0

/-- The push-only input of the witness. -/
def d3Input : FifoInput (BitVec 1) := ⟨true, 0, false⟩

/-- **The negative half.**  At `DEPTH = 3` the inv-free equality is false: the
2-bit pointer compares `3 = PTR_W'(DEPTH-1) = 2` is false, so it computes
`3 + 1 = 0` at two bits, while `rtlFifoWrap 2 3 = 4`.  Hence `rtlFifoInv` is
the RTL's domain, not a proof convenience. -/
theorem fifoSchema_step_fails_d3 :
    sToRtl (sStep d3Witness d3Input) ≠ rtlFifoStep 2 (sToRtl d3Witness) d3Input := by
  intro h
  have htail : (sToRtl (sStep d3Witness d3Input)).tail =
      (rtlFifoStep 2 (sToRtl d3Witness) d3Input).tail :=
    congrArg RtlFifoState.tail h
  revert htail
  decide

end SilicaMine.Spec

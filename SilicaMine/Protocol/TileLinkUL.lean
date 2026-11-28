import SilicaMine.Core.Circuit
import SilicaMine.Protocol.ValidReady

/-!
# TileLink-UL (Uncached Lightweight) Protocol Model and Register-File Slave

This module models the TileLink Uncached Lightweight (TL-UL) Channel A
(`Get`, `PutFullData`, `PutPartialData`) and Channel D (`AccessAck`,
`AccessAckData`) messages, and a parameterized register-file slave
(`tlulSlaveCircuit`) as a `SilicaMine.Core.SeqCircuit`.

Channel A carries `opcode`, `size`, `source`, `address`, `mask` and `data`.
Channel D carries `opcode`, `size`, `source`, `data` and `denied`.  The slave
accepts at most one outstanding request: it deasserts `a_ready` while a D
response is pending, and holds the D response stable until it is accepted.

Every correctness property is proven for arbitrary address, data and source ID
widths `AddrW`, `DataW`, `SourceW` and for all cycles `t`.

The reference SystemVerilog implementation is `rtl/tilelink_ul_slave.sv`; the
signal/state/transition correspondence is documented in its header.
-/

namespace SilicaMine.Protocol

open SilicaMine.Core

/-! ## Opcode encodings -/

/-- Channel A `PutFullData` opcode. -/
def tlPutFullData : BitVec 3 := 0x0#3

/-- Channel A `PutPartialData` opcode. -/
def tlPutPartialData : BitVec 3 := 0x1#3

/-- Channel A `Get` opcode. -/
def tlGet : BitVec 3 := 0x4#3

/-- Channel D `AccessAck` opcode. -/
def tlAccessAck : BitVec 3 := 0x0#3

/-- Channel D `AccessAckData` opcode. -/
def tlAccessAckData : BitVec 3 := 0x1#3

@[simp] theorem tlPutFullData_ne_get : tlPutFullData ≠ tlGet := by decide

@[simp] theorem tlPutPartialData_ne_get : tlPutPartialData ≠ tlGet := by decide

@[simp] theorem tlAccessAck_ne_accessAckData : tlAccessAck ≠ tlAccessAckData := by decide

/-! ## Channel and port structures -/

/-- TileLink-UL Channel A request. -/
structure TLChannelA (AddrW DataW SourceW : Nat) where
  opcode : BitVec 3
  size : BitVec 3
  source : BitVec SourceW
  address : BitVec AddrW
  mask : BitVec DataW
  data : BitVec DataW
  valid : Bool
  deriving Repr, DecidableEq

/-- TileLink-UL Channel D response. -/
structure TLChannelD (AddrW DataW SourceW : Nat) where
  opcode : BitVec 3
  size : BitVec 3
  source : BitVec SourceW
  data : BitVec DataW
  denied : Bool
  valid : Bool
  deriving Repr, DecidableEq

/-- Sampled input ports of the slave: Channel A plus `d_ready`. -/
structure TLSlaveInput (AddrW DataW SourceW : Nat) where
  a : TLChannelA AddrW DataW SourceW
  dready : Bool
  deriving Repr, DecidableEq

/-- Driven output ports of the slave: `a_ready` plus Channel D. -/
structure TLSlaveOutput (AddrW DataW SourceW : Nat) where
  aready : Bool
  d : TLChannelD AddrW DataW SourceW
  deriving Repr, DecidableEq

/-- Register-file state of the TL-UL slave.

`mem` is the register file.  `dvalid` is the two-phase response register of
Channel D; `dopcode`, `dsize`, `dsource`, `ddata` and `ddenied` hold the
response payload while `dvalid` is high. -/
structure TLSlaveState (AddrW DataW SourceW : Nat) where
  mem : BitVec AddrW → BitVec DataW
  dvalid : Bool
  dopcode : BitVec 3
  dsize : BitVec 3
  dsource : BitVec SourceW
  ddata : BitVec DataW
  ddenied : Bool

namespace TLSlaveState

variable {AddrW DataW SourceW : Nat}

/-- Reset state: empty register file, no pending Channel D response. -/
def init : TLSlaveState AddrW DataW SourceW :=
  { mem := fun _ => 0
    dvalid := false
    dopcode := tlAccessAck
    dsize := 0
    dsource := 0
    ddata := 0
    ddenied := false }

/-- Channel A ready: accept a request only when no D response is outstanding
(single outstanding transaction). -/
def aready (s : TLSlaveState AddrW DataW SourceW) : Bool := !s.dvalid

/-- Combinational output function. -/
def out (s : TLSlaveState AddrW DataW SourceW) : TLSlaveOutput AddrW DataW SourceW :=
  { aready := s.aready
    d := { opcode := s.dopcode
           size := s.dsize
           source := s.dsource
           data := s.ddata
           denied := s.ddenied
           valid := s.dvalid } }

/-- A Channel A request is accepted this cycle. -/
def aAccept (s : TLSlaveState AddrW DataW SourceW)
    (inp : TLSlaveInput AddrW DataW SourceW) : Bool :=
  fire inp.a.valid s.aready

/-- Structural invariant: a pending D response carries a response opcode and is
never marked as denied (this register-file slave always denies nothing). -/
def inv (s : TLSlaveState AddrW DataW SourceW) : Prop :=
  (s.dvalid = true → (s.dopcode = tlAccessAck ∨ s.dopcode = tlAccessAckData)) ∧
    (s.dvalid = true → s.ddenied = false)

end TLSlaveState

open TLSlaveState

/-! ## Register-file write -/

/-- Bit-masked register-file write: at address `a`, overwrite the bits selected
by `mask` with `d` and preserve the remaining bits. -/
def writeMemMasked {AddrW DataW : Nat} (m : BitVec AddrW → BitVec DataW)
    (a : BitVec AddrW) (d mask : BitVec DataW) : BitVec AddrW → BitVec DataW :=
  fun x => if x = a then (m x &&& ~~~mask) ||| (d &&& mask) else m x

@[simp]
theorem writeMemMasked_same {AddrW DataW : Nat} (m : BitVec AddrW → BitVec DataW)
    (a : BitVec AddrW) (d mask : BitVec DataW) :
    writeMemMasked m a d mask a = (m a &&& ~~~mask) ||| (d &&& mask) := by
  simp [writeMemMasked]

@[simp]
theorem writeMemMasked_other {AddrW DataW : Nat} (m : BitVec AddrW → BitVec DataW)
    (a x : BitVec AddrW) (d mask : BitVec DataW) (h : x ≠ a) :
    writeMemMasked m a d mask x = m x := by
  simp [writeMemMasked, h]

/-- A full-mask write stores `d` verbatim. -/
theorem writeMemMasked_allOnes {AddrW DataW : Nat} (m : BitVec AddrW → BitVec DataW)
    (a : BitVec AddrW) (d : BitVec DataW) :
    writeMemMasked m a d (BitVec.allOnes DataW) a = d := by
  rw [writeMemMasked_same, BitVec.not_allOnes, BitVec.and_zero, BitVec.zero_or,
    BitVec.and_allOnes]

/-! ## Next-state helper functions

Each helper is a direct transcription of a register update in
`rtl/tilelink_ul_slave.sv`.  `PutFullData` forces an all-ones mask, while
`PutPartialData` uses the mask carried on Channel A. -/

/-- Mask used by a committing write: all ones for `PutFullData`, otherwise the
Channel A mask. -/
def writeMask {AddrW DataW SourceW : Nat}
    (inp : TLSlaveInput AddrW DataW SourceW) : BitVec DataW :=
  if inp.a.opcode = tlPutFullData then BitVec.allOnes DataW else inp.a.mask

namespace TLSlaveState

variable {AddrW DataW SourceW : Nat}

/-- Next value of the register file: reads do not modify it. -/
def memNext (s : TLSlaveState AddrW DataW SourceW)
    (inp : TLSlaveInput AddrW DataW SourceW) : BitVec AddrW → BitVec DataW :=
  if s.aAccept inp = true then
    if inp.a.opcode = tlGet then s.mem
    else writeMemMasked s.mem inp.a.address inp.a.data (writeMask inp)
  else s.mem

/-- Next value of the D-valid register. -/
def dvalidNext (s : TLSlaveState AddrW DataW SourceW)
    (inp : TLSlaveInput AddrW DataW SourceW) : Bool :=
  s.aAccept inp || (s.dvalid && !inp.dready)

/-- Next value of the D-opcode register. -/
def dopcodeNext (s : TLSlaveState AddrW DataW SourceW)
    (inp : TLSlaveInput AddrW DataW SourceW) : BitVec 3 :=
  if s.aAccept inp = true then
    (if inp.a.opcode = tlGet then tlAccessAckData else tlAccessAck)
  else s.dopcode

/-- Next value of the D-size register. -/
def dsizeNext (s : TLSlaveState AddrW DataW SourceW)
    (inp : TLSlaveInput AddrW DataW SourceW) : BitVec 3 :=
  if s.aAccept inp = true then inp.a.size else s.dsize

/-- Next value of the D-source register. -/
def dsourceNext (s : TLSlaveState AddrW DataW SourceW)
    (inp : TLSlaveInput AddrW DataW SourceW) : BitVec SourceW :=
  if s.aAccept inp = true then inp.a.source else s.dsource

/-- Next value of the D-data register. -/
def ddataNext (s : TLSlaveState AddrW DataW SourceW)
    (inp : TLSlaveInput AddrW DataW SourceW) : BitVec DataW :=
  if s.aAccept inp = true then
    (if inp.a.opcode = tlGet then s.mem inp.a.address else s.ddata)
  else s.ddata

/-- Next value of the D-denied register. -/
def ddeniedNext (s : TLSlaveState AddrW DataW SourceW)
    (inp : TLSlaveInput AddrW DataW SourceW) : Bool :=
  if s.aAccept inp = true then false else s.ddenied

end TLSlaveState

/-- Next-state transition of the TL-UL slave. -/
def tlulStep {AddrW DataW SourceW : Nat} (s : TLSlaveState AddrW DataW SourceW)
    (inp : TLSlaveInput AddrW DataW SourceW) : TLSlaveState AddrW DataW SourceW :=
  { mem := s.memNext inp
    dvalid := s.dvalidNext inp
    dopcode := s.dopcodeNext inp
    dsize := s.dsizeNext inp
    dsource := s.dsourceNext inp
    ddata := s.ddataNext inp
    ddenied := s.ddeniedNext inp }

/-- The TL-UL register-file slave packaged as a `SeqCircuit`. -/
def tlulSlaveCircuit (AddrW DataW SourceW : Nat) :
    SeqCircuit (TLSlaveState AddrW DataW SourceW) (TLSlaveInput AddrW DataW SourceW)
      (TLSlaveOutput AddrW DataW SourceW) where
  init := TLSlaveState.init
  next := fun s inp => tlulStep s inp
  out := TLSlaveState.out

/-! ## Step lemmas for an accepted request -/

/-- An accepted request raises D on the next cycle and preserves `source` and
`size`. -/
theorem tlulStep_commit {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW)
    (hacc : s.aAccept inp = true) :
    (tlulStep s inp).dvalid = true ∧ (tlulStep s inp).dsize = inp.a.size ∧
      (tlulStep s inp).dsource = inp.a.source := by
  refine ⟨?_, ?_, ?_⟩
  · simp [tlulStep, TLSlaveState.dvalidNext, hacc]
  · simp [tlulStep, TLSlaveState.dsizeNext, hacc]
  · simp [tlulStep, TLSlaveState.dsourceNext, hacc]

/-- An accepted `Get` answers with `AccessAckData` carrying the addressed word. -/
theorem tlulStep_commit_get {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW)
    (hacc : s.aAccept inp = true) (hget : inp.a.opcode = tlGet) :
    (tlulStep s inp).dopcode = tlAccessAckData ∧
      (tlulStep s inp).ddata = s.mem inp.a.address := by
  constructor
  · simp [tlulStep, TLSlaveState.dopcodeNext, hacc, hget]
  · simp [tlulStep, TLSlaveState.ddataNext, hacc, hget]

/-- An accepted `PutFullData` or `PutPartialData` answers with `AccessAck`. -/
theorem tlulStep_commit_put {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW)
    (hacc : s.aAccept inp = true)
    (hput : inp.a.opcode = tlPutFullData ∨ inp.a.opcode = tlPutPartialData) :
    (tlulStep s inp).dopcode = tlAccessAck := by
  obtain h | h := hput
  · have hng : ¬ (inp.a.opcode = tlGet) := by rw [h]; decide
    simp [tlulStep, TLSlaveState.dopcodeNext, hacc, hng]
  · have hng : ¬ (inp.a.opcode = tlGet) := by rw [h]; decide
    simp [tlulStep, TLSlaveState.dopcodeNext, hacc, hng]

/-- An accepted write updates the register file with the selected mask. -/
theorem tlulStep_commit_put_mem {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW)
    (hacc : s.aAccept inp = true)
    (hput : inp.a.opcode = tlPutFullData ∨ inp.a.opcode = tlPutPartialData) :
    (tlulStep s inp).mem =
      writeMemMasked s.mem inp.a.address inp.a.data (writeMask inp) := by
  obtain h | h := hput
  · have hng : ¬ (inp.a.opcode = tlGet) := by rw [h]; decide
    simp [tlulStep, TLSlaveState.memNext, hacc, hng]
  · have hng : ¬ (inp.a.opcode = tlGet) := by rw [h]; decide
    simp [tlulStep, TLSlaveState.memNext, hacc, hng]

/-- An accepted `Get` leaves the register file unchanged. -/
theorem tlulStep_commit_get_mem {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW)
    (hacc : s.aAccept inp = true) (hget : inp.a.opcode = tlGet) :
    (tlulStep s inp).mem = s.mem := by
  simp [tlulStep, TLSlaveState.memNext, hacc, hget]

/-! ## D-channel backpressure stability -/

/-- State-level D stability: when D is valid and not ready, the whole D payload
is preserved. -/
theorem tlulStep_d_stable {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW)
    (hval : s.dvalid = true) (hnr : inp.dready = false) :
    (tlulStep s inp).dvalid = true ∧ (tlulStep s inp).dopcode = s.dopcode ∧
      (tlulStep s inp).dsize = s.dsize ∧ (tlulStep s inp).dsource = s.dsource ∧
      (tlulStep s inp).ddata = s.ddata ∧ (tlulStep s inp).ddenied = s.ddenied := by
  have har : s.aready = false := by simp [TLSlaveState.aready, hval]
  have hacc : s.aAccept inp = false := by simp [TLSlaveState.aAccept, fire, har]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tlulStep, TLSlaveState.dvalidNext, hacc, hval, hnr]
  · simp [tlulStep, TLSlaveState.dopcodeNext, hacc]
  · simp [tlulStep, TLSlaveState.dsizeNext, hacc]
  · simp [tlulStep, TLSlaveState.dsourceNext, hacc]
  · simp [tlulStep, TLSlaveState.ddataNext, hacc]
  · simp [tlulStep, TLSlaveState.ddeniedNext, hacc]

/-- TL-UL compliance: Channel D `valid` and its full payload are stable under
backpressure. -/
theorem tlul_slave_d_stable (AddrW DataW SourceW : Nat)
    (inp : Nat → TLSlaveInput AddrW DataW SourceW) :
    StableUnderBackpressure
      (fun t => ((tlulSlaveCircuit AddrW DataW SourceW).eval inp t).d.valid)
      (fun t => (inp t).dready)
      (fun t => some ((tlulSlaveCircuit AddrW DataW SourceW).eval inp t).d) := by
  intro t hval hnr
  have hval' : ((tlulSlaveCircuit AddrW DataW SourceW).run inp t).dvalid = true := by
    simpa [SeqCircuit.eval, tlulSlaveCircuit, TLSlaveState.out] using hval
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    tlulStep_d_stable ((tlulSlaveCircuit AddrW DataW SourceW).run inp t) (inp t) hval' hnr
  constructor
  · simpa [SeqCircuit.eval, SeqCircuit.run_succ, tlulSlaveCircuit,
      TLSlaveState.out] using h1
  · have heq : ((tlulSlaveCircuit AddrW DataW SourceW).eval inp (t + 1)).d =
        ((tlulSlaveCircuit AddrW DataW SourceW).eval inp t).d := by
      change (TLSlaveState.out (tlulStep ((tlulSlaveCircuit AddrW DataW SourceW).run inp t)
          (inp t))).d =
        (TLSlaveState.out ((tlulSlaveCircuit AddrW DataW SourceW).run inp t)).d
      simp only [TLSlaveState.out]
      simp [h1, h2, h3, h4, h5, h6, hval']
    simpa using congrArg some heq

/-! ## Structural invariant -/

/-- The structural invariant is preserved by one transition. -/
theorem tlulStep_inv {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW) :
    s.inv → (tlulStep s inp).inv := by
  intro h
  by_cases hacc : s.aAccept inp = true
  · have hden : (tlulStep s inp).ddenied = false := by
      simp [tlulStep, TLSlaveState.ddeniedNext, hacc]
    refine ⟨?_, ?_⟩
    · intro _
      by_cases hget : inp.a.opcode = tlGet
      · right
        simp [tlulStep, TLSlaveState.dopcodeNext, hacc, hget]
      · left
        simp [tlulStep, TLSlaveState.dopcodeNext, hacc, hget]
    · intro _
      exact hden
  · have hacc' : s.aAccept inp = false := by
      cases hh : s.aAccept inp <;> simp_all
    have hdv : (tlulStep s inp).dvalid = (s.dvalid && !inp.dready) := by
      simp [tlulStep, TLSlaveState.dvalidNext, hacc']
    have hden : (tlulStep s inp).ddenied = s.ddenied := by
      simp [tlulStep, TLSlaveState.ddeniedNext, hacc']
    have hdop : (tlulStep s inp).dopcode = s.dopcode := by
      simp [tlulStep, TLSlaveState.dopcodeNext, hacc']
    have hsd : (tlulStep s inp).dvalid = true → s.dvalid = true := by
      intro hd
      rw [hdv] at hd
      exact (Bool.and_eq_true _ _).mp hd |>.1
    refine ⟨?_, ?_⟩
    · intro hd
      rw [hdop]
      exact h.1 (hsd hd)
    · intro hd
      rw [hden]
      exact h.2 (hsd hd)

/-- The structural invariant holds for all input streams and all cycles `t`. -/
theorem tlul_slave_inv_holds (AddrW DataW SourceW : Nat)
    (inp : Nat → TLSlaveInput AddrW DataW SourceW) :
    ∀ t, ((tlulSlaveCircuit AddrW DataW SourceW).run inp t).inv :=
  (tlulSlaveCircuit AddrW DataW SourceW).invariant_holds TLSlaveState.inv
    (by
      refine ⟨?_, ?_⟩ <;> simp [TLSlaveState.init, tlulSlaveCircuit])
    tlulStep_inv inp

/-- Reset safety: at cycle 0 Channel D is idle and Channel A is ready. -/
theorem tlul_slave_reset_safe (AddrW DataW SourceW : Nat)
    (inp : Nat → TLSlaveInput AddrW DataW SourceW) :
    ((tlulSlaveCircuit AddrW DataW SourceW).eval inp 0).d.valid = false ∧
      ((tlulSlaveCircuit AddrW DataW SourceW).eval inp 0).d.denied = false ∧
      ((tlulSlaveCircuit AddrW DataW SourceW).eval inp 0).aready = true := by
  simp [SeqCircuit.eval, tlulSlaveCircuit, TLSlaveState.out, TLSlaveState.init,
    TLSlaveState.aready]

/-! ## Opcode / source / size matching -/

/-- Request-response matching: an accepted request yields, on the next cycle, a
D response with the same `source` and `size`; a `Get` answers with
`AccessAckData` carrying the addressed word, and a `Put*` answers with
`AccessAck`. -/
theorem tlul_slave_opcode_match (AddrW DataW SourceW : Nat)
    (inp : Nat → TLSlaveInput AddrW DataW SourceW) (t : Nat)
    (hacc : ((tlulSlaveCircuit AddrW DataW SourceW).run inp t).aAccept (inp t) = true) :
    ((tlulSlaveCircuit AddrW DataW SourceW).eval inp (t + 1)).d.valid = true ∧
      ((tlulSlaveCircuit AddrW DataW SourceW).eval inp (t + 1)).d.source =
        (inp t).a.source ∧
      ((tlulSlaveCircuit AddrW DataW SourceW).eval inp (t + 1)).d.size =
        (inp t).a.size ∧
      ((inp t).a.opcode = tlGet →
        ((tlulSlaveCircuit AddrW DataW SourceW).eval inp (t + 1)).d.opcode =
            tlAccessAckData ∧
          ((tlulSlaveCircuit AddrW DataW SourceW).eval inp (t + 1)).d.data =
            ((tlulSlaveCircuit AddrW DataW SourceW).run inp t).mem (inp t).a.address) ∧
      ((inp t).a.opcode = tlPutFullData ∨ (inp t).a.opcode = tlPutPartialData →
        ((tlulSlaveCircuit AddrW DataW SourceW).eval inp (t + 1)).d.opcode =
          tlAccessAck) := by
  obtain ⟨hdv, hdsz, hdsrc⟩ :=
    tlulStep_commit ((tlulSlaveCircuit AddrW DataW SourceW).run inp t) (inp t) hacc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [SeqCircuit.eval, SeqCircuit.run_succ, tlulSlaveCircuit,
      TLSlaveState.out] using hdv
  · simpa [SeqCircuit.eval, SeqCircuit.run_succ, tlulSlaveCircuit,
      TLSlaveState.out] using hdsrc
  · simpa [SeqCircuit.eval, SeqCircuit.run_succ, tlulSlaveCircuit,
      TLSlaveState.out] using hdsz
  · intro hget
    obtain ⟨hdo, hdd⟩ :=
      tlulStep_commit_get ((tlulSlaveCircuit AddrW DataW SourceW).run inp t) (inp t)
        hacc hget
    exact ⟨by
      simpa [SeqCircuit.eval, SeqCircuit.run_succ, tlulSlaveCircuit,
        TLSlaveState.out] using hdo,
      by
      simpa [SeqCircuit.eval, SeqCircuit.run_succ, tlulSlaveCircuit,
        TLSlaveState.out] using hdd⟩
  · intro hput
    have hdo :=
      tlulStep_commit_put ((tlulSlaveCircuit AddrW DataW SourceW).run inp t) (inp t)
        hacc hput
    simpa [SeqCircuit.eval, SeqCircuit.run_succ, tlulSlaveCircuit,
      TLSlaveState.out] using hdo

/-! ## No spurious Channel D responses -/

/-- Characterisation of a raised D-valid register. -/
theorem dvalidNext_eq_true_iff {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW) :
    s.dvalidNext inp = true ↔
      s.aAccept inp = true ∨ (s.dvalid = true ∧ inp.dready = false) := by
  cases hdr : inp.dready <;>
    simp [TLSlaveState.dvalidNext, hdr, Bool.or_eq_true]

/-- No spurious D: a D response at `t + 1` implies either a D response was
already pending at `t`, or a Channel A request is accepted at `t`. -/
theorem tlul_slave_no_spurious_d (AddrW DataW SourceW : Nat)
    (inp : Nat → TLSlaveInput AddrW DataW SourceW) (t : Nat) :
    ((tlulSlaveCircuit AddrW DataW SourceW).eval inp (t + 1)).d.valid = true →
      ((tlulSlaveCircuit AddrW DataW SourceW).eval inp t).d.valid = true ∨
        ((tlulSlaveCircuit AddrW DataW SourceW).run inp t).aAccept (inp t) = true := by
  intro h
  have h' : ((tlulSlaveCircuit AddrW DataW SourceW).run inp t).dvalidNext (inp t) = true := by
    have hstep : ((tlulSlaveCircuit AddrW DataW SourceW).run inp t).dvalidNext (inp t) =
        (tlulStep ((tlulSlaveCircuit AddrW DataW SourceW).run inp t) (inp t)).dvalid := rfl
    rw [hstep]
    simpa [SeqCircuit.eval, SeqCircuit.run_succ, tlulSlaveCircuit, TLSlaveState.out]
      using h
  rcases (dvalidNext_eq_true_iff _ _).mp h' with hacc | ⟨hd, _⟩
  · right
    exact hacc
  · left
    simpa [SeqCircuit.eval, tlulSlaveCircuit, TLSlaveState.out] using hd

/-! ## Bounded-cycle liveness -/

/-- Bounded-cycle D liveness: an accepted request produces a D response on the
very next cycle, preserving its `source`. -/
theorem tlul_slave_d_liveness (AddrW DataW SourceW : Nat)
    (inp : Nat → TLSlaveInput AddrW DataW SourceW) (t : Nat)
    (hacc : ((tlulSlaveCircuit AddrW DataW SourceW).run inp t).aAccept (inp t) = true) :
    ((tlulSlaveCircuit AddrW DataW SourceW).eval inp (t + 1)).d.valid = true ∧
      ((tlulSlaveCircuit AddrW DataW SourceW).eval inp (t + 1)).d.source =
        (inp t).a.source := by
  obtain ⟨hdv, _, hdsrc⟩ :=
    tlulStep_commit ((tlulSlaveCircuit AddrW DataW SourceW).run inp t) (inp t) hacc
  exact ⟨by
    simpa [SeqCircuit.eval, SeqCircuit.run_succ, tlulSlaveCircuit,
      TLSlaveState.out] using hdv,
    by
    simpa [SeqCircuit.eval, SeqCircuit.run_succ, tlulSlaveCircuit,
      TLSlaveState.out] using hdsrc⟩

/-! ## Functional consistency of a write followed by a read -/

/-- A full write request: `PutFullData` with an all-ones mask, D ready. -/
def putFullReq {AddrW DataW SourceW : Nat} (a : BitVec AddrW) (d : BitVec DataW)
    (src : BitVec SourceW) : TLSlaveInput AddrW DataW SourceW :=
  { a := { opcode := tlPutFullData, size := 0, source := src, address := a,
           mask := BitVec.allOnes DataW, data := d, valid := true }
    dready := true }

/-- A read request: `Get`, D ready. -/
def getReq {AddrW DataW SourceW : Nat} (a : BitVec AddrW)
    (src : BitVec SourceW) : TLSlaveInput AddrW DataW SourceW :=
  { a := { opcode := tlGet, size := 0, source := src, address := a,
           mask := 0, data := 0, valid := true }
    dready := true }

/-- An idle cycle with Channel D draining. -/
def idleInput (AddrW DataW SourceW : Nat) : TLSlaveInput AddrW DataW SourceW :=
  { a := { opcode := tlPutFullData, size := 0, source := 0, address := 0,
           mask := 0, data := 0, valid := false }
    dready := true }

/-- Input stream: a full write at cycle 0, one drain cycle, then a read. -/
def putThenGetStream {AddrW DataW SourceW : Nat} (a : BitVec AddrW) (d : BitVec DataW)
    (src : BitVec SourceW) : Nat → TLSlaveInput AddrW DataW SourceW
  | 0 => putFullReq a d src
  | 1 => idleInput AddrW DataW SourceW
  | 2 => getReq a src
  | _ => idleInput AddrW DataW SourceW

/-- Mask of a full write request is all ones. -/
theorem writeMask_putFullReq {AddrW DataW SourceW : Nat} (a : BitVec AddrW)
    (d : BitVec DataW) (src : BitVec SourceW) :
    writeMask (putFullReq a d src) = BitVec.allOnes DataW := by
  simp [writeMask, putFullReq]

/-- One step of a full write updates the addressed word to `d`. -/
theorem tlulStep_putFull_mem {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (a : BitVec AddrW) (d : BitVec DataW)
    (src : BitVec SourceW) (hdv : s.dvalid = false) :
    (tlulStep s (putFullReq a d src)).mem a = d := by
  have hacc : s.aAccept (putFullReq a d src) = true := by
    simp [TLSlaveState.aAccept, TLSlaveState.aready, fire, putFullReq, hdv]
  rw [tlulStep_commit_put_mem s (putFullReq a d src) hacc (Or.inl rfl)]
  rw [writeMask_putFullReq]
  simp [putFullReq]

/-- One idle step keeps the register file and clears an already-accepted D. -/
theorem tlulStep_idle {AddrW DataW SourceW : Nat}
    (s : TLSlaveState AddrW DataW SourceW) (inp : TLSlaveInput AddrW DataW SourceW)
    (hv : inp.a.valid = false) (hdr : inp.dready = true) :
    (tlulStep s inp).dvalid = false ∧ (tlulStep s inp).mem = s.mem := by
  have hacc : s.aAccept inp = false := by simp [TLSlaveState.aAccept, fire, hv]
  refine ⟨?_, ?_⟩
  · simp [tlulStep, TLSlaveState.dvalidNext, hacc, hdr]
  · simp [tlulStep, TLSlaveState.memNext, hacc]

/-- Write-then-read data integrity: writing `d` to `a` with `PutFullData`, then
reading `a` with `Get`, returns `d` under `AccessAckData` and the read's source. -/
theorem tlul_slave_put_then_get (AddrW DataW SourceW : Nat) (a : BitVec AddrW)
    (d : BitVec DataW) (src : BitVec SourceW) :
    ((tlulSlaveCircuit AddrW DataW SourceW).eval (putThenGetStream a d src) 3).d.valid =
        true ∧
      ((tlulSlaveCircuit AddrW DataW SourceW).eval (putThenGetStream a d src) 3).d.opcode =
        tlAccessAckData ∧
      ((tlulSlaveCircuit AddrW DataW SourceW).eval (putThenGetStream a d src) 3).d.data =
        d ∧
      ((tlulSlaveCircuit AddrW DataW SourceW).eval (putThenGetStream a d src) 3).d.source =
        src := by
  have hputMem := tlulStep_putFull_mem (TLSlaveState.init : TLSlaveState AddrW DataW SourceW)
    a d src rfl
  have hidle := tlulStep_idle
    (tlulStep (TLSlaveState.init : TLSlaveState AddrW DataW SourceW)
      (putFullReq a d src)) (idleInput AddrW DataW SourceW) rfl rfl
  have hgetAcc : (tlulStep (tlulStep
      (TLSlaveState.init : TLSlaveState AddrW DataW SourceW)
      (putFullReq a d src)) (idleInput AddrW DataW SourceW)).aAccept (getReq a src) = true := by
    simp [TLSlaveState.aAccept, TLSlaveState.aready, fire, getReq, hidle.1]
  have hgetMem : (tlulStep (tlulStep
      (TLSlaveState.init : TLSlaveState AddrW DataW SourceW)
      (putFullReq a d src)) (idleInput AddrW DataW SourceW)).mem a = d := by
    rw [hidle.2]
    exact hputMem
  have hcommit := tlulStep_commit (tlulStep (tlulStep
      (TLSlaveState.init : TLSlaveState AddrW DataW SourceW)
      (putFullReq a d src)) (idleInput AddrW DataW SourceW)) (getReq a src) hgetAcc
  have hget := tlulStep_commit_get (tlulStep (tlulStep
      (TLSlaveState.init : TLSlaveState AddrW DataW SourceW)
      (putFullReq a d src)) (idleInput AddrW DataW SourceW)) (getReq a src) hgetAcc rfl
  have heval : (tlulSlaveCircuit AddrW DataW SourceW).eval (putThenGetStream a d src) 3 =
      TLSlaveState.out (tlulStep (tlulStep (tlulStep
        (TLSlaveState.init : TLSlaveState AddrW DataW SourceW)
        (putFullReq a d src)) (idleInput AddrW DataW SourceW)) (getReq a src)) := rfl
  rw [heval]
  simp only [TLSlaveState.out]
  exact ⟨hcommit.1, hget.1, by
    rw [hget.2]
    simpa [getReq] using hgetMem, hcommit.2.2⟩

end SilicaMine.Protocol

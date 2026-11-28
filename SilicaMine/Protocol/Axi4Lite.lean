import SilicaMine.Core.Circuit
import SilicaMine.Protocol.ValidReady

/-!
# AXI4-Lite Protocol Model and Parameterized Register-File Slave

This module models the five AXI4-Lite channels (AW, W, B, AR, R) and a
parameterized register-file slave (`axi4LiteSlaveCircuit`) as a
`SilicaMine.Core.SeqCircuit`.  The slave accepts independent or simultaneous
AW/W beats, emits a single B response, and services AR → R reads with one
cycle of latency.  All correctness properties are proven for arbitrary address
and data widths `AddrW`, `DataW`, hence universally quantified over widths and
cycle counts.

The reference SystemVerilog implementation is `rtl/axi4_lite_slave.sv`; the
signal/state/transition correspondence is documented in
`docs/rtl_correspondence.md`.
-/

namespace SilicaMine.Protocol

open SilicaMine.Core

/-- AXI4-Lite response codes. -/
inductive AxiResp where
  | OKAY
  | EXOKAY
  | SLVERR
  | DECERR
  deriving Repr, DecidableEq, Inhabited

/-- AW channel: write address, protection, valid. -/
structure AwChannel (AddrW : Nat) where
  addr : BitVec AddrW
  prot : BitVec 3
  valid : Bool
  deriving Repr, DecidableEq

/-- W channel: write data, write strobes, valid.  `strb` is modelled as a
per-bit strobe mask, a generic generalisation of AXI byte strobes. -/
structure WChannel (DataW : Nat) where
  data : BitVec DataW
  strb : BitVec DataW
  valid : Bool
  deriving Repr, DecidableEq

/-- B channel: write response, valid. -/
structure BChannel where
  resp : AxiResp
  valid : Bool
  deriving Repr, DecidableEq

/-- AR channel: read address, protection, valid. -/
structure ArChannel (AddrW : Nat) where
  addr : BitVec AddrW
  prot : BitVec 3
  valid : Bool
  deriving Repr, DecidableEq

/-- R channel: read data, read response, valid. -/
structure RChannel (DataW : Nat) where
  data : BitVec DataW
  resp : AxiResp
  valid : Bool
  deriving Repr, DecidableEq

/-- Sampled input ports of the slave (AW, W, B-ready, AR, R-ready). -/
structure AxiSlaveInput (AddrW DataW : Nat) where
  aw : AwChannel AddrW
  w : WChannel DataW
  bready : Bool
  ar : ArChannel AddrW
  rready : Bool
  deriving Repr, DecidableEq

/-- Driven output ports of the slave (AW-ready, W-ready, B, AR-ready, R). -/
structure AxiSlaveOutput (AddrW DataW : Nat) where
  awready : Bool
  wready : Bool
  b : BChannel
  arready : Bool
  r : RChannel DataW
  deriving Repr, DecidableEq

/-- Register-file state of the AXI4-Lite slave.

`mem` is the register file.  `awpend`/`awaddr` hold a captured write address
whose data beat has not yet arrived; `wpend`/`wdata`/`wstrb` hold a captured
write data beat whose address has not yet arrived.  `bvalid`/`bresp` hold a
pending write response.  `rvalid`/`rdata`/`rresp` hold a pending read response. -/
structure AxiSlaveState (AddrW DataW : Nat) where
  mem : BitVec AddrW → BitVec DataW
  awpend : Bool
  awaddr : BitVec AddrW
  wpend : Bool
  wdata : BitVec DataW
  wstrb : BitVec DataW
  bvalid : Bool
  bresp : AxiResp
  rvalid : Bool
  rdata : BitVec DataW
  rresp : AxiResp

namespace AxiSlaveState

variable {AddrW DataW : Nat}

/-- Reset state: empty register file, no pending beats, no responses. -/
def init : AxiSlaveState AddrW DataW :=
  { mem := fun _ => 0
    awpend := false, awaddr := 0
    wpend := false, wdata := 0, wstrb := 0
    bvalid := false, bresp := AxiResp.OKAY
    rvalid := false, rdata := 0, rresp := AxiResp.OKAY }

/-- AW ready: accept a write address only when none is pending and no B
response is outstanding (single outstanding write transaction). -/
def awready (s : AxiSlaveState AddrW DataW) : Bool := !s.awpend && !s.bvalid

/-- W ready: accept write data only when none is pending and no B response is
outstanding. -/
def wready (s : AxiSlaveState AddrW DataW) : Bool := !s.wpend && !s.bvalid

/-- AR ready: accept a read address only when no R response is outstanding
(single outstanding read transaction). -/
def arready (s : AxiSlaveState AddrW DataW) : Bool := !s.rvalid

/-- Combinational output function. -/
def out (s : AxiSlaveState AddrW DataW) : AxiSlaveOutput AddrW DataW :=
  { awready := s.awready
    wready := s.wready
    b := { resp := s.bresp, valid := s.bvalid }
    arready := s.arready
    r := { data := s.rdata, resp := s.rresp, valid := s.rvalid } }

/-- Both a write address and write data are available this cycle, either from
a previously captured beat or from a handshake occurring this cycle. -/
def writeAvailable (s : AxiSlaveState AddrW DataW) (inp : AxiSlaveInput AddrW DataW) : Bool :=
  (s.awpend || fire inp.aw.valid s.awready) && (s.wpend || fire inp.w.valid s.wready)

/-- A write transaction commits this cycle (address and data both available,
no B response already outstanding). -/
def writeCommit (s : AxiSlaveState AddrW DataW) (inp : AxiSlaveInput AddrW DataW) : Bool :=
  s.writeAvailable inp && !s.bvalid

/-- A read address is accepted this cycle. -/
def readAccept (s : AxiSlaveState AddrW DataW) (inp : AxiSlaveInput AddrW DataW) : Bool :=
  fire inp.ar.valid s.arready

/-- Structural invariant: a pending B response implies no write address or
write data beat is still pending. -/
def inv (s : AxiSlaveState AddrW DataW) : Prop :=
  s.bvalid = true → (s.awpend = false ∧ s.wpend = false)

end AxiSlaveState

open AxiSlaveState

/-! ## Next-state helper functions

The transition relation is factored into small per-field functions.  Each is a
direct transcription of a register update in `rtl/axi4_lite_slave.sv`. -/

/-- Bit-strobed register-file write: at address `a`, overwrite the bits
selected by `wstrb` and preserve the remaining bits. -/
def writeMem {AddrW DataW : Nat} (m : BitVec AddrW → BitVec DataW)
    (a : BitVec AddrW) (d wstrb : BitVec DataW) : BitVec AddrW → BitVec DataW :=
  fun x => if x = a then (m x &&& ~~~wstrb) ||| (d &&& wstrb) else m x

namespace AxiSlaveState

/-- Next value of the B-valid register. -/
def bvalidNext {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : Bool :=
  s.writeCommit inp || (s.bvalid && !inp.bready)

/-- Next value of the B-response register. -/
def brespNext {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : AxiResp :=
  if s.writeCommit inp = true then AxiResp.OKAY else s.bresp

/-- Next value of the R-valid register. -/
def rvalidNext {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : Bool :=
  s.readAccept inp || (s.rvalid && !inp.rready)

/-- Next value of the R-response register. -/
def rrespNext {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : AxiResp :=
  if s.readAccept inp = true then AxiResp.OKAY else s.rresp

/-- Next value of the R-data register. -/
def rdataNext {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : BitVec DataW :=
  if s.readAccept inp = true then s.mem inp.ar.addr else s.rdata

/-- Next value of the pending write-address flag. -/
def awpendNext {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : Bool :=
  (s.awpend || fire inp.aw.valid s.awready) && !s.writeCommit inp

/-- Next value of the pending write-data flag. -/
def wpendNext {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : Bool :=
  (s.wpend || fire inp.w.valid s.wready) && !s.writeCommit inp

/-- Next value of the captured write-address register. -/
def awaddrNext {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : BitVec AddrW :=
  if s.writeCommit inp = true then s.awaddr
  else if fire inp.aw.valid s.awready = true then inp.aw.addr else s.awaddr

/-- Next value of the captured write-data register. -/
def wdataNext {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : BitVec DataW :=
  if s.writeCommit inp = true then s.wdata
  else if fire inp.w.valid s.wready = true then inp.w.data else s.wdata

/-- Next value of the captured write-strobe register. -/
def wstrbNext {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : BitVec DataW :=
  if s.writeCommit inp = true then s.wstrb
  else if fire inp.w.valid s.wready = true then inp.w.strb else s.wstrb

/-- Address selected for a committing write: the pending address if one was
captured, otherwise the address arriving on AW this cycle. -/
def wrAddr {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : BitVec AddrW :=
  if s.awpend = true then s.awaddr else inp.aw.addr

/-- Data selected for a committing write. -/
def wrData {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : BitVec DataW :=
  if s.wpend = true then s.wdata else inp.w.data

/-- Strobes selected for a committing write. -/
def wrStrb {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : BitVec DataW :=
  if s.wpend = true then s.wstrb else inp.w.strb

/-- Next register-file contents. -/
def memNext {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : BitVec AddrW → BitVec DataW :=
  if s.writeCommit inp = true then
    writeMem s.mem (s.wrAddr inp) (s.wrData inp) (s.wrStrb inp)
  else s.mem

end AxiSlaveState

/-- Next-state transition of the AXI4-Lite slave. -/
def axiStep {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) : AxiSlaveState AddrW DataW :=
  { mem := s.memNext inp
    awpend := s.awpendNext inp
    awaddr := s.awaddrNext inp
    wpend := s.wpendNext inp
    wdata := s.wdataNext inp
    wstrb := s.wstrbNext inp
    bvalid := s.bvalidNext inp
    bresp := s.brespNext inp
    rvalid := s.rvalidNext inp
    rdata := s.rdataNext inp
    rresp := s.rrespNext inp }

/-- The AXI4-Lite register-file slave packaged as a `SeqCircuit`. -/
def axi4LiteSlaveCircuit (AddrW DataW : Nat) :
    SeqCircuit (AxiSlaveState AddrW DataW) (AxiSlaveInput AddrW DataW)
      (AxiSlaveOutput AddrW DataW) where
  init := AxiSlaveState.init
  next := axiStep
  out := AxiSlaveState.out

/-! ## Register-file write lemmas -/

@[simp]
theorem writeMem_same {AddrW DataW : Nat} (m : BitVec AddrW → BitVec DataW)
    (a : BitVec AddrW) (d wstrb : BitVec DataW) :
    writeMem m a d wstrb a = (m a &&& ~~~wstrb) ||| (d &&& wstrb) := by
  simp [writeMem]

@[simp]
theorem writeMem_other {AddrW DataW : Nat} (m : BitVec AddrW → BitVec DataW)
    (a x : BitVec AddrW) (d wstrb : BitVec DataW) (h : x ≠ a) :
    writeMem m a d wstrb x = m x := by
  simp [writeMem, h]

/-- A full-strobe (`allOnes`) write stores `d` verbatim. -/
theorem writeMem_allOnes {AddrW DataW : Nat} (m : BitVec AddrW → BitVec DataW)
    (a : BitVec AddrW) (d : BitVec DataW) :
    writeMem m a d (BitVec.allOnes DataW) a = d := by
  rw [writeMem_same, BitVec.not_allOnes, BitVec.and_zero, BitVec.zero_or,
    BitVec.and_allOnes]

/-! ## Structural invariant -/

theorem axiStep_inv {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) :
    s.inv → (axiStep s inp).inv := by
  intro h hb
  by_cases hc : s.writeCommit inp = true
  · have haw : (axiStep s inp).awpend = false := by
      simp [axiStep, AxiSlaveState.awpendNext, hc]
    have hwp : (axiStep s inp).wpend = false := by
      simp [axiStep, AxiSlaveState.wpendNext, hc]
    exact ⟨haw, hwp⟩
  · have hc' : s.writeCommit inp = false := by
      cases hh : s.writeCommit inp <;> simp_all
    have hb' : s.bvalid = true ∧ inp.bready = false := by
      simpa [axiStep, AxiSlaveState.bvalidNext, hc'] using hb
    obtain ⟨hbv, _⟩ := hb'
    obtain ⟨haw0, hwp0⟩ := h hbv
    have haw : (axiStep s inp).awpend = false := by
      simp [axiStep, AxiSlaveState.awpendNext, hc', fire,
        AxiSlaveState.awready, haw0, hbv]
    have hwp : (axiStep s inp).wpend = false := by
      simp [axiStep, AxiSlaveState.wpendNext, hc', fire,
        AxiSlaveState.wready, hwp0, hbv]
    exact ⟨haw, hwp⟩

/-- The structural invariant holds for all input streams and all cycles `t`. -/
theorem axi_slave_inv_holds (AddrW DataW : Nat)
    (inp : Nat → AxiSlaveInput AddrW DataW) :
    ∀ t, ((axi4LiteSlaveCircuit AddrW DataW).run inp t).inv :=
  (axi4LiteSlaveCircuit AddrW DataW).invariant_holds AxiSlaveState.inv
    (by simp [AxiSlaveState.inv, AxiSlaveState.init, axi4LiteSlaveCircuit]) axiStep_inv inp

/-- Reset safety: at cycle 0 both `bValid` and `rValid` are deasserted. -/
theorem axi_slave_reset_safe (AddrW DataW : Nat)
    (inp : Nat → AxiSlaveInput AddrW DataW) :
    ((axi4LiteSlaveCircuit AddrW DataW).eval inp 0).b.valid = false ∧
      ((axi4LiteSlaveCircuit AddrW DataW).eval inp 0).r.valid = false := by
  simp [SeqCircuit.eval, axi4LiteSlaveCircuit, AxiSlaveState.out, AxiSlaveState.init]

/-! ## Response stability under backpressure -/

/-- State-level B stability: when B is valid and not ready, both `bvalid` and
`bresp` are preserved. -/
theorem axiStep_b_stable {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW)
    (hval : s.bvalid = true) (hnr : inp.bready = false) :
    (axiStep s inp).bvalid = true ∧ (axiStep s inp).bresp = s.bresp := by
  have hc : s.writeCommit inp = false := by
    simp [AxiSlaveState.writeCommit, hval]
  constructor
  · simp [axiStep, AxiSlaveState.bvalidNext, hc, hval, hnr]
  · simp [axiStep, AxiSlaveState.brespNext, hc]

/-- AXI compliance: B `valid` and `resp` are stable under backpressure. -/
theorem axi_slave_b_stable (AddrW DataW : Nat)
    (inp : Nat → AxiSlaveInput AddrW DataW) :
    StableUnderBackpressure
      (fun t => ((axi4LiteSlaveCircuit AddrW DataW).eval inp t).b.valid)
      (fun t => (inp t).bready)
      (fun t => some ((axi4LiteSlaveCircuit AddrW DataW).eval inp t).b.resp) := by
  intro t hval hnr
  have hval' : ((axi4LiteSlaveCircuit AddrW DataW).run inp t).bvalid = true := by
    simpa [SeqCircuit.eval, axi4LiteSlaveCircuit, AxiSlaveState.out] using hval
  have h := axiStep_b_stable ((axi4LiteSlaveCircuit AddrW DataW).run inp t)
    (inp t) hval' hnr
  constructor
  · simpa [SeqCircuit.eval, SeqCircuit.run_succ, axi4LiteSlaveCircuit,
      AxiSlaveState.out] using h.1
  · simpa [SeqCircuit.eval, SeqCircuit.run_succ, axi4LiteSlaveCircuit,
      AxiSlaveState.out] using h.2

/-- State-level R stability: when R is valid and not ready, `rvalid`, `rdata`,
and `rresp` are preserved. -/
theorem axiStep_r_stable {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW)
    (hval : s.rvalid = true) (hnr : inp.rready = false) :
    (axiStep s inp).rvalid = true ∧ (axiStep s inp).rdata = s.rdata ∧
      (axiStep s inp).rresp = s.rresp := by
  have har : s.arready = false := by
    simp [AxiSlaveState.arready, hval]
  have hacc : s.readAccept inp = false := by
    simp [AxiSlaveState.readAccept, fire, har]
  refine ⟨?_, ?_, ?_⟩
  · simp [axiStep, AxiSlaveState.rvalidNext, hacc, hval, hnr]
  · simp [axiStep, AxiSlaveState.rdataNext, hacc]
  · simp [axiStep, AxiSlaveState.rrespNext, hacc]

/-- AXI compliance: R `valid`, `data` and `resp` are stable under backpressure. -/
theorem axi_slave_r_stable (AddrW DataW : Nat)
    (inp : Nat → AxiSlaveInput AddrW DataW) :
    StableUnderBackpressure
      (fun t => ((axi4LiteSlaveCircuit AddrW DataW).eval inp t).r.valid)
      (fun t => (inp t).rready)
      (fun t => some (((axi4LiteSlaveCircuit AddrW DataW).eval inp t).r.data,
        ((axi4LiteSlaveCircuit AddrW DataW).eval inp t).r.resp)) := by
  intro t hval hnr
  have hval' : ((axi4LiteSlaveCircuit AddrW DataW).run inp t).rvalid = true := by
    simpa [SeqCircuit.eval, axi4LiteSlaveCircuit, AxiSlaveState.out] using hval
  obtain ⟨h1, h2, h3⟩ := axiStep_r_stable
    ((axi4LiteSlaveCircuit AddrW DataW).run inp t) (inp t) hval' hnr
  constructor
  · simpa [SeqCircuit.eval, SeqCircuit.run_succ, axi4LiteSlaveCircuit,
      AxiSlaveState.out] using h1
  · simp [SeqCircuit.eval, SeqCircuit.run_succ, axi4LiteSlaveCircuit,
      AxiSlaveState.out]
    exact ⟨h2, h3⟩

/-! ## No spurious responses -/

/-- Characterisation of a raised B-valid register. -/
theorem bvalidNext_eq_true_iff {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) :
    s.bvalidNext inp = true ↔
      s.writeCommit inp = true ∨ (s.bvalid = true ∧ inp.bready = false) := by
  cases hb : inp.bready <;>
    simp [AxiSlaveState.bvalidNext, hb, Bool.or_eq_true]

/-- Characterisation of a raised R-valid register. -/
theorem rvalidNext_eq_true_iff {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) :
    s.rvalidNext inp = true ↔
      s.readAccept inp = true ∨ (s.rvalid = true ∧ inp.rready = false) := by
  cases hr : inp.rready <;>
    simp [AxiSlaveState.rvalidNext, hr, Bool.or_eq_true]

/-- No spurious B: a B response at `t + 1` implies either a B response was
already pending at `t`, or a write (AW & W) is available at `t`. -/
theorem axi_slave_no_spurious_b (AddrW DataW : Nat)
    (inp : Nat → AxiSlaveInput AddrW DataW) (t : Nat) :
    ((axi4LiteSlaveCircuit AddrW DataW).eval inp (t + 1)).b.valid = true →
      ((axi4LiteSlaveCircuit AddrW DataW).eval inp t).b.valid = true ∨
        ((axi4LiteSlaveCircuit AddrW DataW).run inp t).writeAvailable (inp t) = true := by
  intro h
  have h' : ((axi4LiteSlaveCircuit AddrW DataW).run inp t).bvalidNext (inp t) = true := by
    simpa [SeqCircuit.eval, SeqCircuit.run_succ, axi4LiteSlaveCircuit,
      AxiSlaveState.out, axiStep] using h
  rcases (bvalidNext_eq_true_iff _ _).mp h' with hc | ⟨hbv, _⟩
  · right
    have hc' : ((axi4LiteSlaveCircuit AddrW DataW).run inp t).writeCommit (inp t) = true := hc
    simp [AxiSlaveState.writeCommit, Bool.and_eq_true] at hc'
    exact hc'.1
  · left
    simpa [SeqCircuit.eval, axi4LiteSlaveCircuit, AxiSlaveState.out] using hbv

/-- No spurious R: an R response at `t + 1` implies either an R response was
already pending at `t`, or a read address is accepted at `t`. -/
theorem axi_slave_no_spurious_r (AddrW DataW : Nat)
    (inp : Nat → AxiSlaveInput AddrW DataW) (t : Nat) :
    ((axi4LiteSlaveCircuit AddrW DataW).eval inp (t + 1)).r.valid = true →
      ((axi4LiteSlaveCircuit AddrW DataW).eval inp t).r.valid = true ∨
        ((axi4LiteSlaveCircuit AddrW DataW).run inp t).readAccept (inp t) = true := by
  intro h
  have h' : ((axi4LiteSlaveCircuit AddrW DataW).run inp t).rvalidNext (inp t) = true := by
    simpa [SeqCircuit.eval, SeqCircuit.run_succ, axi4LiteSlaveCircuit,
      AxiSlaveState.out, axiStep] using h
  rcases (rvalidNext_eq_true_iff _ _).mp h' with ha | ⟨hrv, _⟩
  · right
    exact ha
  · left
    simpa [SeqCircuit.eval, axi4LiteSlaveCircuit, AxiSlaveState.out] using hrv

/-! ## Bounded-cycle liveness -/

/-- If writing commits this cycle, B is valid on the next cycle. -/
theorem axiStep_commit_bvalid {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) (h : s.writeCommit inp = true) :
    (axiStep s inp).bvalid = true := by
  simp [axiStep, AxiSlaveState.bvalidNext, h]

/-- B liveness: if both write address and write data are available this cycle,
a B response is asserted on the next cycle. -/
theorem axi_slave_b_liveness (AddrW DataW : Nat)
    (inp : Nat → AxiSlaveInput AddrW DataW) (t : Nat)
    (h : ((axi4LiteSlaveCircuit AddrW DataW).run inp t).writeAvailable (inp t) = true) :
    ((axi4LiteSlaveCircuit AddrW DataW).eval inp (t + 1)).b.valid = true := by
  have hinv := axi_slave_inv_holds AddrW DataW inp t
  have hb : ((axi4LiteSlaveCircuit AddrW DataW).run inp t).bvalid = false := by
    cases hbv : ((axi4LiteSlaveCircuit AddrW DataW).run inp t).bvalid with
    | false => rfl
    | true =>
      exfalso
      have hw := hinv hbv
      have hav : ((axi4LiteSlaveCircuit AddrW DataW).run inp t).writeAvailable (inp t) =
          false := by
        simp [AxiSlaveState.writeAvailable, AxiSlaveState.awready,
          AxiSlaveState.wready, fire, hw.1, hw.2, hbv]
      rw [hav] at h
      exact Bool.noConfusion h
  have hc : ((axi4LiteSlaveCircuit AddrW DataW).run inp t).writeCommit (inp t) = true := by
    simp [AxiSlaveState.writeCommit, h, hb]
  have hstep : (axiStep ((axi4LiteSlaveCircuit AddrW DataW).run inp t) (inp t)).bvalid =
      true :=
    axiStep_commit_bvalid _ _ hc
  simpa [SeqCircuit.eval, SeqCircuit.run_succ, axi4LiteSlaveCircuit,
    AxiSlaveState.out] using hstep

/-- If a read address is accepted this cycle, R is valid on the next cycle. -/
theorem axiStep_read_accept_rvalid {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) (h : s.readAccept inp = true) :
    (axiStep s inp).rvalid = true := by
  simp [axiStep, AxiSlaveState.rvalidNext, h]

/-- R liveness: if a read address is accepted this cycle, an R response is
asserted on the next cycle. -/
theorem axi_slave_r_liveness (AddrW DataW : Nat)
    (inp : Nat → AxiSlaveInput AddrW DataW) (t : Nat)
    (h : ((axi4LiteSlaveCircuit AddrW DataW).run inp t).readAccept (inp t) = true) :
    ((axi4LiteSlaveCircuit AddrW DataW).eval inp (t + 1)).r.valid = true := by
  have hstep := axiStep_read_accept_rvalid
    ((axi4LiteSlaveCircuit AddrW DataW).run inp t) (inp t) h
  simpa [SeqCircuit.eval, SeqCircuit.run_succ, axi4LiteSlaveCircuit,
    AxiSlaveState.out] using hstep

/-! ## Write-then-read data integrity -/

/-- A write transaction request: AW and W asserted simultaneously, full strobe. -/
def writeReq {AddrW DataW : Nat} (a : BitVec AddrW) (d : BitVec DataW) :
    AxiSlaveInput AddrW DataW :=
  { aw := { addr := a, prot := 0, valid := true }
    w := { data := d, strb := BitVec.allOnes DataW, valid := true }
    bready := true
    ar := { addr := 0, prot := 0, valid := false }
    rready := false }

/-- A read transaction request: AR asserted, R ready. -/
def readReq {AddrW DataW : Nat} (a : BitVec AddrW) : AxiSlaveInput AddrW DataW :=
  { aw := { addr := 0, prot := 0, valid := false }
    w := { data := 0, strb := 0, valid := false }
    bready := false
    ar := { addr := a, prot := 0, valid := true }
    rready := true }

/-- Input stream: a write of `d` to `a` at cycle 0, then reads of `a`. -/
def writeThenReadStream {AddrW DataW : Nat} (a : BitVec AddrW) (d : BitVec DataW) :
    Nat → AxiSlaveInput AddrW DataW
  | 0 => writeReq a d
  | _ + 1 => readReq a

/-- A committing write updates the register file with the selected operands. -/
theorem memNext_of_commit {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (inp : AxiSlaveInput AddrW DataW) (hc : s.writeCommit inp = true) :
    (axiStep s inp).mem =
      writeMem s.mem (s.wrAddr inp) (s.wrData inp) (s.wrStrb inp) := by
  simp [axiStep, AxiSlaveState.memNext, hc]

/-- Step effects of an initial simultaneous AW/W write: commit the data, raise
B, and clear both pending flags. -/
theorem axiStep_writeReq {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (a : BitVec AddrW) (d : BitVec DataW)
    (hb : s.bvalid = false) (haw : s.awpend = false) (hwp : s.wpend = false) :
    (axiStep s (writeReq a d)).bvalid = true ∧
      (axiStep s (writeReq a d)).awpend = false ∧
      (axiStep s (writeReq a d)).wpend = false ∧
      (axiStep s (writeReq a d)).mem = writeMem s.mem a d (BitVec.allOnes DataW) ∧
      (axiStep s (writeReq a d)).rvalid = s.rvalid := by
  have hc : s.writeCommit (writeReq a d) = true := by
    simp [AxiSlaveState.writeCommit, AxiSlaveState.writeAvailable,
      AxiSlaveState.awready, AxiSlaveState.wready, fire, writeReq, hb, haw, hwp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [axiStep, AxiSlaveState.bvalidNext, hc]
  · simp [axiStep, AxiSlaveState.awpendNext, hc]
  · simp [axiStep, AxiSlaveState.wpendNext, hc]
  · calc
      (axiStep s (writeReq a d)).mem
          = writeMem s.mem (s.wrAddr (writeReq a d))
              (s.wrData (writeReq a d)) (s.wrStrb (writeReq a d)) :=
        memNext_of_commit s (writeReq a d) hc
      _ = writeMem s.mem a d (BitVec.allOnes DataW) := by
        simp [AxiSlaveState.wrAddr, AxiSlaveState.wrData, AxiSlaveState.wrStrb,
          writeReq, haw, hwp]
  · simp [axiStep, AxiSlaveState.rvalidNext, AxiSlaveState.readAccept, fire, writeReq]

/-- Step effects of a read request: latch read data and raise R. -/
theorem axiStep_readReq {AddrW DataW : Nat} (s : AxiSlaveState AddrW DataW)
    (a : BitVec AddrW) (hrv : s.rvalid = false) :
    (axiStep s (readReq a)).rvalid = true ∧
      (axiStep s (readReq a)).rdata = s.mem a ∧
      (axiStep s (readReq a)).rresp = AxiResp.OKAY := by
  have har : s.arready = true := by
    simp [AxiSlaveState.arready, hrv]
  have hacc : s.readAccept (readReq a) = true := by
    simp [AxiSlaveState.readAccept, fire, readReq, har]
  refine ⟨?_, ?_, ?_⟩
  · simp [axiStep, AxiSlaveState.rvalidNext, hacc]
  · simp [axiStep, AxiSlaveState.rdataNext, AxiSlaveState.readAccept, fire,
      har, readReq]
  · simp [axiStep, AxiSlaveState.rrespNext, AxiSlaveState.readAccept, fire,
      har, readReq]

/-- Write-then-read data integrity: after writing `d` to address `a` with a
full strobe, a subsequent read of `a` returns `d` with response `OKAY`. -/
theorem axi_slave_write_then_read (AddrW DataW : Nat) (a : BitVec AddrW)
    (d : BitVec DataW) :
    ((axi4LiteSlaveCircuit AddrW DataW).eval (writeThenReadStream a d) 2).r.valid = true ∧
      ((axi4LiteSlaveCircuit AddrW DataW).eval (writeThenReadStream a d) 2).r.data = d ∧
      ((axi4LiteSlaveCircuit AddrW DataW).eval (writeThenReadStream a d) 2).r.resp =
        AxiResp.OKAY := by
  obtain ⟨_, _, _, hmem, hrv0⟩ :=
    axiStep_writeReq (AxiSlaveState.init) a d rfl rfl rfl
  have hmem_a : (axiStep AxiSlaveState.init (writeReq a d)).mem a = d := by
    rw [hmem, writeMem_allOnes]
  have hrv0' : (axiStep AxiSlaveState.init (writeReq a d)).rvalid = false := by
    rw [hrv0]
    rfl
  obtain ⟨hrv1, hrd1, hrr1⟩ :=
    axiStep_readReq (axiStep AxiSlaveState.init (writeReq a d)) a hrv0'
  simp only [SeqCircuit.eval, SeqCircuit.run_zero, SeqCircuit.run_succ,
    writeThenReadStream, axi4LiteSlaveCircuit, AxiSlaveState.out]
  exact ⟨hrv1, by rw [hrd1, hmem_a], hrr1⟩

end SilicaMine.Protocol

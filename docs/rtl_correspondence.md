# RTL ↔ Lean 4 Correspondence

This document links the reference SystemVerilog under `rtl/` to the Lean 4
models under `SilicaMine/`, and records which theorems justify each claimed
correspondence.  It covers:

| RTL module | Lean module | Lean entry points |
|---|---|---|
| `rtl/rca.sv` | `SilicaMine/Arithmetic/RippleCarryAdder.lean` | `SilicaMine.Arithmetic.rca` |
| `rtl/skid_buffer.sv` | `SilicaMine/Protocol/SkidBuffer.lean` | `SkidState`, `skidStep`, `skidCircuit` |
| `rtl/sync_fifo.sv` | `SilicaMine/Spec/RtlSyncFifo.lean` | `RtlFifoState`, `rtlFifoStep`, `rtlFifoAbs`, `rtlFifoInv`, `rtlFifoCircuit` |
| `rtl/axi4_lite_slave.sv` | `SilicaMine/Protocol/Axi4Lite.lean` | `AxiSlaveState`, `axiStep`, `axi4LiteSlaveCircuit` |

The intended reading is: after mapping RTL registers/signals to Lean state and
inputs/outputs as tabulated below, each RTL `always_ff` update is the
corresponding Lean next-state function, and each Lean theorem states an
observable protocol property of that transition system.

Verification commands:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build SilicaMine.Protocol.Axi4Lite
# or the whole library:
lake build
```

---

## 1. Ripple-carry adder — `rtl/rca.sv`

`rca.sv` is a `WIDTH`-parameterised combinational adder.  `carry[0] = cin`
feeds `WIDTH` chained full adders; bit `i` drives `sum[i]` and `carry[i+1]`.

### Signal correspondence

| RTL signal | Lean term | Notes |
|---|---|---|
| `parameter WIDTH` | implicit `W : Nat` argument of `rca` | universally quantified |
| `a[WIDTH-1:0]` | `a : BitVec W` | |
| `b[WIDTH-1:0]` | `b : BitVec W` | |
| `cin` | `cin : Bool` | |
| `carry[0]` | recursion seed `cin` in `rca ... cin` | |
| `carry[WIDTH]` | `(rca W a b cin).2` (`cout`) | |
| `sum[WIDTH-1:0]` | `(rca W a b cin).1` | |
| `gen_fa` body (`axb`, `sum[i]`, `carry[i+1]`) | `fullAdder (lsb a) (lsb b) cin` plus recursive call in `rca` | the nesting is LSB-first |

### Combinational correspondence

The generated loop is an LSB-first chain of 1-bit full adders, exactly the
recursive structure of `SilicaMine.Arithmetic.rca`:

```lean
rca 0 a b cin = (0#0, cin)
rca (W+1) a b cin =
  let (s0, c1) := fullAdder (lsb a) (lsb b) cin
  let (sHi, cout) := rca W (tail a) (tail b) c1
  (snocLsb s0 sHi, cout)
```

### Theorem correspondence

| RTL / intended property | Lean theorem |
|---|---|
| One full-adder slice computes `a+b+cin` with carry | `SilicaMine.Arithmetic.fullAdder_spec` |
| Two-half-adder construction matches the direct full adder | `SilicaMine.Arithmetic.fullAdder_eq_fromHA` |
| Whole adder computes the exact integer sum plus carry | `SilicaMine.Arithmetic.rca_toNat` |
| Sum output is modular `BitVec` addition | `SilicaMine.Arithmetic.rca_eq_add` |
| `cout` iff the exact sum is `≥ 2^W` | `SilicaMine.Arithmetic.rca_cout_iff` |
| Adder is commutative in `a`, `b` | `SilicaMine.Arithmetic.rca_comm` |
| `W = 0` degenerate case | `SilicaMine.Arithmetic.rca_zero` |

---

## 2. Skid buffer — `rtl/skid_buffer.sv`

`skid_buffer.sv` is a registered two-entry `valid/ready` buffer with no
combinational feedthrough: `out_valid`/`out_data` come from `main_*_q`, and
`in_ready` is `~skid_valid_q`.

### Signal and state correspondence

| RTL signal / register | Lean term | Notes |
|---|---|---|
| `main_valid_q` | `main.isSome` (`SkidState.main : Option α`) | `main_data_q` also present iff valid |
| `main_data_q` | value inside `main` | |
| `skid_valid_q` | `skid.isSome` (`SkidState.skid : Option α`) | |
| `skid_data_q` | value inside `skid` | |
| `out_valid` | `SkidState.outValid s = s.main.isSome` | |
| `out_data` | `SkidState.out s).outData = s.main` | |
| `in_ready` | `SkidState.inReady s = s.skid.isNone` | |
| `{main_valid_q, skid_valid_q}` | pattern `s.main, s.skid` in `skidStep` | |
| reset (`rst_n` low) | `SkidState.init = { main := none, skid := none }` | |
| `clk` edge | `skidStep` applied once per cycle by `SeqCircuit.run` | |

### Transition correspondence

| RTL `always_ff` branch | Lean branch in `skidStep` |
|---|---|
| `2'b00`: `in_valid` loads `main` | `none, none` case |
| `2'b10`: `out_ready` passes through or drains | `some m, none` with `inp.outReady` |
| `2'b10`: `!out_ready && in_valid` loads `skid` | `some m, none` with `!inp.outReady` |
| `2'b11`: `out_ready` promotes `skid` to `main` | `some m, some k` with `inp.outReady` |
| `2'b11`: `!out_ready` holds both | `some m, some k` with `!inp.outReady` |
| `default` (`2'b01`, unreachable) | `none, some k` emergency drain |

### Theorem correspondence

| RTL / protocol property | Lean theorem |
|---|---|
| `2'b01` is unreachable (`skid_valid ⇒ main_valid`) | `skid_inv_holds` (+ `skid_inv_init`, `skid_inv_step`) |
| Reset leaves `out_valid = 0`, `in_ready = 1` | `skid_reset_safe` |
| `valid`/`data` stable while `out_ready = 0` | `skid_output_stable` (state form: `skidStep_output_stable`) |
| Per-cycle FIFO conservation | `skid_step_queue_eq` |
| End-to-end no loss / no duplication / ordering | `skid_data_integrity` |
| Occupancy never exceeds 2 | `skid_bounded_occupancy` |
| Always-ready downstream ⇒ no upstream stall | `skid_zero_bubble_streaming` |

---

## 3. Synchronous FIFO — `rtl/sync_fifo.sv`

`sync_fifo.sv` is a `DEPTH`-entry synchronous FIFO with `PTR_W = max 1
($clog2 DEPTH)`-bit pointers `head_q`/`tail_q`, a `COUNT_W = $clog2 (DEPTH+1)`-bit
`count_q`, and `mem : DEPTH x DATA_W`.  The Lean model is in
`SilicaMine/Spec/RtlSyncFifo.lean`; it is packaged as the Mealy-shaped
`SilicaMine.Spec.Rtl` instance `rtlFifoCircuit` and linked to the abstract
`Protocol.SyncFifo` (`fifoCircuit`) by `rtlFifo_one_step` and `rtlFifo_trace`.
Lean `N` is RTL `DEPTH - 1`, so `fifoDepth N = DEPTH`.

### Signal and state correspondence

| RTL signal | Lean term | Notes |
|---|---|---|
| `parameter DEPTH` | implicit `N` with `DEPTH = fifoDepth N = N + 1` | universally quantified |
| `parameters DATA_W` | payload type `α` | no width assumption |
| `head_q` | `RtlFifoState.head : Nat` | invariant `head < DEPTH` |
| `tail_q` | `RtlFifoState.tail : Nat` | invariant `tail < DEPTH` |
| `count_q` | `RtlFifoState.count : Nat` | invariant `count <= DEPTH` |
| `mem[0:DEPTH-1]` | `RtlFifoState.mem : Fin (fifoDepth N) -> α` | |
| `in_valid` | `inp.inValid : Bool` | |
| `in_data` | `inp.inData : α` | |
| `out_ready` | `inp.outReady : Bool` | |
| `in_ready` | `(rtlFifoOut N s i).inReady = decide (count < DEPTH)` | combinational |
| `out_valid` | `(rtlFifoOut N s i).outValid = decide (0 < count)` | combinational |
| `out_data` | `some (mem head)` when `0 < count`, else `none` | gated on `out_valid` |
| reset (`rst_n` low) | `rtlFifoInit` (head = tail = count = 0) | post-reset state only |
| `clk` edge | `rtlFifoStep` applied once per cycle by `Rtl.run` | |

### Transition correspondence

The `always_ff` body is transcribed with nonblocking semantics: `push`, `pop`
and the memory write all read the old state.  The two pointer updates use the
**comparison** wrap `(p == DEPTH-1) ? 0 : p+1`; `rtlFifo_wrap_eq` proves it
equals `(p+1) % DEPTH` for `p < DEPTH`, so no power-of-two assumption is made.
`rtlFifo_ptrW_spec` and `rtlFifo_countW_spec` are the only width facts (the
`PTR_W'` cast is exact and `count+1` does not wrap in `COUNT_W` bits); neither
claims a `$clog2` implementation.  The count update is
`push && !pop -> count+1`, `pop && !push -> count-1`, and held otherwise.

### Theorem correspondence

| Abstract (`Protocol.SyncFifo`) | RTL (`Spec.RtlSyncFifo`) |
|---|---|
| `fifo_inv_init` | `rtlFifo_inv_init` |
| `fifo_inv_step` | `rtlFifo_inv_step` |
| `fifo_inv_holds` | `rtlFifo_inv_holds` |
| `fifo_reset_safe` | `rtlFifo_reset_safe` |
| `fifoStep_output_stable` | `rtlFifo_step_output_stable` |
| `fifo_output_stable` | `rtlFifo_output_stable` |
| `fifo_step_queue_eq` | `rtlFifo_step_queue_eq` |
| `fifo_data_integrity` | `rtlFifo_data_integrity` |
| `fifo_bounded_occupancy` | `rtlFifo_bounded_occupancy` |
| `fifo_outValid_iff` | `rtlFifo_outValid_iff` |

The bridge is `rtlFifoAbs N s = [mem head, mem (head+1), ..., mem
(head+count-1)]` (indices mod `DEPTH`) under the four-clause invariant
`head < DEPTH ∧ tail < DEPTH ∧ count <= DEPTH ∧ tail = (head+count) % DEPTH`;
`rtlFifo_one_step` commutes the step with `rtlFifoAbs` into `fifoStep`, and
`rtlFifo_trace` lifts it to every cycle and input stream.
`fifoCircuit_next` (definitional) and `fifoStep_length_le` (subsumed by
`rtlFifo_inv_step`) are not transported.

### Scope and modelling notes

* No reset sequence: `rtlFifoInit` is the post-reset state; `rst_n` timing is
  outside the model.  "Reset safety" is the cycle-0 output fact.
* No FWFT/bypass: there is no input-to-output path; `out_data = mem[head_q]` is
  registered-state read, not show-ahead.
* No latency, timing or synthesis claim.
* The SystemVerilog-to-Lean correspondence is a **manual transcription**.  The
  Icarus co-simulation (`scripts/rtl_cosim.py --case sync_fifo`) runs the same
  golden-scoreboard testbench at `DEPTH=4` (41 checks) and `DEPTH=3` (37
  checks); the latter exercises the non-power-of-two comparison wrap.  This is
  evidence against transcription errors, not a proof.

## 4. AXI4-Lite register-file slave — `rtl/axi4_lite_slave.sv`

`axi4_lite_slave.sv` implements a single-outstanding-transaction AXI4-Lite
slave with a bit-strobed register file.  It supports:

* AW and W arriving in either order or simultaneously (each is latched);
* one outstanding B response;
* AR accepted only when no R response is outstanding, with R one cycle later.

### Channel / structure correspondence

Lean structures: `AwChannel`, `WChannel`, `BChannel`, `ArChannel`,
`RChannel`, `AxiSlaveInput`, `AxiSlaveOutput`, `AxiSlaveState`.

| RTL port | Lean field | Direction |
|---|---|---|
| `s_awaddr` | `inp.aw.addr : BitVec ADDR_W` | input |
| `s_awprot` | `inp.aw.prot : BitVec 3` | input (ignored by slave) |
| `s_awvalid` | `inp.aw.valid : Bool` | input |
| `s_awready` | `out.awready = s.awready` | output |
| `s_wdata` | `inp.w.data : BitVec DATA_W` | input |
| `s_wstrb` | `inp.w.strb : BitVec DATA_W` | input (bit-granular) |
| `s_wvalid` | `inp.w.valid : Bool` | input |
| `s_wready` | `out.wready = s.wready` | output |
| `s_bresp` | `out.b.resp : AxiResp` | output |
| `s_bvalid` | `out.b.valid = s.bvalid` | output |
| `s_bready` | `inp.bready : Bool` | input |
| `s_araddr` | `inp.ar.addr : BitVec ADDR_W` | input |
| `s_arprot` | `inp.ar.prot : BitVec 3` | input (ignored) |
| `s_arvalid` | `inp.ar.valid : Bool` | input |
| `s_arready` | `out.arready = s.arready` | output |
| `s_rdata` | `out.r.data = s.rdata` | output |
| `s_rresp` | `out.r.resp = s.rresp` | output |
| `s_rvalid` | `out.r.valid = s.rvalid` | output |
| `s_rready` | `inp.rready : Bool` | input |

`AxiResp` encoding:

| Constructor | RTL localparam | Value |
|---|---|---|
| `AxiResp.OKAY` | `AXI_OKAY` | `2'b00` |
| `AxiResp.EXOKAY` | `AXI_EXOKAY` | `2'b01` |
| `AxiResp.SLVERR` | `AXI_SLVERR` | `2'b10` |
| `AxiResp.DECERR` | `AXI_DECERR` | `2'b11` |

### State correspondence

| RTL register / array | Lean field of `AxiSlaveState` |
|---|---|
| `mem` | `mem : BitVec ADDR_W → BitVec DATA_W` |
| `awpend_q` | `awpend : Bool` |
| `awaddr_q` | `awaddr : BitVec ADDR_W` |
| `wpend_q` | `wpend : Bool` |
| `wdata_q` | `wdata : BitVec DATA_W` |
| `wstrb_q` | `wstrb : BitVec DATA_W` |
| `bvalid_q` | `bvalid : Bool` |
| `bresp_q` | `bresp : AxiResp` |
| `rvalid_q` | `rvalid : Bool` |
| `rdata_q` | `rdata : BitVec DATA_W` |
| `rresp_q` | `rresp : AxiResp` |
| reset branch | `AxiSlaveState.init` |
| `clk` edge | `SeqCircuit.run` applies `axiStep` once per cycle |

`AxiSlaveState.init` uses `bresp = rresp = OKAY`, matching the RTL reset
values for `bresp_q`/`rresp_q`.  It also sets every memory word to zero; the
RTL deliberately leaves `mem` unreset (standard for a register file).  This
difference is immaterial for the verified write-then-read property because that
proof writes the address before reading it.

### Combinational correspondence

| RTL expression | Lean definition |
|---|---|
| `assign s_awready = ~awpend_q & ~bvalid_q` | `AxiSlaveState.awready s = !s.awpend && !s.bvalid` |
| `assign s_wready = ~wpend_q & ~bvalid_q` | `AxiSlaveState.wready s = !s.wpend && !s.bvalid` |
| `assign s_arready = ~rvalid_q` | `AxiSlaveState.arready s = !s.rvalid` |
| `aw_fire`, `w_fire` | `fire inp.aw.valid s.awready`, `fire inp.w.valid s.wready` |
| `ar_fire` | `AxiSlaveState.readAccept s inp = fire inp.ar.valid s.arready` |
| `write_avail` | `AxiSlaveState.writeAvailable s inp` |
| `write_commit = write_avail & ~bvalid_q` | `AxiSlaveState.writeCommit s inp = s.writeAvailable inp && !s.bvalid` |
| `wr_addr = awpend_q ? awaddr_q : s_awaddr` | `wrAddr s inp` |
| `wr_data = wpend_q ? wdata_q : s_wdata` | `wrData s inp` |
| `wr_strb = wpend_q ? wstrb_q : s_wstrb` | `wrStrb s inp` |
| output block | `AxiSlaveState.out s` |

### Sequential transition correspondence

| RTL update | Lean next-state function |
|---|---|
| `bvalid_q <= write_commit`, else cleared by `bvalid_q & s_bready` | `bvalidNext s inp = s.writeCommit inp \|\| (s.bvalid && !inp.bready)` |
| `bresp_q <= write_commit ? OKAY : bresp_q` | `brespNext s inp` |
| `awpend_q <= write_commit ? 0 : (aw_fire ? 1 : awpend_q)` | `awpendNext s inp` |
| `awaddr_q` latched on `aw_fire` when not committing | `awaddrNext s inp` |
| `wpend_q` update | `wpendNext s inp` |
| `wdata_q` latched on `w_fire` when not committing | `wdataNext s inp` |
| `wstrb_q` latched on `w_fire` when not committing | `wstrbNext s inp` |
| per-bit `mem[wr_addr][i] <= wr_data[i]` when `wr_strb[i]` | `memNext s inp = writeMem s.mem (wrAddr s inp) (wrData s inp) (wrStrb s inp)` on commit |
| `rvalid_q <= ar_fire`, else cleared by `rvalid_q & s_rready` | `rvalidNext s inp = s.readAccept inp \|\| (s.rvalid && !inp.rready)` |
| `rdata_q <= ar_fire ? mem[s_araddr] : rdata_q` | `rdataNext s inp` |
| `rresp_q <= ar_fire ? OKAY : rresp_q` | `rrespNext s inp` |
| whole `always_ff` body | `axiStep s inp`, packaged as `axi4LiteSlaveCircuit` |

The bit-strobed write matches Lean's `writeMem`:

```lean
writeMem m a d wstrb = fun x =>
  if x = a then (m x &&& ~~~wstrb) ||| (d &&& wstrb) else m x
```

i.e. strobe bit `0` preserves the old bit, strobe bit `1` takes the new bit.

### Theorem correspondence

| RTL / AXI4-Lite property | Lean theorem |
|---|---|
| No B response can be outstanding while AW/W are still pending; the `2'b01`-style illegal state cannot occur | `axi_slave_inv_holds` (step lemma `axiStep_inv`, invariant `AxiSlaveState.inv`) |
| Reset deasserts `bvalid_q` and `rvalid_q` | `axi_slave_reset_safe` |
| B `valid`/`resp` stable while `s_bready = 0` | `axi_slave_b_stable` (step lemma `axiStep_b_stable`) |
| R `valid`/`data`/`resp` stable while `s_rready = 0` | `axi_slave_r_stable` (step lemma `axiStep_r_stable`) |
| A B beat can only follow a pending B or an available AW+W write | `axi_slave_no_spurious_b` (+ `bvalidNext_eq_true_iff`) |
| An R beat can only follow a pending R or an accepted AR | `axi_slave_no_spurious_r` (+ `rvalidNext_eq_true_iff`) |
| A committed write raises B on the next cycle (bounded liveness) | `axi_slave_b_liveness` (+ `axiStep_commit_bvalid`) |
| An accepted AR raises R on the next cycle | `axi_slave_r_liveness` (+ `axiStep_read_accept_rvalid`) |
| Full-strobe write followed by read returns the written data with `OKAY` | `axi_slave_write_then_read` |
| Full-strobe write stores data verbatim | `writeMem_allOnes` |
| Strobe write at the target address | `writeMem_same` |
| Strobe write leaves other addresses unchanged | `writeMem_other` |

### Scope and modelling notes

1. **No IDs / ordering.** AXI4-Lite has no transaction IDs; the model keeps at
   most one outstanding write and one outstanding read, so ordering is trivial.
2. **Responses.** The register-file slave always returns `OKAY` (as does the
   RTL).  `EXOKAY`, `SLVERR`, and `DECERR` are modelled in `AxiResp` for future
   slaves with exclusive access or address decoding, but this slave never emits
   them.
3. **Address decoding.** The Lean `mem` is a total function over
   `BitVec ADDR_W`, and the RTL array covers all `2^ADDR_W` addresses, so no
   address ever produces `DECERR`.
4. **Protection.** `awprot`/`arprot` are captured in the Lean input structures
   and present on the RTL ports, but neither implementation acts on them.
5. **Memory initialisation.** Lean `init` zeroes `mem`; RTL reset does not
   clear the array.  Reset-value theorems (`axi_slave_reset_safe`) concern only
   the response-valid registers, which both sides reset identically.
6. **Combinational vs registered.** `*ready`, `*valid`, and `*resp` outputs are
   pure functions of registered state in both the Lean `AxiSlaveState.out` and
   the RTL `assign` statements.  R data is captured from `mem` on the AR
   handshake in both.

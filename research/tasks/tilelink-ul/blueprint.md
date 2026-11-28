# Blueprint: `tilelink-ul`

## Goal
Formalize TileLink-UL (Channel A/D) and a verified parameterized register-file slave in `SilicaMine/Protocol/TileLinkUL.lean` (+ `rtl/tilelink_ul_slave.sv`).

## Lemma DAG
- [ ] **L1** `TLOpcodeA`, `TLOpcodeD`, `TLChannelA`, `TLChannelD`, `TLSlaveState`, `tlulStep`, `tlulSlaveCircuit`.
- [ ] **L2** `tlul_slave_inv_holds`, `tlul_slave_reset_safe`.
- [ ] **T1** `tlul_slave_d_stable`: `StableUnderBackpressure` on Channel D.
- [ ] **T2** `tlul_slave_opcode_match`: `Get` -> `AccessAckData`, `Put*` -> `AccessAck`, preserving `source` & `size`.
- [ ] **T3** `tlul_slave_no_spurious_d`: emitted D count ≤ accepted A count.
- [ ] **T4** `tlul_slave_put_then_get`: `PutFullData` followed by `Get` returns written data with `AccessAckData`.
- [ ] **T5** `tlul_slave_d_liveness`: bounded-cycle response when `dReady = true`.

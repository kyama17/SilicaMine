// Verification-only equivalence miter with internal-state observation ports
// added identically to both gold/gate proof copies of prim_fifo_sync.
//
// dbg_state_o layout (36 bits, Depth=2 Width=8):
//   [35:20] flat storage (slot 1 high, slot 0 low)
//   [19]    under_rst
//   [18]    fifo_wptr
//   [17]    fifo_rptr
//   [16]    fifo_empty
//   [15:0]  cnt debug state (Secure=0: wrap counters; Secure=1: both
//           prim_count {err_q,cnt_q} states)
//
// The storage array is reset-less in upstream prim_fifo_sync.  The proof
// property includes the legal occupancy invariant depth_o <= 2 and asserts
// storage equality only for occupied slots (derived from depth_o and rptr),
// which is inductive together with the non-storage internal-state equality;
// unoccupied reset-less storage content is left unconstrained.
module prim_fifo_sync_miter_dbg (
  input  logic       clk_i,
  input  logic       rst_ni,
  input  logic       clr_i,
  input  logic       wvalid_i,
  output logic       wready_o,
  input  logic [7:0] wdata_i,
  output logic       rvalid_o,
  input  logic       rready_i,
  output logic [7:0] rdata_o,
  output logic       full_o,
  output logic [1:0] depth_o,
  output logic       err_o
);

  logic f_past_valid = 1'b0;
  always_ff @(posedge clk_i) f_past_valid <= 1'b1;

  logic wready_g, wready_k, rvalid_g, rvalid_k, full_g, full_k, err_g, err_k;
  logic [7:0] rdata_g, rdata_k;
  logic [1:0] depth_g, depth_k;
  logic [35:0] dbg_g, dbg_k;

  prim_fifo_gold u_gold (
    .clk_i(clk_i), .rst_ni(rst_ni), .clr_i(clr_i),
    .wvalid_i(wvalid_i), .wready_o(wready_g), .wdata_i(wdata_i),
    .rvalid_o(rvalid_g), .rready_i(rready_i), .rdata_o(rdata_g),
    .full_o(full_g), .depth_o(depth_g), .err_o(err_g),
    .dbg_state_o(dbg_g)
  );
  prim_fifo_gate u_gate (
    .clk_i(clk_i), .rst_ni(rst_ni), .clr_i(clr_i),
    .wvalid_i(wvalid_i), .wready_o(wready_k), .wdata_i(wdata_i),
    .rvalid_o(rvalid_k), .rready_i(rready_i), .rdata_o(rdata_k),
    .full_o(full_k), .depth_o(depth_k), .err_o(err_k),
    .dbg_state_o(dbg_k)
  );

  assign wready_o = wready_g;
  assign rvalid_o = rvalid_g;
  assign rdata_o  = rdata_g;
  assign full_o   = full_g;
  assign depth_o  = depth_g;
  assign err_o    = err_g;

  wire [15:0] storage_g = dbg_g[35:20];
  wire [15:0] storage_k = dbg_k[35:20];
  wire rptr_g = dbg_g[17];

  always @* begin
    if (!f_past_valid) assume(!rst_ni);
    assert(wready_g == wready_k);
    assert(rvalid_g == rvalid_k);
    assert(rdata_g  == rdata_k);
    assert(full_g   == full_k);
    assert(depth_g  == depth_k);
    assert(err_g    == err_k);

    // Non-storage internal state must match exactly.
    assert(dbg_g[19:0] == dbg_k[19:0]);

    // Legal FIFO occupancy invariant (blocks unreachable depth=3 states in induction).
    assert(depth_g <= 2'd2);

    // Storage is reset-less; only occupied slots are constrained.
    if (depth_g == 2'd2 || (depth_g == 2'd1 && rptr_g == 1'b0))
      assert(storage_g[7:0] == storage_k[7:0]);
    if (depth_g == 2'd2 || (depth_g == 2'd1 && rptr_g == 1'b1))
      assert(storage_g[15:8] == storage_k[15:8]);
  end
endmodule

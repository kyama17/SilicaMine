// Equivalence miter for upstream prim_fifo_sync_gold vs adapted prim_fifo_gate.
// Inputs: clean reset assumed at cycle 0; thereafter all inputs (incl clr_i and
// rst_ni) are unconstrained binary values. 6 output ports are compared.
module prim_fifo_sync_miter (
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

  prim_fifo_gold u_gold (
    .clk_i(clk_i), .rst_ni(rst_ni), .clr_i(clr_i),
    .wvalid_i(wvalid_i), .wready_o(wready_g), .wdata_i(wdata_i),
    .rvalid_o(rvalid_g), .rready_i(rready_i), .rdata_o(rdata_g),
    .full_o(full_g), .depth_o(depth_g), .err_o(err_g)
  );
  prim_fifo_gate u_gate (
    .clk_i(clk_i), .rst_ni(rst_ni), .clr_i(clr_i),
    .wvalid_i(wvalid_i), .wready_o(wready_k), .wdata_i(wdata_i),
    .rvalid_o(rvalid_k), .rready_i(rready_i), .rdata_o(rdata_k),
    .full_o(full_k), .depth_o(depth_k), .err_o(err_k)
  );

  assign wready_o = wready_g;
  assign rvalid_o = rvalid_g;
  assign rdata_o = rdata_g;
  assign full_o = full_g;
  assign depth_o = depth_g;
  assign err_o = err_g;

  always @* begin
    if (!f_past_valid) assume(!rst_ni);
    if (f_past_valid) begin
      assert(wready_g == wready_k);
      assert(rvalid_g == rvalid_k);
      assert(rdata_g == rdata_k);
      assert(full_g == full_k);
      assert(depth_g == depth_k);
      assert(err_g == err_k);
`ifdef WITNESS
      cover(wvalid_i && wready_o);
      cover(rvalid_o && rready_i);
      cover(clr_i);
      cover(full_o);
      cover(depth_o == 2'd2);
`endif
    end
  end
endmodule

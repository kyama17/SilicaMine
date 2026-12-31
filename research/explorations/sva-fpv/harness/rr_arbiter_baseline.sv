// Immediate-assertion formal wrapper (baseline property set) for rtl/rr_arbiter.sv.
module rr_baseline_top (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [3:0] req,
  output logic [3:0] grant
);
  logic f_past_valid = 1'b0;
  always_ff @(posedge clk) f_past_valid <= 1'b1;

  logic [3:0] prev_req;
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) prev_req <= 4'b0;
    else        prev_req <= req;
  end

  rr_arbiter #(.N_REQ(4)) dut (
    .clk(clk), .rst_n(rst_n), .req(req), .grant(grant)
  );

  always @* begin
    if (!f_past_valid) assume(!rst_n);
    if (f_past_valid && rst_n) begin
      // B1: one-hot-or-zero grant
      // ID: RR_B1
      assert((grant & (grant - 4'b0001)) == 4'b0000);
      // B2: grant is a subset of the previous request
      // ID: RR_B2
      assert((grant & ~prev_req) == 4'b0000);
      // B3: no spurious grant when previous request was zero
      // ID: RR_B3
      assert((prev_req != 4'b0000) || (grant == 4'b0000));
      // B4: work conservation: nonzero previous request implies a grant
      // ID: RR_B4
      assert((prev_req == 4'b0000) || (grant != 4'b0000));
`ifdef WITNESS
      cover(grant != 4'b0000);
      cover(prev_req == 4'b0000 && grant == 4'b0000);
      cover(prev_req != 4'b0000 && grant != 4'b0000);
`endif
    end
  end
endmodule

// Immediate-assertion formal wrapper (template-generated property set) for rtl/rr_arbiter.sv.
module rr_generated_top (
  input  logic       clk,
  input  logic       rst_n,
  input  logic [3:0] req,
  output logic [3:0] grant
);
  logic f_past_valid = 1'b0;
  always_ff @(posedge clk) f_past_valid <= 1'b1;
  logic prev_rst_n = 1'b0;
  always_ff @(posedge clk) prev_rst_n <= rst_n;

  function automatic [3:0] scan_grant(input logic [1:0] p, input logic [3:0] r);
    integer m;
    integer idx;
    logic found;
    begin
      scan_grant = 4'b0000;
      found = 1'b0;
      for (m = 0; m < 4; m = m + 1) begin
        idx = (p + m) % 4;
        if (!found && r[idx]) begin
          scan_grant[idx] = 1'b1;
          found = 1'b1;
        end
      end
    end
  endfunction

  function automatic [1:0] scan_next_ptr(input logic [1:0] p, input logic [3:0] r);
    integer m;
    integer idx;
    logic found;
    begin
      scan_next_ptr = p;
      found = 1'b0;
      for (m = 0; m < 4; m = m + 1) begin
        idx = (p + m) % 4;
        if (!found && r[idx]) begin
          scan_next_ptr = (idx == 3) ? 2'd0 : idx[1:0] + 2'd1;
          found = 1'b1;
        end
      end
    end
  endfunction

  logic [1:0] mon_ptr;
  logic [3:0] exp_grant;
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      mon_ptr <= 2'd0;
      exp_grant <= 4'b0000;
    end else begin
      exp_grant <= scan_grant(mon_ptr, req);
      mon_ptr <= scan_next_ptr(mon_ptr, req);
    end
  end

  logic [3:0] wait0, wait1, wait2, wait3;
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      wait0 <= 4'd0; wait1 <= 4'd0; wait2 <= 4'd0; wait3 <= 4'd0;
    end else begin
      wait0 <= (req[0] && !grant[0]) ? wait0 + 4'd1 : 4'd0;
      wait1 <= (req[1] && !grant[1]) ? wait1 + 4'd1 : 4'd0;
      wait2 <= (req[2] && !grant[2]) ? wait2 + 4'd1 : 4'd0;
      wait3 <= (req[3] && !grant[3]) ? wait3 + 4'd1 : 4'd0;
    end
  end

  rr_arbiter #(.N_REQ(4)) dut (
    .clk(clk), .rst_n(rst_n), .req(req), .grant(grant)
  );

  always @* begin
    if (!f_past_valid) assume(!rst_n);
    if (f_past_valid && rst_n) begin
      // G1: exact cyclic-priority registered grant against a tracked pointer
      // ID: RR_G1
      assert(grant == exp_grant);
      // G2: bounded fairness (per-request wait bounded)
      // ID: RR_G2_w0
      assert(wait0 <= 4'd6);
      // ID: RR_G2_w1
      assert(wait1 <= 4'd6);
      // ID: RR_G2_w2
      assert(wait2 <= 4'd6);
      // ID: RR_G2_w3
      assert(wait3 <= 4'd6);
      // G3: reset clears registered grant on the first cycle after reset release
      // ID: RR_G3
      assert(!( !prev_rst_n ) || (grant == 4'b0000));
`ifdef WITNESS
      cover(grant != 4'b0000);
      cover(prev_rst_n == 1'b0);
      cover(prev_rst_n == 1'b1 && wait0 != 4'd0);
      cover(prev_rst_n == 1'b1 && wait0 == 4'd0 && req[0]);
`endif
    end
  end
endmodule

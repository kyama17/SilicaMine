// Immediate-assertion formal wrapper (baseline property set) for rtl/sync_fifo.sv.
module fifo_baseline_top (
  input  logic       clk,
  input  logic       rst_n,
  input  logic       in_valid,
  output logic       in_ready,
  input  logic [7:0] in_data,
  output logic       out_valid,
  input  logic       out_ready,
  output logic [7:0] out_data
);
  logic f_past_valid = 1'b0;
  always_ff @(posedge clk) f_past_valid <= 1'b1;
  logic prev_rst_n = 1'b0;
  always_ff @(posedge clk) prev_rst_n <= rst_n;
  logic prev_in_valid, prev_in_ready, prev_out_valid, prev_out_ready;
  logic [7:0] prev_in_data, prev_out_data;
  always_ff @(posedge clk) begin
    prev_in_valid <= in_valid;
    prev_in_ready <= in_ready;
    prev_out_valid <= out_valid;
    prev_out_ready <= out_ready;
    prev_in_data <= in_data;
    prev_out_data <= out_data;
  end

  sync_fifo #(.DEPTH(4), .DATA_W(8)) dut (
    .clk(clk), .rst_n(rst_n),
    .in_valid(in_valid), .in_ready(in_ready), .in_data(in_data),
    .out_valid(out_valid), .out_ready(out_ready), .out_data(out_data)
  );

  always @* begin
    if (!f_past_valid) assume(!rst_n);
    if (f_past_valid && rst_n) begin
      // F1: backpressure keeps out_valid asserted
      if (prev_rst_n && prev_out_valid && !prev_out_ready)
        // ID: FIFO_B1
        assert(out_valid);
      // F2: backpressure keeps out_data stable
      if (prev_rst_n && prev_out_valid && !prev_out_ready)
        // ID: FIFO_B2
        assert(out_data == prev_out_data);
      // F3: reset cycle empties FIFO and leaves it ready
      if (!prev_rst_n)
        // ID: FIFO_B3
        assert(!out_valid && in_ready);
      // F4: an accepted push makes the FIFO non-empty next cycle
      if (prev_rst_n && prev_in_valid && prev_in_ready)
        // ID: FIFO_B4
        assert(out_valid);
      // F5: empty FIFO is always ready
      if (!out_valid)
        // ID: FIFO_B5
        assert(in_ready);
`ifdef WITNESS
      cover(out_valid && in_valid && in_ready);
      cover(out_valid && !out_ready);
      cover(!out_valid && in_ready);
      cover(prev_rst_n == 1'b0);
`endif
    end
  end
endmodule

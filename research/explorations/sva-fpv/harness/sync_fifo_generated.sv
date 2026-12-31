// Immediate-assertion formal wrapper (template-generated property set) for rtl/sync_fifo.sv.
module fifo_generated_top (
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
  logic prev_in_valid, prev_in_ready, prev_out_valid;
  logic [7:0] prev_in_data;
  always_ff @(posedge clk) begin
    prev_in_valid <= in_valid;
    prev_in_ready <= in_ready;
    prev_out_valid <= out_valid;
    prev_in_data <= in_data;
  end

  function automatic [7:0] mon_read(input logic [1:0] a,
                                    input logic [7:0] m0, input logic [7:0] m1,
                                    input logic [7:0] m2, input logic [7:0] m3);
    case (a)
      2'd0: mon_read = m0;
      2'd1: mon_read = m1;
      2'd2: mon_read = m2;
      default: mon_read = m3;
    endcase
  endfunction

  logic [7:0] mon_m0, mon_m1, mon_m2, mon_m3;
  logic [1:0] mon_head, mon_tail;
  logic [2:0] mon_occ;
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      mon_head <= 2'd0;
      mon_tail <= 2'd0;
      mon_occ <= 3'd0;
      mon_m0 <= 8'd0; mon_m1 <= 8'd0; mon_m2 <= 8'd0; mon_m3 <= 8'd0;
    end else begin
      if (in_valid && mon_occ < 3'd4) begin
        case (mon_tail)
          2'd0: mon_m0 <= in_data;
          2'd1: mon_m1 <= in_data;
          2'd2: mon_m2 <= in_data;
          default: mon_m3 <= in_data;
        endcase
        mon_tail <= (mon_tail == 2'd3) ? 2'd0 : mon_tail + 2'd1;
      end
      if (out_ready && mon_occ != 3'd0) begin
        mon_head <= (mon_head == 2'd3) ? 2'd0 : mon_head + 2'd1;
      end
      mon_occ <= mon_occ
        + ((in_valid && mon_occ < 3'd4) ? 3'd1 : 3'd0)
        - ((out_ready && mon_occ != 3'd0) ? 3'd1 : 3'd0);
    end
  end

  sync_fifo #(.DEPTH(4), .DATA_W(8)) dut (
    .clk(clk), .rst_n(rst_n),
    .in_valid(in_valid), .in_ready(in_ready), .in_data(in_data),
    .out_valid(out_valid), .out_ready(out_ready), .out_data(out_data)
  );

  always @* begin
    if (!f_past_valid) assume(!rst_n);
    if (f_past_valid && rst_n) begin
      // G1: write-then-read from empty preserves data and raises out_valid
      if (prev_rst_n && !prev_out_valid && prev_in_valid && prev_in_ready)
        // ID: FIFO_G1
        assert(out_valid && (out_data == prev_in_data));
      // G2: in_ready reflects monitored occupancy below DEPTH
      // ID: FIFO_G2
      assert(in_ready == (mon_occ < 3'd4));
      // G3: out_valid reflects monitored occupancy nonzero
      // ID: FIFO_G3
      assert(out_valid == (mon_occ != 3'd0));
      // G4: head data matches the monitored queue entry
      if (mon_occ != 3'd0)
        // ID: FIFO_G4
        assert(out_data == mon_read(mon_head, mon_m0, mon_m1, mon_m2, mon_m3));
`ifdef WITNESS
      cover(out_valid && in_valid && in_ready);
      cover(out_valid && !out_ready);
      cover(!out_valid && in_ready);
      cover(prev_rst_n == 1'b0);
`endif
    end
  end
endmodule

// Reference RTL corresponding to SilicaMine.Protocol.SyncFifo (`fifoCircuit`).
// Parameterized synchronous FIFO of DEPTH entries with a valid/ready interface.
// The occupancy is tracked explicitly, `in_ready` is deasserted when full and
// `out_valid` is asserted when non-empty, mirroring `fifoInReady`/`fifoOutValid`.
module sync_fifo #(
  parameter int DEPTH  = 4,
  parameter int DATA_W = 32
) (
  input  logic              clk,
  input  logic              rst_n,

  // Upstream interface
  input  logic              in_valid,
  output logic              in_ready,
  input  logic [DATA_W-1:0] in_data,

  // Downstream interface
  output logic              out_valid,
  input  logic              out_ready,
  output logic [DATA_W-1:0] out_data
);

  localparam int PTR_W   = (DEPTH > 1) ? $clog2(DEPTH) : 1;
  localparam int COUNT_W = $clog2(DEPTH + 1);

  logic [DATA_W-1:0] mem [0:DEPTH-1];
  logic [PTR_W-1:0]  head_q, tail_q;
  logic [COUNT_W-1:0] count_q;

  wire push = in_valid & in_ready;
  wire pop  = out_ready & out_valid;

  assign out_valid = (count_q != '0);
  assign in_ready  = (count_q < DEPTH);
  assign out_data  = mem[head_q];

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      head_q  <= '0;
      tail_q  <= '0;
      count_q <= '0;
    end else begin
      if (push) begin
        mem[tail_q] <= in_data;
        tail_q <= (tail_q == PTR_W'(DEPTH - 1)) ? '0 : tail_q + 1'b1;
      end
      if (pop) begin
        head_q <= (head_q == PTR_W'(DEPTH - 1)) ? '0 : head_q + 1'b1;
      end
      unique case ({push, pop})
        2'b10:   count_q <= count_q + 1'b1;
        2'b01:   count_q <= count_q - 1'b1;
        default: count_q <= count_q;
      endcase
    end
  end

endmodule

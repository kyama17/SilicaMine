// Concurrent-SVA form of the FIFO candidate properties (syntax-checked by Verilator).
module sync_fifo_concurrent (
  input logic clk,
  input logic rst_n,
  input logic in_valid,
  input logic in_ready,
  input logic [7:0] in_data,
  input logic out_valid,
  input logic out_ready,
  input logic [7:0] out_data
);
  property p_backpressure_stable;
    @(posedge clk) disable iff (!rst_n)
      ($past(out_valid) && !$past(out_ready) |-> out_valid && $stable(out_data));
  endproperty
  a_backpressure_stable: assert property (p_backpressure_stable);

  property p_push_makes_valid;
    @(posedge clk) disable iff (!rst_n)
      ($past(in_valid) && $past(in_ready) |-> out_valid);
  endproperty
  a_push_makes_valid: assert property (p_push_makes_valid);

  property p_empty_implies_ready;
    @(posedge clk) disable iff (!rst_n) (!out_valid |-> in_ready);
  endproperty
  a_empty_implies_ready: assert property (p_empty_implies_ready);

  property p_write_then_read;
    @(posedge clk) disable iff (!rst_n)
      (!$past(out_valid) && $past(in_valid) && $past(in_ready) |->
        out_valid && out_data == $past(in_data));
  endproperty
  a_write_then_read: assert property (p_write_then_read);
endmodule

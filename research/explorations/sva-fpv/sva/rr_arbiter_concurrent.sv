// Concurrent-SVA form of the arbiter candidate properties (syntax-checked by Verilator).
module rr_arbiter_concurrent (
  input logic clk,
  input logic rst_n,
  input logic [3:0] req,
  input logic [3:0] grant
);
  property p_onehot0;
    @(posedge clk) disable iff (!rst_n) ((grant & (grant - 4'b0001)) == 4'b0000);
  endproperty
  a_onehot0: assert property (p_onehot0);

  property p_grant_subset_prev_req;
    @(posedge clk) disable iff (!rst_n) ((grant & ~$past(req)) == 4'b0000);
  endproperty
  a_grant_subset_prev_req: assert property (p_grant_subset_prev_req);

  property p_no_spurious_grant;
    @(posedge clk) disable iff (!rst_n) ($past(req) == 4'b0000 |-> grant == 4'b0000);
  endproperty
  a_no_spurious_grant: assert property (p_no_spurious_grant);

  property p_work_conserving;
    @(posedge clk) disable iff (!rst_n) ($past(req) != 4'b0000 |-> grant != 4'b0000);
  endproperty
  a_work_conserving: assert property (p_work_conserving);
endmodule

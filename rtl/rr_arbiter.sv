// Reference RTL corresponding to SilicaMine.Protocol.RoundRobinArbiter
// (`arbiterCircuit`). N_REQ requesters, rotating priority pointer, first
// asserted request at or after the pointer wins. The grant vector and the
// updated pointer are registered, matching the `SeqCircuit` model in which the
// output depends only on the state.
module rr_arbiter #(
  parameter int N_REQ = 4
) (
  input  logic             clk,
  input  logic             rst_n,
  input  logic [N_REQ-1:0] req,
  output logic [N_REQ-1:0] grant
);

  localparam int PTR_W = (N_REQ > 1) ? $clog2(N_REQ) : 1;

  logic [PTR_W-1:0]    ptr_q;
  logic [PTR_W-1:0]    ptr_d;
  logic [N_REQ-1:0]    grant_d;

  // Combinational cyclic scan starting at the current pointer.
  always_comb begin
    logic found;
    grant_d = '0;
    ptr_d   = ptr_q;
    found   = 1'b0;
    for (int m = 0; m < N_REQ; m++) begin
      int idx;
      idx = (ptr_q + m) % N_REQ;   // ptr_q is PTR_W bits; the sum is widened
      if (!found && req[idx]) begin
        grant_d[idx] = 1'b1;
        ptr_d        = (idx == N_REQ - 1) ? '0 : PTR_W'(idx + 1);
        found        = 1'b1;
      end
    end
  end

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      ptr_q <= '0;
      grant <= '0;
    end else begin
      ptr_q <= ptr_d;
      grant <= grant_d;
    end
  end

endmodule

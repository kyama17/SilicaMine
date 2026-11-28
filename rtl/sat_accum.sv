// Reference RTL corresponding to SilicaMine.Approx.satAccCircuit
// (`satAcc_step`, `satAcc_error_bound`, `satAcc_no_overflow`).
//
// A synchronous saturating accumulator with valid/ready stall control:
//   * a beat fires exactly when `in_valid && in_ready` (a valid/ready fire);
//   * on a fire the datapath adds the addend `in_data` plus the rounding
//     perturbation `round_pert` produced by the rounding stage, then clamps the
//     sum symmetrically into `[-SAT_MAX, SAT_MAX]`;
//   * a stall (`!fire`) leaves the accumulator completely unchanged, so stalled
//     cycles contribute neither rounding error nor saturation penalty;
//   * the clamp is exactly `satClamp`, i.e. `max (-SAT_MAX) (min SAT_MAX x)`,
//     and its distance from the unclamped value is the overflow penalty
//     `max 0 (|x| - SAT_MAX)`.
//
// `in_ready` is asserted unless the downstream result interface is blocked, so
// the block takes part in the usual valid/ready backpressure protocol.
module sat_accum #(
  parameter int ACC_W = 32,
  // Symmetric saturation bound.  It must satisfy 0 <= SAT_MAX < 2**(ACC_W-1).
  parameter logic signed [ACC_W-1:0] SAT_MAX = 32'sh7FFF_FFFF
) (
  input  logic                    clk,
  input  logic                    rst_n,

  // Upstream interface
  input  logic                    in_valid,
  output logic                    in_ready,
  input  logic signed [ACC_W-1:0] in_data,
  // Rounding perturbation added on this beat (bounded by eps_r in the model).
  input  logic signed [ACC_W-1:0] round_pert,

  // Downstream result interface
  output logic                    out_valid,
  input  logic                    out_ready,
  output logic signed [ACC_W-1:0] out_data,

  // Observability: saturation actually limited the result on this cycle.
  output logic                    sat_hit
);

  // Wide enough to detect overflow of the unclamped sum.
  localparam int SUM_W = ACC_W + 1;

  logic signed [ACC_W-1:0] acc_q;
  logic signed [SUM_W-1:0] sum_ext;
  logic signed [ACC_W-1:0] sum_clamped;

  // A beat fires exactly when both sides of the handshake are asserted.
  logic fire;
  assign fire     = in_valid && in_ready;
  assign in_ready = ~out_valid | out_ready;

  // Unclamped rounded sum, computed in one extra bit.
  assign sum_ext = SUM_W'(acc_q) + SUM_W'(in_data) + SUM_W'(round_pert);

  // Saturating clamp: max (-SAT_MAX) (min SAT_MAX x).
  always_comb begin
    if (sum_ext > SUM_W'(SAT_MAX)) begin
      sum_clamped = SAT_MAX;
    end else if (sum_ext < -SUM_W'(SAT_MAX)) begin
      sum_clamped = -SAT_MAX;
    end else begin
      sum_clamped = sum_ext[ACC_W-1:0];
    end
  end

  // Saturation penalty indicator for this beat (cf. `overflowPenalty`).
  assign sat_hit = fire && (sum_ext > SUM_W'(SAT_MAX) || sum_ext < -SUM_W'(SAT_MAX));

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      acc_q     <= '0;
      out_valid <= 1'b0;
    end else begin
      if (fire) begin
        acc_q     <= sum_clamped;
        out_valid <= 1'b1;
      end else if (out_ready) begin
        // Stall / drain: the accumulator is preserved exactly.
        out_valid <= 1'b0;
      end
    end
  end

  assign out_data = acc_q;

endmodule

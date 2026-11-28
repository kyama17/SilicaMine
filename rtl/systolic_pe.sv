// Reference RTL corresponding to SilicaMine.Approx.approxPE / exactPE.
//
// A parameterized weight-stationary processing element (PE):
//   * the stationary weight is held in `weight_q` and updated only when
//     `weight_load` is asserted;
//   * an activation is accepted when `in_valid && in_ready` (a fire);
//   * on a fire the accumulator receives the truncated product
//     `in_data * weight_q`, while a non-fire (stall) cycle leaves the
//     accumulator unchanged;
//   * the truncated MAC discards the `TRUNC_K` least significant bits of both
//     operands before multiplying, which is the hardware counterpart of the
//     bounded local arithmetic error used in the Lean model.
//
// `in_ready` deasserts while a result is pending and the downstream is not
// ready, so the PE participates in the usual valid/ready backpressure
// protocol.
module systolic_pe #(
  parameter int WIDTH   = 8,
  parameter int ACC_W   = 32,
  parameter int TRUNC_K = 2
) (
  input  logic                     clk,
  input  logic                     rst_n,

  // Stationary-weight load port
  input  logic                     weight_load,
  input  logic signed [WIDTH-1:0]  weight_in,

  // Upstream activation interface
  input  logic                     in_valid,
  output logic                     in_ready,
  input  logic signed [WIDTH-1:0]  in_data,

  // Downstream result interface
  output logic                     out_valid,
  input  logic                     out_ready,
  output logic signed [ACC_W-1:0]  out_data
);

  localparam int KEEP_W   = WIDTH - TRUNC_K;
  localparam int PROD_W   = 2 * KEEP_W;
  localparam int SHIFT_W  = 2 * TRUNC_K;

  logic signed [WIDTH-1:0] weight_q;
  logic signed [ACC_W-1:0] acc_q;

  logic signed [KEEP_W-1:0] a_hi;
  logic signed [KEEP_W-1:0] w_hi;
  logic signed [PROD_W-1:0] prod_hi;
  logic signed [2*WIDTH-1:0] prod_shifted;
  logic signed [ACC_W-1:0]  product_trunc;

  // Truncate the low bits of both operands.
  assign a_hi = in_data[WIDTH-1:TRUNC_K];
  assign w_hi = weight_q[WIDTH-1:TRUNC_K];

  assign prod_hi = a_hi * w_hi;
  assign prod_shifted = (2*WIDTH)'(prod_hi) <<< SHIFT_W;

  // Sign-extend the truncated product to the accumulator width.
  assign product_trunc = ACC_W'(prod_shifted);

  // A beat fires exactly when both sides of the handshake are asserted.
  logic fire;
  assign fire   = in_valid && in_ready;
  assign in_ready = ~out_valid | out_ready;

  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      weight_q  <= '0;
      acc_q     <= '0;
      out_valid <= 1'b0;
    end else begin
      if (weight_load) begin
        weight_q <= weight_in;
      end

      if (fire) begin
        acc_q     <= acc_q + product_trunc;
        out_valid <= 1'b1;
      end else if (out_ready) begin
        out_valid <= 1'b0;
      end
    end
  end

  assign out_data = acc_q;

endmodule

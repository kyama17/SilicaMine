// Reference RTL for SilicaMine.Approx.MXFP8 (`MXBlock`, `mxBlockDot`,
// `mxFactoredDot`, `mxBlockDot_eq_factored`).
//
// A block of BLOCK_K MXFP8 elements is split into a shared E8M0 scale and
// BLOCK_K FP8 E4M3 payloads.  Because the two block scales are powers of two,
// they factor out of the inner dot product exactly:
//
//   sum_i (2^(ea-127) * a_i) * (2^(eb-127) * b_i)
//     = 2^(ea+eb-254) * sum_i a_i * b_i
//
// This unit therefore performs the small inner FP8 dot product first and
// exposes the scale exponent separately, avoiding any wide alignment network.
//
// Numeric representation
//   * Every E4M3 value is an exact integer multiple of 2^-9 (the smallest
//     subnormal is 1/512).  `fp8_e4m3_to_q9` returns that integer, so the
//     inner product is exact in units of 2^-18.
//   * `inner_dot_q18` is the exact inner dot product in 2^-18 units.
//   * `scale_exp` is E = (a_scale - 127) + (b_scale - 127), so the exact
//     block-scaled result is `inner_dot_q18 * 2^(scale_exp - 18)`.
//   * `y` applies that final shift (saturating if the shift leaves the
//     64-bit range) for convenience; `inner_dot_q18` + `scale_exp` is the
//     lossless representation.
//
// The E4M3 NaN pattern (0x7F / 0xFF) is given the finite surrogate magnitude
// 480, matching `fp8ToReal` in SilicaMine.Approx.FP8.

`default_nettype none

module mxfp8_dot #(
  parameter int BLOCK_K = 32
) (
  input  logic [7:0]                 a_scale,
  input  logic [7:0]                 b_scale,
  input  logic [BLOCK_K-1:0][7:0]    a_elems,
  input  logic [BLOCK_K-1:0][7:0]    b_elems,
  output logic signed [63:0]         inner_dot_q18,
  output logic signed [15:0]         scale_exp,
  output logic signed [63:0]         y
);

  // Decode one E4M3 word into an integer number of 2^-9 units.
  //
  //   exponent field 0: subnormal, magnitude = mant                (2^-9 units)
  //   exponent field e: magnitude = (8 + mant) << (e - 1)
  //
  // The latter follows from 2^(e-7) * (1 + mant/8) / 2^-9
  //                          = (8 + mant) * 2^(e-1).
  function automatic logic signed [31:0] fp8_e4m3_to_q9(input logic [7:0] w);
    logic        sign;
    logic [3:0]  expf;
    logic [2:0]  mant;
    logic [31:0] mag;
    begin
      sign = w[7];
      expf = w[6:3];
      mant = w[2:0];
      if (expf == 4'd0)
        mag = {29'd0, mant};
      else
        mag = (32'd8 + {29'd0, mant}) << (expf - 1);
      fp8_e4m3_to_q9 = sign ? -$signed(mag) : $signed(mag);
    end
  endfunction

  logic signed [31:0] a_q9 [BLOCK_K];
  logic signed [31:0] b_q9 [BLOCK_K];
  logic signed [63:0] prod;
  logic signed [63:0] acc;

  always_comb begin
    for (int i = 0; i < BLOCK_K; i++) begin
      a_q9[i] = fp8_e4m3_to_q9(a_elems[i]);
      b_q9[i] = fp8_e4m3_to_q9(b_elems[i]);
    end
  end

  // Inner FP8 dot product, exact in 2^-18 units.  The 64-bit accumulator sets
  // the width of each product, so the signed 32-bit operands are sign-extended
  // before multiplication.
  always_comb begin
    acc = 64'sd0;
    for (int i = 0; i < BLOCK_K; i++) begin
      prod = 64'(a_q9[i]) * 64'(b_q9[i]);
      acc  = acc + prod;
    end
  end

  assign inner_dot_q18 = acc;

  // E = (a_scale - 127) + (b_scale - 127) = a_scale + b_scale - 254.
  assign scale_exp = $signed({8'd0, a_scale}) + $signed({8'd0, b_scale}) - 16'sd254;

  // Convenience real-valued output: inner_dot_q18 * 2^(scale_exp - 18).
  int shift_i;

  always_comb begin
    shift_i = int'(scale_exp) - 18;
    if (shift_i > 63)
      y = acc[63] ? 64'sh8000_0000_0000_0000 : 64'sh7FFF_FFFF_FFFF_FFFF;
    else if (shift_i < -63)
      y = acc[63] ? -64'sd1 : 64'sd0;
    else if (shift_i >= 0)
      y = acc <<< shift_i;
    else
      y = acc >>> (-shift_i);
  end

endmodule

`default_nettype wire

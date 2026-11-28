// Reference RTL for SilicaMine.Arithmetic.Multiplier (`mulAcc`, `mulNat`,
// `mul`, `mul_toNat`, `mul_eq_mul`).
//
// This is a parameterized array multiplier: W partial products, each the
// multiplicand gated by one bit of the multiplier and shifted into position.
// Because `a = sum_i a[i] * 2^i`, the accumulated value is exactly a * b, and
// it fits in 2W bits, matching the Lean `toNat` theorem.  The Lean model is
// the serial (shift-add) form of the same sum: it consumes a's bits from the
// least significant upward, adds the current multiplicand when the bit is
// set, and doubles the multiplicand for the next position.
//
// Numeric contract (per `mul_toNat`):
//   unsigned'(p) == unsigned'(a) * unsigned'(b)      (no truncation)
//
// Synthesis note: the combinational array below is the readable form.  A
// one-multiplier serial implementation is obtained by registering `b_shift`
// and `acc`, and iterating `i`; the datapath is the same recurrence.

module multiplier #(
    parameter int W = 8
) (
    input  logic [W-1:0]   a,
    input  logic [W-1:0]   b,
    output logic [2*W-1:0] p
);

  always_comb begin
    p = '0;
    for (int i = 0; i < W; i++) begin
      if (a[i]) begin
        p = p + ({{W{1'b0}}, b} << i);
      end
    end
  end

endmodule

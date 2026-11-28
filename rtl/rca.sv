// Reference RTL corresponding to SilicaMine.Arithmetic.RippleCarryAdder (`rca`).
module rca #(
  parameter int WIDTH = 8
) (
  input  logic [WIDTH-1:0] a,
  input  logic [WIDTH-1:0] b,
  input  logic             cin,
  output logic [WIDTH-1:0] sum,
  output logic             cout
);

  logic [WIDTH:0] carry;
  assign carry[0] = cin;
  assign cout     = carry[WIDTH];

  genvar i;
  generate
    for (i = 0; i < WIDTH; i++) begin : gen_fa
      logic axb;
      assign axb        = a[i] ^ b[i];
      assign sum[i]     = axb ^ carry[i];
      assign carry[i+1] = (a[i] & b[i]) | (carry[i] & axb);
    end
  endgenerate

endmodule

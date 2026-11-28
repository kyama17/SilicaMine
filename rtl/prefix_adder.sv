// Reference RTL corresponding to SilicaMine.Arithmetic.PrefixAdder (`prefixAdder`).
// Kogge-Stone parallel-prefix adder using the generate/propagate operator
//   (g, p) o (g', p') = (g | (p & g'), p & p')
// where the left operand is the higher (more significant) segment, matching
// `prefixOp` in the Lean development.
module prefix_adder #(
  parameter int WIDTH = 8
) (
  input  logic [WIDTH-1:0] a,
  input  logic [WIDTH-1:0] b,
  input  logic             cin,
  output logic [WIDTH-1:0] sum,
  output logic             cout
);

  localparam int STAGES = (WIDTH > 1) ? $clog2(WIDTH) : 1;

  // g[s][i] / p[s][i]: generate/propagate of the segment ending at bit i
  // after prefix stage s.
  logic [WIDTH-1:0] g [0:STAGES];
  logic [WIDTH-1:0] p [0:STAGES];
  logic [WIDTH-1:0] carry;

  genvar s, i;
  generate
    for (i = 0; i < WIDTH; i++) begin : gen_leaf
      assign g[0][i] = a[i] & b[i];
      assign p[0][i] = a[i] | b[i];
    end

    for (s = 0; s < STAGES; s++) begin : gen_stage
      localparam int DIST = 1 << s;
      for (i = 0; i < WIDTH; i++) begin : gen_bit
        if (i >= DIST) begin : gen_combine
          assign g[s+1][i] = g[s][i] | (p[s][i] & g[s][i-DIST]);
          assign p[s+1][i] = p[s][i] & p[s][i-DIST];
        end else begin : gen_pass
          assign g[s+1][i] = g[s][i];
          assign p[s+1][i] = p[s][i];
        end
      end
    end
  endgenerate

  always_comb begin
    carry[0] = cin;
    for (int j = 1; j < WIDTH; j++) begin
      carry[j] = g[STAGES][j-1] | (p[STAGES][j-1] & cin);
    end
    for (int j = 0; j < WIDTH; j++) begin
      sum[j] = a[j] ^ b[j] ^ carry[j];
    end
  end

  assign cout = g[STAGES][WIDTH-1] | (p[STAGES][WIDTH-1] & cin);

endmodule

// Equivalence miter for prim_count_gold (upstream) vs prim_count_gate (shim).
// Initial state is synchronized by assuming reset is asserted at cycle 0;
// after that all inputs (including clr_i and rst_ni) are unconstrained.
module prim_count_miter #(
  parameter int Width = 2,
  parameter logic [Width-1:0] ResetValue = '0
) (
  input clk_i,
  input rst_ni,
  input clr_i,
  input set_i,
  input [Width-1:0] set_cnt_i,
  input incr_en_i,
  input decr_en_i,
  input [Width-1:0] step_i,
  input commit_i
);
  logic f_past_valid = 1'b0;
  always @(posedge clk_i) f_past_valid <= 1'b1;

  logic [Width-1:0] cnt_gold, cnt_gate, after_gold, after_gate;
  logic err_gold, err_gate;

  prim_count_gold #(.Width(Width), .ResetValue(ResetValue)) u_gold (
    .clk_i(clk_i), .rst_ni(rst_ni), .clr_i(clr_i), .set_i(set_i),
    .set_cnt_i(set_cnt_i), .incr_en_i(incr_en_i), .decr_en_i(decr_en_i),
    .step_i(step_i), .commit_i(commit_i),
    .cnt_o(cnt_gold), .cnt_after_commit_o(after_gold), .err_o(err_gold)
  );
  prim_count_gate #(.Width(Width), .ResetValue(ResetValue)) u_gate (
    .clk_i(clk_i), .rst_ni(rst_ni), .clr_i(clr_i), .set_i(set_i),
    .set_cnt_i(set_cnt_i), .incr_en_i(incr_en_i), .decr_en_i(decr_en_i),
    .step_i(step_i), .commit_i(commit_i),
    .cnt_o(cnt_gate), .cnt_after_commit_o(after_gate), .err_o(err_gate)
  );

  always @* begin
    if (!f_past_valid) assume(!rst_ni);
    assert(cnt_gold == cnt_gate);
    assert(after_gold == after_gate);
    assert(err_gold == err_gate);
  end
endmodule

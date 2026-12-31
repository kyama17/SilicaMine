// Equivalence miter with internal-state observation outputs added identically
// to both verification copies (no logic change to either module). Comparing
// dbg_state_o in addition to the module outputs makes the equivalence property
// inductive over the reachable state after the initial reset.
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
  logic [2*Width:0] dbg_gold, dbg_gate;

  prim_count_gold #(.Width(Width), .ResetValue(ResetValue)) u_gold (
    .clk_i(clk_i), .rst_ni(rst_ni), .clr_i(clr_i), .set_i(set_i),
    .set_cnt_i(set_cnt_i), .incr_en_i(incr_en_i), .decr_en_i(decr_en_i),
    .step_i(step_i), .commit_i(commit_i),
    .cnt_o(cnt_gold), .cnt_after_commit_o(after_gold), .err_o(err_gold),
    .dbg_state_o(dbg_gold)
  );
  prim_count_gate #(.Width(Width), .ResetValue(ResetValue)) u_gate (
    .clk_i(clk_i), .rst_ni(rst_ni), .clr_i(clr_i), .set_i(set_i),
    .set_cnt_i(set_cnt_i), .incr_en_i(incr_en_i), .decr_en_i(decr_en_i),
    .step_i(step_i), .commit_i(commit_i),
    .cnt_o(cnt_gate), .cnt_after_commit_o(after_gate), .err_o(err_gate),
    .dbg_state_o(dbg_gate)
  );

  always @* begin
    if (!f_past_valid) assume(!rst_ni);
    assert(cnt_gold == cnt_gate);
    assert(after_gold == after_gate);
    assert(err_gold == err_gate);
    assert(dbg_gold == dbg_gate);
  end
endmodule

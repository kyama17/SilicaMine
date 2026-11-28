// Self-checking testbench for rtl/rca.sv.
//
// Deterministic corner vectors only (no $random).  Expected values come from
// the Lean specification of `rca`:
//   rca_toNat     sum + cout*2^W = a + b + cin
//   rca_eq_add    sum = (a + b + cin) mod 2^W
//   rca_cout_iff  cout = 1 iff a + b + cin >= 2^W
//
// Runs two instances to exercise both the default width path (WIDTH=8) and an
// explicit parameter override (WIDTH=4).

`timescale 1ns/1ps

module tb_rca;

  int errors = 0;
  int checks = 0;

  // WIDTH = 8 instance
  logic [7:0] a8, b8, s8;
  logic       cin8, cout8;

  // WIDTH = 4 instance (explicit parameter override)
  logic [3:0] a4, b4, s4;
  logic       cin4, cout4;

  rca #(.WIDTH(8)) dut8 (
    .a(a8), .b(b8), .cin(cin8), .sum(s8), .cout(cout8)
  );

  rca #(.WIDTH(4)) dut4 (
    .a(a4), .b(b4), .cin(cin4), .sum(s4), .cout(cout4)
  );

  task automatic check8(input logic [7:0] ta, input logic [7:0] tb,
                        input logic tcin, input logic [7:0] esum,
                        input logic ecout, input string name);
    a8 = ta; b8 = tb; cin8 = tcin;
    #1;
    checks++;
    if (s8 !== esum || cout8 !== ecout) begin
      errors++;
      $display("FAIL rca W=8 %s: %0d + %0d + %0d -> sum=%0d cout=%0d (expected %0d/%0d)",
               name, ta, tb, tcin, s8, cout8, esum, ecout);
    end else begin
      $display("PASS rca W=8 %s: %0d + %0d + %0d = %0d cout=%0d",
               name, ta, tb, tcin, s8, cout8);
    end
  endtask

  task automatic check4(input logic [3:0] ta, input logic [3:0] tb,
                        input logic tcin, input logic [3:0] esum,
                        input logic ecout, input string name);
    a4 = ta; b4 = tb; cin4 = tcin;
    #1;
    checks++;
    if (s4 !== esum || cout4 !== ecout) begin
      errors++;
      $display("FAIL rca W=4 %s: %0d + %0d + %0d -> sum=%0d cout=%0d (expected %0d/%0d)",
               name, ta, tb, tcin, s4, cout4, esum, ecout);
    end else begin
      $display("PASS rca W=4 %s: %0d + %0d + %0d = %0d cout=%0d",
               name, ta, tb, tcin, s4, cout4);
    end
  endtask

  initial begin
    // --- WIDTH = 8 -------------------------------------------------------
    check8(8'd3,   8'd5,   1'b0, 8'd8,   1'b0, "3+5");
    check8(8'd200, 8'd100, 1'b0, 8'd44,  1'b1, "200+100 carry-out");
    check8(8'd3,   8'd5,   1'b1, 8'd9,   1'b0, "carry-in");
    check8(8'd255, 8'd0,   1'b1, 8'd0,   1'b1, "255+0+1 wrap");
    check8(8'd255, 8'd255, 1'b0, 8'd254, 1'b1, "all-ones + all-ones");
    check8(8'd255, 8'd255, 1'b1, 8'd255, 1'b1, "all-ones + all-ones + cin");
    check8(8'd0,   8'd0,   1'b0, 8'd0,   1'b0, "zero");
    check8(8'd127, 8'd128, 1'b0, 8'd255, 1'b0, "no-carry boundary");

    // --- WIDTH = 4 -------------------------------------------------------
    check4(4'd3,  4'd5,  1'b0, 4'd8,  1'b0, "3+5");
    check4(4'd15, 4'd1,  1'b0, 4'd0,  1'b1, "all-ones + 1 wrap");
    check4(4'd15, 4'd15, 1'b0, 4'd14, 1'b1, "all-ones + all-ones");
    check4(4'd10, 4'd5,  1'b1, 4'd0,  1'b1, "carry-in overflow");

    if (errors != 0) begin
      $display("FAIL rca: %0d of %0d checks failed", errors, checks);
      $fatal(1, "rca testbench failed");
    end
    $display("PASS rca: all %0d checks passed", checks);
    $finish;
  end

endmodule

// Self-checking testbench for rtl/prefix_adder.sv.
//
// The same corner vectors used for the ripple-carry adder, because the Lean
// development proves the two structures equivalent:
//   prefixAdder_eq_rca   prefixAdder W a b cin = rca W a b cin
//   prefixAdder_toNat    sum + cout*2^W = a + b + cin
//   prefixAdder_eq_add   sum = (a + b + cin) mod 2^W
//   prefixAdder_cout_iff cout = 1 iff a + b + cin >= 2^W
//
// WIDTH=8 runs three Kogge-Stone stages (STAGES = $clog2(8) = 3); WIDTH=16
// runs four stages and also exercises a non-power-of-two-free deep prefix
// network with the same generate loop.

`timescale 1ns/1ps

module tb_prefix_adder;

  int errors = 0;
  int checks = 0;

  logic [7:0]  a8, b8, s8;
  logic        cin8, cout8;

  logic [15:0] a16, b16, s16;
  logic        cin16, cout16;

  prefix_adder #(.WIDTH(8)) dut8 (
    .a(a8), .b(b8), .cin(cin8), .sum(s8), .cout(cout8)
  );

  prefix_adder #(.WIDTH(16)) dut16 (
    .a(a16), .b(b16), .cin(cin16), .sum(s16), .cout(cout16)
  );

  task automatic check8(input logic [7:0] ta, input logic [7:0] tb,
                        input logic tcin, input logic [7:0] esum,
                        input logic ecout, input string name);
    a8 = ta; b8 = tb; cin8 = tcin;
    #1;
    checks++;
    if (s8 !== esum || cout8 !== ecout) begin
      errors++;
      $display("FAIL prefix_adder W=8 %s: %0d + %0d + %0d -> sum=%0d cout=%0d (expected %0d/%0d)",
               name, ta, tb, tcin, s8, cout8, esum, ecout);
    end else begin
      $display("PASS prefix_adder W=8 %s: %0d + %0d + %0d = %0d cout=%0d",
               name, ta, tb, tcin, s8, cout8);
    end
  endtask

  task automatic check16(input logic [15:0] ta, input logic [15:0] tb,
                         input logic tcin, input logic [15:0] esum,
                         input logic ecout, input string name);
    a16 = ta; b16 = tb; cin16 = tcin;
    #1;
    checks++;
    if (s16 !== esum || cout16 !== ecout) begin
      errors++;
      $display("FAIL prefix_adder W=16 %s: sum=%h cout=%0d (expected %h/%0d)",
               name, s16, cout16, esum, ecout);
    end else begin
      $display("PASS prefix_adder W=16 %s: %h + %h + %0d = %h cout=%0d",
               name, ta, tb, tcin, s16, cout16);
    end
  endtask

  initial begin
    // --- WIDTH = 8 (same vectors as tb_rca) -------------------------------
    check8(8'd3,   8'd5,   1'b0, 8'd8,   1'b0, "3+5");
    check8(8'd200, 8'd100, 1'b0, 8'd44,  1'b1, "200+100 carry-out");
    check8(8'd3,   8'd5,   1'b1, 8'd9,   1'b0, "carry-in");
    check8(8'd255, 8'd0,   1'b1, 8'd0,   1'b1, "255+0+1 wrap");
    check8(8'd255, 8'd255, 1'b0, 8'd254, 1'b1, "all-ones + all-ones");
    check8(8'd255, 8'd255, 1'b1, 8'd255, 1'b1, "all-ones + all-ones + cin");
    check8(8'd0,   8'd0,   1'b0, 8'd0,   1'b0, "zero");
    check8(8'd127, 8'd128, 1'b0, 8'd255, 1'b0, "no-carry boundary");

    // --- WIDTH = 16 (four prefix stages) ----------------------------------
    check16(16'h1234, 16'h4321, 1'b0, 16'h5555, 1'b0, "nibble pattern");
    check16(16'hFFFF, 16'h0001, 1'b0, 16'h0000, 1'b1, "all-ones + 1 wrap");
    check16(16'hFFFF, 16'hFFFF, 1'b1, 16'hFFFF, 1'b1, "all-ones + all-ones + cin");
    check16(16'h8000, 16'h8000, 1'b0, 16'h0000, 1'b1, "top bit carry-out");
    check16(16'h00FF, 16'hFF00, 1'b0, 16'hFFFF, 1'b0, "byte halves");

    if (errors != 0) begin
      $display("FAIL prefix_adder: %0d of %0d checks failed", errors, checks);
      $fatal(1, "prefix_adder testbench failed");
    end
    $display("PASS prefix_adder: all %0d checks passed", checks);
    $finish;
  end

endmodule

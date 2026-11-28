// Self-checking testbench for rtl/multiplier.sv.
//
// Expected products come from the Lean theorem `mul_toNat`:
//   (mul W a b).toNat = a.toNat * b.toNat
// i.e. the 2W-bit output holds the exact unsigned product with no truncation.
// `mul_comm` is also exercised implicitly by the swapped-operator vectors.

`timescale 1ns/1ps

module tb_multiplier;

  int errors = 0;
  int checks = 0;

  logic [3:0] a4, b4;
  logic [7:0] p4;

  logic [7:0]  a8, b8;
  logic [15:0] p8;

  multiplier #(.W(4)) dut4 (
    .a(a4), .b(b4), .p(p4)
  );

  multiplier #(.W(8)) dut8 (
    .a(a8), .b(b8), .p(p8)
  );

  task automatic check4(input logic [3:0] ta, input logic [3:0] tb,
                        input logic [7:0] eprod, input string name);
    a4 = ta; b4 = tb;
    #1;
    checks++;
    if (p4 !== eprod) begin
      errors++;
      $display("FAIL multiplier W=4 %s: %0d * %0d -> %0d (expected %0d)",
               name, ta, tb, p4, eprod);
    end else begin
      $display("PASS multiplier W=4 %s: %0d * %0d = %0d", name, ta, tb, p4);
    end
  endtask

  task automatic check8(input logic [7:0] ta, input logic [7:0] tb,
                        input logic [15:0] eprod, input string name);
    a8 = ta; b8 = tb;
    #1;
    checks++;
    if (p8 !== eprod) begin
      errors++;
      $display("FAIL multiplier W=8 %s: %0d * %0d -> %0d (expected %0d)",
               name, ta, tb, p8, eprod);
    end else begin
      $display("PASS multiplier W=8 %s: %0d * %0d = %0d", name, ta, tb, p8);
    end
  endtask

  initial begin
    // --- WIDTH = 4 --------------------------------------------------------
    check4(4'd2,  4'd5,  8'd10,  "2*5");
    check4(4'd3,  4'd5,  8'd15,  "3*5");
    check4(4'd15, 4'd15, 8'd225, "15*15 full width");
    check4(4'd0,  4'd7,  8'd0,   "zero");
    check4(4'd1,  4'd9,  8'd9,   "one");
    check4(4'd5,  4'd3,  8'd15,  "commuted 3*5");

    // --- WIDTH = 8 --------------------------------------------------------
    check8(8'd2,   8'd5,   16'd10,    "2*5");
    check8(8'd3,   8'd5,   16'd15,    "3*5");
    check8(8'd15,  8'd15,  16'd225,   "15*15");
    check8(8'd200, 8'd100, 16'd20000, "200*100");
    check8(8'd255, 8'd255, 16'd65025, "255*255 full width");
    check8(8'd128, 8'd2,   16'd256,   "128*2 crosses byte");
    check8(8'd0,   8'd255, 16'd0,     "zero");
    check8(8'd100, 8'd200, 16'd20000, "commuted 200*100");

    if (errors != 0) begin
      $display("FAIL multiplier: %0d of %0d checks failed", errors, checks);
      $fatal(1, "multiplier testbench failed");
    end
    $display("PASS multiplier: all %0d checks passed", checks);
    $finish;
  end

endmodule

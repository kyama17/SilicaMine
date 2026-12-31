`timescale 1ns/1ps
module tb_fifo;
  logic clk = 1'b0;
  logic rst_n;
  logic in_valid;
  logic in_ready;
  logic [31:0] in_data;
  logic out_valid;
  logic out_ready;
  logic [31:0] out_data;

  sync_fifo dut (
    .clk(clk), .rst_n(rst_n),
    .in_valid(in_valid), .in_ready(in_ready), .in_data(in_data),
    .out_valid(out_valid), .out_ready(out_ready), .out_data(out_data)
  );

  integer fd, rc, tid, cyc;
  initial begin
    fd = $fopen("stim.txt", "r");
    if (fd == 0) begin
      $display("ERROR open stim.txt");
      $finish;
    end
    while (!$feof(fd)) begin
      rc = $fscanf(fd, "%d %d %b %b %b %b\n", tid, cyc, rst_n, in_valid, out_ready, in_data);
      if (rc == 6) begin
        #1;
        clk = 1'b1;
        #1;
        $display("RES %0d %0d %b %b %b", tid, cyc, in_ready, out_valid, out_data);
        clk = 1'b0;
        #1;
      end
    end
    $fclose(fd);
    $finish;
  end
endmodule

`timescale 1ns/1ps
module tb_arbiter;
  logic clk = 1'b0;
  logic rst_n;
  logic [3:0] req;
  logic [3:0] grant;

  rr_arbiter dut (.clk(clk), .rst_n(rst_n), .req(req), .grant(grant));

  integer fd, rc, tid, cyc;
  initial begin
    fd = $fopen("stim.txt", "r");
    if (fd == 0) begin
      $display("ERROR open stim.txt");
      $finish;
    end
    while (!$feof(fd)) begin
      rc = $fscanf(fd, "%d %d %b %b\n", tid, cyc, rst_n, req);
      if (rc == 4) begin
        #1;
        clk = 1'b1;
        #1;
        $display("RES %0d %0d %b", tid, cyc, grant);
        clk = 1'b0;
        #1;
      end
    end
    $fclose(fd);
    $finish;
  end
endmodule

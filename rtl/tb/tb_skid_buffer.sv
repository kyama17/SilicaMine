// Self-checking testbench for rtl/skid_buffer.sv.
//
// Structural model checked against the Lean `SkidBuffer` transition system:
//   skid_reset_safe          reset -> out_valid=0, in_ready=1
//   skid_zero_bubble_streaming  out_ready always high -> in_ready always high
//   skid_output_stable       out_valid/out_data stable while out_ready=0
//   skid_bounded_occupancy   at most 2 beats buffered
//   skid_data_integrity      no loss, no duplication, FIFO order
//
// The scoreboard below is a golden FIFO: every beat accepted on a in_valid &&
// in_ready handshake is enqueued, every beat retired on an out_valid &&
// out_ready handshake is dequeued and compared with out_data.  A mismatch, a
// pop from an empty queue, or a leftover beat at the end is a failure.

`timescale 1ns/1ps

module tb_skid_buffer;

  localparam int QMAX = 16;

  logic clk = 1'b0;
  logic rst_n, in_valid, in_ready, out_valid, out_ready;
  logic [7:0] in_data, out_data;

  always #5 clk = ~clk;

  skid_buffer #(.DATA_W(8)) dut (
    .clk(clk), .rst_n(rst_n),
    .in_valid(in_valid), .in_ready(in_ready), .in_data(in_data),
    .out_valid(out_valid), .out_ready(out_ready), .out_data(out_data)
  );

  int errors = 0;
  int checks = 0;

  // Golden FIFO
  logic [7:0] q [0:QMAX-1];
  int q_head = 0, q_tail = 0, q_count = 0;
  int pushes = 0, pops = 0;

  task automatic check(input bit cond, input string name);
    checks++;
    if (!cond) begin
      errors++;
      $display("FAIL skid_buffer: %s", name);
    end else begin
      $display("PASS skid_buffer: %s", name);
    end
  endtask

  task automatic tick();
    @(posedge clk);
    #1;
  endtask

  // Called just before a clock edge, with the cycle's stimulus already driven.
  task automatic sample();
    if (out_valid && out_ready) begin
      if (q_count == 0) begin
        errors++;
        $display("FAIL skid_buffer: pop with empty golden queue (out_data=%0d)", out_data);
      end else if (out_data !== q[q_head]) begin
        errors++;
        $display("FAIL skid_buffer: output order/data: got %0d expected %0d",
                 out_data, q[q_head]);
        q_head = (q_head + 1) % QMAX;
        q_count--;
        pops++;
      end else begin
        q_head = (q_head + 1) % QMAX;
        q_count--;
        pops++;
      end
    end
    if (in_valid && in_ready) begin
      if (q_count >= QMAX) begin
        errors++;
        $display("FAIL skid_buffer: golden queue overflow (protocol violation)");
      end else begin
        q[q_tail] = in_data;
        q_tail = (q_tail + 1) % QMAX;
        q_count++;
        pushes++;
      end
    end
  endtask

  logic [7:0] prev;

  initial begin
    rst_n = 1'b0; in_valid = 1'b0; in_data = 8'h00; out_ready = 1'b0;

    // ---- reset ----------------------------------------------------------
    repeat (2) tick();
    check(!out_valid && in_ready, "reset: out_valid=0 and in_ready=1");
    rst_n = 1'b1;
    tick();

    // ---- zero-bubble streaming (out_ready always high) ------------------
    prev = 8'h00;
    for (int i = 0; i < 8; i++) begin
      in_valid = 1'b1; in_data = 8'h20 + i[7:0]; out_ready = 1'b1;
      if (i > 0) begin
        check(out_valid === 1'b1, "streaming: out_valid high every cycle (no bubble)");
        check(out_data === prev, "streaming: out_data is previous input (1-cycle latency)");
        check(in_ready === 1'b1, "streaming: in_ready high every cycle");
      end
      sample();
      prev = in_data;
      tick();
    end
    check(q_count == 1, "streaming: exactly one beat retired late");
    check(out_valid === 1'b1 && out_data === 8'h27, "streaming: last beat at output");

    // ---- backpressure stall ---------------------------------------------
    in_valid = 1'b0; out_ready = 1'b0;
    tick();
    check(out_valid === 1'b1 && out_data === 8'h27, "stall: beat held stable");
    check(in_ready === 1'b1, "stall: in_ready high while skid empty");

    in_valid = 1'b1; in_data = 8'hA5;
    sample();                                   // accepts A5 into skid
    tick();
    check(in_ready === 1'b0, "stall: in_ready drops once skid is occupied");
    check(out_valid === 1'b1 && out_data === 8'h27, "stall: output still stable");
    check(q_count == 2, "stall: second beat accepted into skid");

    in_valid = 1'b1; in_data = 8'h5A;
    sample();                                   // in_ready=0 -> must not accept
    tick();
    check(q_count == 2, "stall: third beat not accepted while skid full");
    check(out_valid === 1'b1 && out_data === 8'h27, "stall: output stable with skid full");
    check(in_ready === 1'b0, "stall: in_ready still low");

    // ---- release: skid entry is promoted, then the last beat enters ------
    in_valid = 1'b0; out_ready = 1'b1;
    sample();                                   // retires 8'h27
    tick();
    check(out_valid === 1'b1 && out_data === 8'hA5, "release: skid promoted to main");
    check(in_ready === 1'b1, "release: in_ready restored");

    in_valid = 1'b1; in_data = 8'h5A; out_ready = 1'b1;
    sample();                                   // retires A5, accepts 5A
    tick();
    check(out_valid === 1'b1 && out_data === 8'h5A, "release: last beat now in main");

    in_valid = 1'b0; out_ready = 1'b1;
    sample();                                   // retires 5A
    tick();
    check(out_valid === 1'b0, "drain: out_valid low when empty");
    check(q_count == 0, "drain: golden queue empty");
    check(pushes == pops, "drain: pushes == pops (no loss / duplication)");

    // ---- asynchronous reset while occupied -------------------------------
    in_valid = 1'b1; in_data = 8'hEE; out_ready = 1'b0;
    sample();
    tick();
    check(out_valid === 1'b1, "occupancy: one beat buffered before reset");
    rst_n = 1'b0;
    #1;
    check(!out_valid && in_ready, "async reset: clears state immediately");
    q_head = 0; q_tail = 0; q_count = 0; pushes = 0; pops = 0;

    if (errors != 0) begin
      $display("FAIL skid_buffer: %0d of %0d checks failed", errors, checks);
      $fatal(1, "skid_buffer testbench failed");
    end
    $display("PASS skid_buffer: all %0d checks passed", checks);
    $finish;
  end

endmodule

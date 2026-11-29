// Self-checking testbench for rtl/sync_fifo.sv, run at two depths.
//
// `tb_sync_fifo` instantiates `tb_sync_fifo_case` at DEPTH=4 and DEPTH=3; both
// golden-scoreboard runs must pass.  DEPTH=3 is the non-power-of-two wrap case
// (PTR_W = 2, comparison wrap at 2), which a truncating pointer model would
// get wrong.
//
// Checked against the Lean `SyncFifo` list model:
//   fifo_reset_safe          reset -> out_valid=0, in_ready=1
//   fifo_outValid_iff        out_valid <=> queue non-empty
//   fifo_bounded_occupancy   occupancy never exceeds DEPTH
//   fifo_data_integrity      no loss, no duplication, exact FIFO order
//   fifo_output_stable       out_valid/out_data stable while out_ready=0
//
// The golden FIFO scoreboard enqueues every accepted beat and dequeues every
// retired beat, comparing against out_data, so ordering and occupancy are
// checked cycle by cycle.

`timescale 1ns/1ps

module tb_sync_fifo_case #(
  parameter int DEPTH  = 4,
  parameter int DATA_W = 8,
  parameter int QMAX   = 16
) (
  output logic done
);

  logic clk = 1'b0;
  logic rst_n, in_valid, in_ready, out_valid, out_ready;
  logic [DATA_W-1:0] in_data, out_data;

  always #5 clk = ~clk;

  sync_fifo #(.DEPTH(DEPTH), .DATA_W(DATA_W)) dut (
    .clk(clk), .rst_n(rst_n),
    .in_valid(in_valid), .in_ready(in_ready), .in_data(in_data),
    .out_valid(out_valid), .out_ready(out_ready), .out_data(out_data)
  );

  string tag;
  int errors = 0;
  int checks = 0;

  logic [DATA_W-1:0] q [0:QMAX-1];
  int q_head = 0, q_tail = 0, q_count = 0;
  int pushes = 0, pops = 0;

  task automatic check(input bit cond, input string name);
    checks++;
    if (!cond) begin
      errors++;
      $display("FAIL %s: %s", tag, name);
    end else begin
      $display("PASS %s: %s", tag, name);
    end
  endtask

  task automatic tick();
    @(posedge clk);
    #1;
  endtask

  task automatic sample();
    if (out_valid && out_ready) begin
      if (q_count == 0) begin
        errors++;
        $display("FAIL %s: pop with empty golden queue (out_data=%0d)", tag, out_data);
      end else if (out_data !== q[q_head]) begin
        errors++;
        $display("FAIL %s: data/order: got %0d expected %0d",
                 tag, out_data, q[q_head]);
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
        $display("FAIL %s: golden queue overflow", tag);
      end else begin
        q[q_tail] = in_data;
        q_tail = (q_tail + 1) % QMAX;
        q_count++;
        pushes++;
      end
    end
  endtask

  task automatic push_beat(input logic [DATA_W-1:0] d);
    in_valid = 1'b1; in_data = d;
    sample();
    tick();
  endtask

  initial begin
    tag = $sformatf("sync_fifo_d%0d", DEPTH);
    done = 1'b0;
    rst_n = 1'b0; in_valid = 1'b0; in_data = '0; out_ready = 1'b0;

    // ---- reset ----------------------------------------------------------
    repeat (2) tick();
    check(!out_valid && in_ready, "reset: out_valid=0 and in_ready=1");
    rst_n = 1'b1;
    tick();

    // ---- fill to depth (downstream stalled) -----------------------------
    out_ready = 1'b0;
    for (int i = 0; i < DEPTH; i++) begin
      check(in_ready === 1'b1, $sformatf("fill: in_ready high at occupancy %0d", i));
      push_beat(8'hA1 + i[7:0]);
      check(q_count == i + 1, $sformatf("fill: accepted beat %0d", i));
    end
    check(in_ready === 1'b0, "fill: in_ready low when full");
    check(out_valid === 1'b1, "fill: out_valid high when non-empty");
    check(out_data === 8'hA1, "fill: head is first accepted beat (FIFO order)");

    // ---- overflow rejection ---------------------------------------------
    in_valid = 1'b1; in_data = 8'h55;
    check(in_ready === 1'b0, "overflow: in_ready low, so the write is rejected");
    sample();                                  // must not enqueue
    tick();
    check(q_count == DEPTH, "overflow: occupancy stays at DEPTH");
    check(pushes == DEPTH, "overflow: no extra push recorded");
    check(out_data === 8'hA1, "overflow: head unchanged");
    in_valid = 1'b0;

    // ---- drain (downstream ready) ---------------------------------------
    out_ready = 1'b1;
    for (int i = 0; i < DEPTH; i++) begin
      check(out_valid === 1'b1, $sformatf("drain: out_valid high before beat %0d", i));
      check(out_data === (8'hA1 + i[7:0]), $sformatf("drain: beat %0d in order", i));
      sample();
      tick();
    end
    check(out_valid === 1'b0, "drain: out_valid low when empty");
    check(in_ready === 1'b1, "drain: in_ready high when empty");
    check(q_count == 0, "drain: golden queue empty");
    check(pushes == pops, "drain: pushes == pops");

    // ---- simultaneous push and pop (occupancy 0 -> 1) -------------------
    out_ready = 1'b0;
    push_beat(8'hB1);
    check(q_count == 1 && out_data === 8'hB1, "push: single beat visible");
    out_ready = 1'b1; in_valid = 1'b1; in_data = 8'hB2;
    sample();                                  // retires B1, accepts B2
    tick();
    check(out_valid === 1'b1 && out_data === 8'hB2, "push+pop: B2 replaces B1");
    in_valid = 1'b0;
    sample();                                  // retires B2
    tick();
    check(out_valid === 1'b0 && q_count == 0, "push+pop: drained, no loss");

    // ---- simultaneous push and pop while full ---------------------------
    out_ready = 1'b0;
    for (int i = 0; i < DEPTH; i++) push_beat(8'hC0 + i[7:0]);
    check(in_ready === 1'b0 && out_data === 8'hC0, "full: stalled at depth");
    out_ready = 1'b1; in_valid = 1'b1; in_data = 8'hF0;
    check(in_ready === 1'b0, "full: in_ready low before pop");
    sample();                                  // retires C0; in_ready=0, no push
    tick();
    check(q_count == DEPTH - 1, "full: one retire, no accept");
    check(out_data === 8'hC1, "full: next head in order");

    // now not full, so push+pop overlap is possible
    in_valid = 1'b1; in_data = 8'hF0;
    check(in_ready === 1'b1, "refill: in_ready high with one free slot");
    sample();                                  // retires C1, accepts F0
    tick();
    check(q_count == DEPTH - 1, "refill: occupancy unchanged by overlap");
    check(out_data === 8'hC2, "refill: head advanced in order");
    in_valid = 1'b0;
    for (int i = 0; i < DEPTH - 1; i++) begin
      sample();
      tick();
    end
    check(q_count == 0 && !out_valid, "refill: drained fully");

    // ---- asynchronous reset mid-stream ----------------------------------
    out_ready = 1'b0;
    push_beat(8'hD1);
    push_beat(8'hD2);
    check(q_count == 2, "reset: two beats buffered before reset");
    rst_n = 1'b0;
    #1;
    check(!out_valid && in_ready, "async reset: empty immediately");
    q_head = 0; q_tail = 0; q_count = 0; pushes = 0; pops = 0;

    if (errors != 0) begin
      $display("FAIL %s: %0d of %0d checks failed", tag, errors, checks);
      $fatal(1, "sync_fifo testbench failed");
    end
    $display("PASS %s: all %0d checks passed", tag, checks);
    done = 1'b1;
  end

endmodule

// ---------------------------------------------------------------------------
// Top: the power-of-two depth and the non-power-of-two depth, concurrently.
// ---------------------------------------------------------------------------
module tb_sync_fifo;

  logic done4, done3;

  tb_sync_fifo_case #(.DEPTH(4), .DATA_W(8), .QMAX(16)) case_depth4 (.done(done4));
  tb_sync_fifo_case #(.DEPTH(3), .DATA_W(8), .QMAX(16)) case_depth3 (.done(done3));

  initial begin
    wait (done4 && done3);
    $display("PASS sync_fifo: DEPTH=4 and DEPTH=3 cases completed");
    $finish;
  end

endmodule

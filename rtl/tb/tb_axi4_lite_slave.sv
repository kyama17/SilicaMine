// Self-checking testbench for rtl/axi4_lite_slave.sv.
//
// Small parameters (ADDR_W = 2, DATA_W = 8) so the whole register file is four
// bytes and every cycle is visible by eye.  The testbench drives the
// unmodified RTL through the canonical write streams of
// SilicaMine/Spec/RtlCost.lean and checks the cycle at which the B response
// appears.
//
// Checked against the Lean `Spec.RtlCost` development:
//   axi_write_cost_eq       AW at u, W at u+c  =>  B valid exactly at u+c+1
//   axi_slave_b_stable      B valid/resp stable while s_bready = 0
//   axi_write_no_const_latency
//                           AW at 3, W at 3+l, spec at 4 is empty; the B cycle
//                           is 4+l, so no constant shift `l` carries the cost
//   writeMem / memNext      write 0xAB then read it back
//
// Cycle convention: after reset the counter is 0 and the DUT is in its initial
// state.  `step` drives the inputs of cycle t, waits for the posedge and
// samples 1 ns later, so the state read after step t is state t+1.  This is
// the index used by `eval`: the B response registered by a commit at cycle u+c
// is visible at index u+c+1.

`timescale 1ns/1ps

module tb_axi4_lite_slave;

  localparam int ADDR_W = 2;
  localparam int DATA_W = 8;

  logic clk = 1'b0;
  always #5 clk = ~clk;

  logic rst_n;

  logic [ADDR_W-1:0] s_awaddr;
  logic [2:0]        s_awprot;
  logic              s_awvalid, s_awready;

  logic [DATA_W-1:0] s_wdata, s_wstrb;
  logic              s_wvalid, s_wready;

  logic [1:0]        s_bresp;
  logic              s_bvalid, s_bready;

  logic [ADDR_W-1:0] s_araddr;
  logic [2:0]        s_arprot;
  logic              s_arvalid, s_arready;

  logic [DATA_W-1:0] s_rdata;
  logic [1:0]        s_rresp;
  logic              s_rvalid, s_rready;

  axi4_lite_slave #(.ADDR_W(ADDR_W), .DATA_W(DATA_W)) dut (
    .clk(clk), .rst_n(rst_n),
    .s_awaddr(s_awaddr), .s_awprot(s_awprot),
    .s_awvalid(s_awvalid), .s_awready(s_awready),
    .s_wdata(s_wdata), .s_wstrb(s_wstrb),
    .s_wvalid(s_wvalid), .s_wready(s_wready),
    .s_bresp(s_bresp), .s_bvalid(s_bvalid), .s_bready(s_bready),
    .s_araddr(s_araddr), .s_arprot(s_arprot),
    .s_arvalid(s_arvalid), .s_arready(s_arready),
    .s_rdata(s_rdata), .s_rresp(s_rresp),
    .s_rvalid(s_rvalid), .s_rready(s_rready)
  );

  int errors = 0;
  int checks = 0;
  int cycles = 0;

  // Per-scenario cycle counts reported in the closing line.
  int used_skew0, used_skew1, used_skew2, used_bp, used_wit, used_wr;

  // Last cycle at which B was observed, and the number of cycles it was high.
  int last_b_cycle = -1;
  int b_hits = 0;

  // Cycle at which B appeared for the no-constant-latency witness, per l.
  int witness_b_cycle [0:2];

  task automatic check(input bit cond, input string name);
    checks++;
    if (!cond) begin
      errors++;
      $display("FAIL axi4_lite: %s", name);
    end else begin
      $display("PASS axi4_lite: %s", name);
    end
  endtask

  task automatic tick();
    @(posedge clk);
    #1;
    cycles++;
  endtask

  // All inputs idle: no write, no read, B always ready.
  task automatic idle_inputs();
    s_awaddr  = '0;
    s_awprot  = '0;
    s_awvalid = 1'b0;
    s_wdata   = '0;
    s_wstrb   = '1;
    s_wvalid  = 1'b0;
    s_bready  = 1'b1;
    s_araddr  = '0;
    s_arprot  = '0;
    s_arvalid = 1'b0;
    s_rready  = 1'b1;
  endtask

  // Drive the write channel for one cycle, leaving the read channel idle.
  task automatic drive_write(input logic awv, input logic wv, input logic br,
                             input logic [ADDR_W-1:0] addr,
                             input logic [DATA_W-1:0] data);
    s_awaddr  = addr;
    s_awprot  = '0;
    s_awvalid = awv;
    s_wdata   = data;
    s_wstrb   = '1;
    s_wvalid  = wv;
    s_bready  = br;
    s_araddr  = '0;
    s_arprot  = '0;
    s_arvalid = 1'b0;
    s_rready  = 1'b1;
  endtask

  task automatic reset_dut();
    rst_n = 1'b0;
    idle_inputs();
    repeat (2) tick();
    rst_n = 1'b1;
    tick();
    // The state after the deassert edge is index 0.
    cycles = 0;
    b_hits = 0;
    last_b_cycle = -1;
  endtask

  // Record s_bvalid after a step; used to locate the unique response cycle.
  task automatic note_b();
    if (s_bvalid === 1'b1) begin
      b_hits++;
      last_b_cycle = cycles;
    end
  endtask

  initial begin
    rst_n = 1'b0;
    idle_inputs();

    // ---- skew c = 0, 1, 2: AW@u, W@u+c, B@u+c+1 -------------------------
    // u = 2 keeps two quiet cycles before the AW beat.
    for (int c = 0; c <= 2; c++) begin
      int u;
      u = 2;
      reset_dut();
      check(s_bvalid === 1'b0, $sformatf("skew c=%0d: B low after reset", c));

      for (int t = 0; t <= u + c + 2; t++) begin
        drive_write(t == u, t == u + c, 1'b1, ADDR_W'(2'h1), DATA_W'(8'h5A));

        // Combinational ready checks before the edge.
        if (t == u) begin
          check(s_awready === 1'b1,
                $sformatf("skew c=%0d: AW accepted at u=%0d (awready=1)", c, u));
        end
        if (t == u + c && c > 0) begin
          check(s_wready === 1'b1,
                $sformatf("skew c=%0d: W accepted at u+c=%0d (wready=1)", c, u + c));
        end
        if (t == u + c && c == 0) begin
          check(s_awready === 1'b1 && s_wready === 1'b1,
                "skew c=0: AW and W accepted in the same cycle");
        end

        tick();
        note_b();

        if (cycles == u + c + 1) begin
          check(s_bvalid === 1'b1,
                $sformatf("skew c=%0d: B valid at u+c+1=%0d", c, u + c + 1));
          check(s_bresp === 2'b00,
                $sformatf("skew c=%0d: B response is OKAY", c));
        end else begin
          check(s_bvalid === 1'b0,
                $sformatf("skew c=%0d: no B at cycle %0d", c, cycles));
        end
      end

      check(b_hits == 1,
            $sformatf("skew c=%0d: B asserted in exactly one cycle", c));
      check(last_b_cycle == u + c + 1,
            $sformatf("skew c=%0d: response cycle is %0d, observed %0d",
                      c, u + c + 1, last_b_cycle));

      if (c == 0) used_skew0 = cycles;
      if (c == 1) used_skew1 = cycles;
      if (c == 2) used_skew2 = cycles;
    end

    // ---- backpressure: hold bready = 0, B must stay stable ---------------
    reset_dut();
    drive_write(1'b1, 1'b1, 1'b0, ADDR_W'(2'h1), DATA_W'(8'h5A));
    tick();                                       // state 1: commit raised B
    check(s_bvalid === 1'b1, "backpressure: B raised after the commit");
    check(s_bresp === 2'b00, "backpressure: B response is OKAY");

    // Keep the response unacknowledged for five more cycles.
    for (int t = 1; t < 6; t++) begin
      drive_write(1'b0, 1'b0, 1'b0, ADDR_W'(2'h1), DATA_W'(8'h5A));
      tick();                                     // states 2..6
      check(s_bvalid === 1'b1,
            $sformatf("backpressure: B held valid at cycle %0d", cycles));
      check(s_bresp === 2'b00,
            $sformatf("backpressure: B response held stable at cycle %0d", cycles));
    end
    // While B is outstanding the slave must not accept a new write.
    check(s_awready === 1'b0 && s_wready === 1'b0,
          "backpressure: awready=wready=0 while B is outstanding");

    drive_write(1'b0, 1'b0, 1'b1, ADDR_W'(2'h1), DATA_W'(8'h5A));
    tick();                                       // state 7: B handshake
    check(s_bvalid === 1'b0, "backpressure: B drops after bready");
    used_bp = cycles;

    // ---- no-constant-latency witness: AW@3, W@3+l -----------------------
    // The specification observes AW.valid && W.valid, which is 0 at cycle 4
    // for every l (AW is only at 3).  The implementation's B lands at 4+l, so
    // the error at t=4 is 1 and the B cycle changes with l.
    for (int l = 0; l <= 2; l++) begin
      reset_dut();
      for (int t = 0; t <= 3 + l + 1; t++) begin
        drive_write(t == 3, t == 3 + l, 1'b1, ADDR_W'(2'h3), DATA_W'(8'hC3));
        if (t == 4) begin
          // axiWriteSpec cycle 4: both beats can never be present.
          check((s_awvalid && s_wvalid) === 1'b0,
                $sformatf("witness l=%0d: spec at cycle 4 is empty", l));
        end
        tick();
        note_b();
        if (cycles == 4 + l) begin
          check(s_bvalid === 1'b1,
                $sformatf("witness l=%0d: B valid at 4+l=%0d", l, 4 + l));
        end
        if (cycles == 3 + l) begin
          check(s_bvalid === 1'b0,
                $sformatf("witness l=%0d: no B at u+c=%0d", l, 3 + l));
        end
      end
      check(last_b_cycle == 4 + l,
            $sformatf("witness l=%0d: response cycle is %0d, observed %0d",
                      l, 4 + l, last_b_cycle));
      check(b_hits == 1,
            $sformatf("witness l=%0d: B asserted in exactly one cycle", l));
      witness_b_cycle[l] = last_b_cycle;
      if (l == 2) used_wit = cycles;
    end

    check(witness_b_cycle[0] == 4 && witness_b_cycle[1] == 5 &&
          witness_b_cycle[2] == 6,
          $sformatf("witness: B cycles %0d/%0d/%0d for l=0/1/2 (not constant)",
                    witness_b_cycle[0], witness_b_cycle[1], witness_b_cycle[2]));

    // ---- write-then-read: write 0xAB, read it back ----------------------
    reset_dut();
    // Write 0xAB to address 1; AW and W together at cycle 0.
    drive_write(1'b1, 1'b1, 1'b1, ADDR_W'(2'h1), DATA_W'(8'hAB));
    tick();                                       // state 1: B valid
    check(s_bvalid === 1'b1, "write: B raised for the 0xAB write");
    check(s_bresp === 2'b00, "write: response is OKAY");
    drive_write(1'b0, 1'b0, 1'b1, ADDR_W'(2'h1), DATA_W'(8'h00));
    tick();                                       // state 2: B cleared
    check(s_bvalid === 1'b0, "write: B cleared after the handshake");

    // Read address 1, hold rready low so R can be inspected.
    s_araddr  = ADDR_W'(2'h1);
    s_arprot  = '0;
    s_arvalid = 1'b1;
    s_rready  = 1'b0;
    s_awvalid = 1'b0;
    s_wvalid  = 1'b0;
    s_bready  = 1'b1;
    check(s_arready === 1'b1, "read: arready=1 with no R outstanding");
    tick();                                       // state 3: R valid
    check(s_rvalid === 1'b1, "read: R valid one cycle after AR");
    check(s_rdata === DATA_W'(8'hAB), "read: R data is the written 0xAB");
    check(s_rresp === 2'b00, "read: response is OKAY");

    s_arvalid = 1'b0;
    s_rready  = 1'b1;
    tick();                                       // state 4: R cleared
    check(s_rvalid === 1'b0, "read: R cleared after the handshake");
    used_wr = cycles;

    // ---- summary --------------------------------------------------------
    if (errors != 0) begin
      $display("FAIL axi4_lite: %0d of %0d checks failed", errors, checks);
      $fatal(1, "axi4_lite testbench failed");
    end
    $display("PASS axi4_lite: all %0d checks passed", checks);
    $display("PASS axi4_lite: cycles used: skew c=0/1/2 = %0d/%0d/%0d, backpressure = %0d, witness = %0d, write+read = %0d",
             used_skew0, used_skew1, used_skew2, used_bp, used_wit, used_wr);
    $finish;
  end

endmodule

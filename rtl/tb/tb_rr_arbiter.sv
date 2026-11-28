// Self-checking testbench for rtl/rr_arbiter.sv.
//
// `grant` and the rotating pointer are registered, matching the Lean
// `SeqCircuit` model: the grant observed in cycle t+1 is computed from the
// pointer state and requests of cycle t.
//
// Checked against the Lean `RoundRobinArbiter` development:
//   arbiter_onehot0          at most one grant bit is set
//   arbiter_grant_implies_req  a grant implies a request on the grant cycle
//   arbiter_work_conserving  a pending request implies a grant next cycle
//   arbiter_starvation_free  (rotation exercised by the two-request sequence)

`timescale 1ns/1ps

module tb_rr_arbiter;

  logic clk = 1'b0;
  always #5 clk = ~clk;

  int errors = 0;
  int checks = 0;

  // N_REQ = 4 instance
  logic       rst_n;
  logic [3:0] req, grant;
  rr_arbiter #(.N_REQ(4)) dut (
    .clk(clk), .rst_n(rst_n), .req(req), .grant(grant)
  );

  // N_REQ = 2 instance (parameter override, PTR_W = 1)
  logic       rst_n2;
  logic [1:0] req2, grant2;
  rr_arbiter #(.N_REQ(2)) dut2 (
    .clk(clk), .rst_n(rst_n2), .req(req2), .grant(grant2)
  );

  task automatic check(input bit cond, input string name);
    checks++;
    if (!cond) begin
      errors++;
      $display("FAIL rr_arbiter: %s", name);
    end else begin
      $display("PASS rr_arbiter: %s", name);
    end
  endtask

  // Drive `treq`, clock once, then check the registered grant.
  task automatic step(input logic [3:0] treq, input logic [3:0] egrant,
                      input string name);
    req = treq;
    @(posedge clk);
    #1;
    checks++;
    if (grant !== egrant) begin
      errors++;
      $display("FAIL rr_arbiter %s: req=%b grant=%b (expected %b)",
               name, treq, grant, egrant);
    end else begin
      $display("PASS rr_arbiter %s: req=%b grant=%b", name, treq, grant);
    end
    // one-hot-or-zero
    if ((grant & (grant - 4'b0001)) !== 4'b0000) begin
      errors++;
      $display("FAIL rr_arbiter %s: grant=%b is not one-hot-or-zero", name, grant);
    end
    // grant only to a requester
    if ((grant & ~treq) !== 4'b0000) begin
      errors++;
      $display("FAIL rr_arbiter %s: grant=%b is not a subset of req=%b",
               name, grant, treq);
    end
    // work conservation: a pending request always yields a grant
    if (treq !== 4'b0000 && grant === 4'b0000) begin
      errors++;
      $display("FAIL rr_arbiter %s: req=%b pending but grant=0 (not work conserving)",
               name, treq);
    end
  endtask

  task automatic step2(input logic [1:0] treq, input logic [1:0] egrant,
                       input string name);
    req2 = treq;
    @(posedge clk);
    #1;
    checks++;
    if (grant2 !== egrant) begin
      errors++;
      $display("FAIL rr_arbiter N=2 %s: req=%b grant=%b (expected %b)",
               name, treq, grant2, egrant);
    end else begin
      $display("PASS rr_arbiter N=2 %s: req=%b grant=%b", name, treq, grant2);
    end
    if ((grant2 & ~treq) !== 2'b00) begin
      errors++;
      $display("FAIL rr_arbiter N=2 %s: grant is not a subset of req", name);
    end
    if (treq !== 2'b00 && grant2 === 2'b00) begin
      errors++;
      $display("FAIL rr_arbiter N=2 %s: pending request but no grant", name);
    end
  endtask

  initial begin
    rst_n = 1'b0; req = 4'b0000;
    rst_n2 = 1'b0; req2 = 2'b00;
    repeat (2) @(posedge clk);
    #1;
    check(grant === 4'b0000, "reset: grant=0");
    check(grant2 === 2'b00, "reset (N=2): grant=0");
    rst_n = 1'b1; rst_n2 = 1'b1;
    @(posedge clk); #1;

    // ---- two-request rotation (pointer 0 -> 1 -> 2 -> 0) ----------------
    step(4'b0011, 4'b0001, "two-req: ptr=0 grants requester 0");
    step(4'b0011, 4'b0010, "two-req: ptr advances, requester 1 wins");
    step(4'b0011, 4'b0001, "two-req: pointer wrapped back to requester 0");
    step(4'b0011, 4'b0010, "two-req: rotation is stable under constant load");

    // ---- second pair of requesters --------------------------------------
    step(4'b1100, 4'b0100, "two-req(2,3): ptr=1 skips idle, grants 2");
    step(4'b1100, 4'b1000, "two-req(2,3): requester 3 wins after 2");
    step(4'b1100, 4'b0100, "two-req(2,3): pointer wraps to requester 2");

    // ---- work conservation / single request ------------------------------
    step(4'b0001, 4'b0001, "single req 0");
    step(4'b1000, 4'b1000, "single req 3");
    step(4'b0010, 4'b0010, "single req 1");
    step(4'b0000, 4'b0000, "no request: no grant");

    // ---- all requesters active ------------------------------------------
    step(4'b1111, 4'b0100, "all-req: priority follows pointer");
    step(4'b1111, 4'b1000, "all-req: requester 3 next");
    step(4'b1111, 4'b0001, "all-req: wraps to requester 0");

    // ---- N_REQ = 2 -------------------------------------------------------
    step2(2'b11, 2'b01, "two ports: pointer 0");
    step2(2'b11, 2'b10, "two ports: pointer 1");
    step2(2'b11, 2'b01, "two ports: pointer wraps");
    step2(2'b10, 2'b10, "two ports: only requester 1");
    step2(2'b01, 2'b01, "two ports: only requester 0");

    // ---- reset while active ---------------------------------------------
    rst_n = 1'b0;
    #1;
    check(grant === 4'b0000, "async reset: grant cleared");

    if (errors != 0) begin
      $display("FAIL rr_arbiter: %0d of %0d checks failed", errors, checks);
      $fatal(1, "rr_arbiter testbench failed");
    end
    $display("PASS rr_arbiter: all %0d checks passed", checks);
    $finish;
  end

endmodule

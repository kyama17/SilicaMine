// Reference RTL corresponding to SilicaMine.Protocol.CdcFifo.
//
// Asynchronous (two-clock) FIFO with Gray-coded pointers and two-flop
// synchronizers, the standard Cummings-style design.  The Lean module models
// the safety argument: consecutive Gray codes differ in one bit
// (`gray_step_oneBit`), a sample that is corrupted in that bit is the old or
// new pointer (`sample_old_or_new`), the decoded sample never runs ahead of
// the true pointer (`sampled_pointer_conservative`), and for an arbitrary
// interleaving of the two clocks the occupancy stays within DEPTH and the
// emitted data is a prefix of the accepted data (`no_overflow`, `pops_prefix`,
// `kth_pop`).
//
// Scope note: the RTL keeps a dual-port memory indexed by the pointers, while
// the Lean model keeps a ghost list of accepted writes.  The RTL is a
// reference implementation and is *not* co-simulated against the model (the
// co-simulation harness drives a single clock).
module cdc_fifo #(
  parameter int DEPTH  = 8,
  parameter int DATA_W = 32
) (
  // Write domain
  input  logic              wclk,
  input  logic              wrst_n,
  input  logic              winc,
  input  logic [DATA_W-1:0] wdata,
  output logic              wfull,

  // Read domain
  input  logic              rclk,
  input  logic              rrst_n,
  input  logic              rinc,
  output logic [DATA_W-1:0] rdata,
  output logic              rempty
);

  localparam int AW = $clog2(DEPTH);          // address width
  localparam int PW = AW + 1;                 // pointer width (wrap bit)

  logic [DATA_W-1:0] mem [0:DEPTH-1];

  logic [PW-1:0] wbin, wgray, wbin_next, wgray_next;
  logic [PW-1:0] rbin, rgray, rbin_next, rgray_next;

  // Gray-coded pointers crossing the domain boundary.
  logic [PW-1:0] wgray_sync1, wgray_sync2;
  logic [PW-1:0] rgray_sync1, rgray_sync2;

  function automatic logic [PW-1:0] bin2gray(input logic [PW-1:0] b);
    bin2gray = b ^ (b >> 1);
  endfunction

  function automatic logic [PW-1:0] gray2bin(input logic [PW-1:0] g);
    integer i;
    begin
      gray2bin[PW-1] = g[PW-1];
      for (i = PW-2; i >= 0; i = i - 1)
        gray2bin[i] = gray2bin[i+1] ^ g[i];
    end
  endfunction

  // ---------------------------------------------------------------------
  // Write domain
  // ---------------------------------------------------------------------
  wire wpush = winc & ~wfull;

  assign wbin_next  = wbin + {{(PW-1){1'b0}}, wpush};
  assign wgray_next = bin2gray(wbin_next);

  // Full when the next write pointer would collide with the synchronized
  // read pointer with the two MSBs inverted (classic async-FIFO test).
  assign wfull = (wgray_next ==
                  {~rgray_sync2[PW-1:PW-2], rgray_sync2[PW-3:0]});

  always_ff @(posedge wclk or negedge wrst_n) begin
    if (!wrst_n) begin
      wbin  <= '0;
      wgray <= '0;
    end else begin
      wbin  <= wbin_next;
      wgray <= wgray_next;
      if (wpush)
        mem[wbin[AW-1:0]] <= wdata;
    end
  end

  always_ff @(posedge wclk or negedge wrst_n) begin
    if (!wrst_n) begin
      rgray_sync1 <= '0;
      rgray_sync2 <= '0;
    end else begin
      rgray_sync1 <= rgray;
      rgray_sync2 <= rgray_sync1;
    end
  end

  // ---------------------------------------------------------------------
  // Read domain
  // ---------------------------------------------------------------------
  wire rpop = rinc & ~rempty;

  assign rbin_next  = rbin + {{(PW-1){1'b0}}, rpop};
  assign rgray_next = bin2gray(rbin_next);

  assign rempty = (rgray_next == wgray_sync2);

  assign rdata = mem[rbin[AW-1:0]];

  always_ff @(posedge rclk or negedge rrst_n) begin
    if (!rrst_n) begin
      rbin  <= '0;
      rgray <= '0;
    end else begin
      rbin  <= rbin_next;
      rgray <= rgray_next;
    end
  end

  always_ff @(posedge rclk or negedge rrst_n) begin
    if (!rrst_n) begin
      wgray_sync1 <= '0;
      wgray_sync2 <= '0;
    end else begin
      wgray_sync1 <= wgray;
      wgray_sync2 <= wgray_sync1;
    end
  end

endmodule

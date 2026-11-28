// Reference RTL corresponding to
// SilicaMine.Protocol.Axi4Lite (`axi4LiteSlaveCircuit`, `AxiSlaveState`,
// `axiStep`).
//
// A parameterized AXI4-Lite register-file slave with:
//   * independent AW and W handshakes, latched until both have arrived,
//   * a single outstanding write response on B,
//   * a single outstanding read transaction AR -> R with one cycle latency,
//   * bit-granular write strobes (`wstrb`), matching `writeMem`.
//
// The model in SilicaMine/Protocol/Axi4Lite.lean represents the register file
// as a total function `BitVec ADDR_W -> BitVec DATA_W`; this RTL realises it as
// a flat array of `2**ADDR_W` words.  See docs/rtl_correspondence.md.

module axi4_lite_slave #(
  parameter int ADDR_W = 8,
  parameter int DATA_W = 32
) (
  input  logic                clk,
  input  logic                rst_n,

  // Write address channel (AW)
  input  logic [ADDR_W-1:0]   s_awaddr,
  input  logic [2:0]          s_awprot,
  input  logic                s_awvalid,
  output logic                s_awready,

  // Write data channel (W)
  input  logic [DATA_W-1:0]   s_wdata,
  input  logic [DATA_W-1:0]   s_wstrb,
  input  logic                s_wvalid,
  output logic                s_wready,

  // Write response channel (B)
  output logic [1:0]          s_bresp,
  output logic                s_bvalid,
  input  logic                s_bready,

  // Read address channel (AR)
  input  logic [ADDR_W-1:0]   s_araddr,
  input  logic [2:0]          s_arprot,
  input  logic                s_arvalid,
  output logic                s_arready,

  // Read data channel (R)
  output logic [DATA_W-1:0]   s_rdata,
  output logic [1:0]          s_rresp,
  output logic                s_rvalid,
  input  logic                s_rready
);

  // AXI4-Lite response encodings (AxiResp).
  localparam logic [1:0] AXI_OKAY   = 2'b00;
  localparam logic [1:0] AXI_EXOKAY = 2'b01;
  localparam logic [1:0] AXI_SLVERR = 2'b10;
  localparam logic [1:0] AXI_DECERR = 2'b11;

  localparam int DEPTH = 1 << ADDR_W;

  // Register file (`AxiSlaveState.mem`).
  logic [DATA_W-1:0] mem [0:DEPTH-1];

  // Pending write address (`awpend`, `awaddr`).
  logic              awpend_q;
  logic [ADDR_W-1:0] awaddr_q;

  // Pending write data (`wpend`, `wdata`, `wstrb`).
  logic              wpend_q;
  logic [DATA_W-1:0] wdata_q;
  logic [DATA_W-1:0] wstrb_q;

  // B response register (`bvalid`, `bresp`).
  logic              bvalid_q;
  logic [1:0]        bresp_q;

  // R response register (`rvalid`, `rdata`, `rresp`).
  logic              rvalid_q;
  logic [DATA_W-1:0] rdata_q;
  logic [1:0]        rresp_q;

  // ---------------------------------------------------------------------
  // Combinational ready / handshake / operand selection
  // (`AxiSlaveState.awready`, `wready`, `arready`, `writeAvailable`,
  //  `writeCommit`, `readAccept`, `wrAddr`, `wrData`, `wrStrb`).
  // ---------------------------------------------------------------------
  assign s_awready = ~awpend_q & ~bvalid_q;
  assign s_wready  = ~wpend_q & ~bvalid_q;
  assign s_arready = ~rvalid_q;

  wire aw_fire = s_awvalid & s_awready;
  wire w_fire  = s_wvalid  & s_wready;
  wire ar_fire = s_arvalid & s_arready;

  wire write_avail  = (awpend_q | aw_fire) & (wpend_q | w_fire);
  wire write_commit = write_avail & ~bvalid_q;

  wire [ADDR_W-1:0] wr_addr = awpend_q ? awaddr_q : s_awaddr;
  wire [DATA_W-1:0] wr_data = wpend_q ? wdata_q : s_wdata;
  wire [DATA_W-1:0] wr_strb = wpend_q ? wstrb_q : s_wstrb;

  // Outputs driven from registered state (`AxiSlaveState.out`).
  assign s_bvalid = bvalid_q;
  assign s_bresp  = bresp_q;
  assign s_rvalid = rvalid_q;
  assign s_rdata  = rdata_q;
  assign s_rresp  = rresp_q;

  // ---------------------------------------------------------------------
  // Sequential state update (`axiStep`)
  // ---------------------------------------------------------------------
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      awpend_q <= 1'b0;
      awaddr_q <= '0;
      wpend_q  <= 1'b0;
      wdata_q  <= '0;
      wstrb_q  <= '0;
      bvalid_q <= 1'b0;
      bresp_q  <= AXI_OKAY;
      rvalid_q <= 1'b0;
      rdata_q  <= '0;
      rresp_q  <= AXI_OKAY;
    end else begin
      // B response: raised by a commit, cleared by a B handshake.
      if (write_commit) begin
        bvalid_q <= 1'b1;
        bresp_q  <= AXI_OKAY;
      end else if (bvalid_q & s_bready) begin
        bvalid_q <= 1'b0;
      end

      // AW capture: cleared on commit, otherwise latched on an AW handshake.
      if (write_commit) begin
        awpend_q <= 1'b0;
      end else if (aw_fire) begin
        awpend_q <= 1'b1;
        awaddr_q <= s_awaddr;
      end

      // W capture: cleared on commit, otherwise latched on a W handshake.
      if (write_commit) begin
        wpend_q <= 1'b0;
      end else if (w_fire) begin
        wpend_q <= 1'b1;
        wdata_q <= s_wdata;
        wstrb_q <= s_wstrb;
      end

      // Register-file bit-strobed write (`memNext`, `writeMem`).
      if (write_commit) begin
        for (int i = 0; i < DATA_W; i++) begin
          if (wr_strb[i]) begin
            mem[wr_addr][i] <= wr_data[i];
          end
        end
      end

      // R response: latched on an AR handshake, cleared by an R handshake.
      if (ar_fire) begin
        rvalid_q <= 1'b1;
        rdata_q  <= mem[s_araddr];
        rresp_q  <= AXI_OKAY;
      end else if (rvalid_q & s_rready) begin
        rvalid_q <= 1'b0;
      end
    end
  end

  // Protection bits are accepted but ignored by this register-file slave.
  logic unused_prot;
  assign unused_prot = ^{s_awprot, s_arprot};

endmodule

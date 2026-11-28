// Reference RTL corresponding to
// SilicaMine.Protocol.TileLinkUL (`tlulSlaveCircuit`, `TLSlaveState`,
// `tlulStep`, `writeMemMasked`).
//
// A parameterized TileLink-UL (Uncached Lightweight) register-file slave with:
//   * Channel A opcodes PutFullData (3'd0), PutPartialData (3'd1), Get (3'd4),
//   * one outstanding transaction: `a_ready` is low while a D response is pending,
//   * Channel D opcodes AccessAck (3'd0) and AccessAckData (3'd1),
//   * `PutFullData` writes the full word (all-ones mask), `PutPartialData` uses
//     the bit-granular `a_mask`,
//   * `Get` returns the addressed word with `AccessAckData`,
//   * a D response is held stable until `d_ready` is asserted.
//
// The model in SilicaMine/Protocol/TileLinkUL.lean represents the register file
// as a total function `BitVec ADDR_W -> BitVec DATA_W`; this RTL realises it as
// a flat array of `2**ADDR_W` words.  `addr_lo` models the total address map of
// the model; the RTL indexes the array with the low `ADDR_W` bits.

module tilelink_ul_slave #(
  parameter int ADDR_W   = 8,
  parameter int DATA_W   = 32,
  parameter int SOURCE_W = 4
) (
  input  logic                  clk,
  input  logic                  rst_n,

  // Channel A (request)
  input  logic [2:0]            a_opcode,
  input  logic [2:0]            a_size,
  input  logic [SOURCE_W-1:0]   a_source,
  input  logic [ADDR_W-1:0]     a_address,
  input  logic [DATA_W-1:0]     a_mask,
  input  logic [DATA_W-1:0]     a_data,
  input  logic                  a_valid,
  output logic                  a_ready,

  // Channel D (response)
  output logic [2:0]            d_opcode,
  output logic [2:0]            d_size,
  output logic [SOURCE_W-1:0]   d_source,
  output logic [DATA_W-1:0]     d_data,
  output logic                  d_denied,
  output logic                  d_valid,
  input  logic                  d_ready
);

  // TileLink-UL opcode encodings.
  localparam logic [2:0] TL_PUT_FULL_DATA    = 3'd0;
  localparam logic [2:0] TL_PUT_PARTIAL_DATA = 3'd1;
  localparam logic [2:0] TL_GET              = 3'd4;
  localparam logic [2:0] TL_ACCESS_ACK       = 3'd0;
  localparam logic [2:0] TL_ACCESS_ACK_DATA  = 3'd1;

  localparam int DEPTH = 1 << ADDR_W;

  // Register file (`TLSlaveState.mem`).
  logic [DATA_W-1:0] mem [0:DEPTH-1];

  // Channel D response register (`dvalid`, `dopcode`, `dsize`, `dsource`,
  // `ddata`, `ddenied`).
  logic              dvalid_q;
  logic [2:0]        dopcode_q;
  logic [2:0]        dsize_q;
  logic [SOURCE_W-1:0] dsource_q;
  logic [DATA_W-1:0] ddata_q;
  logic              ddenied_q;

  // ---------------------------------------------------------------------
  // Combinational ready / handshake / operand selection
  // (`TLSlaveState.aready`, `aAccept`, `writeMask`, `memNext`).
  // ---------------------------------------------------------------------
  assign a_ready = ~dvalid_q;

  wire a_fire = a_valid & a_ready;

  wire is_get        = (a_opcode == TL_GET);
  wire is_put_full   = (a_opcode == TL_PUT_FULL_DATA);
  wire is_put_partial = (a_opcode == TL_PUT_PARTIAL_DATA);
  wire is_put        = is_put_full | is_put_partial;

  // `writeMask`: `PutFullData` forces an all-ones mask.
  wire [DATA_W-1:0] write_mask = is_put_full ? {DATA_W{1'b1}} : a_mask;

  // Outputs driven from registered state (`TLSlaveState.out`).
  assign d_opcode = dopcode_q;
  assign d_size   = dsize_q;
  assign d_source = dsource_q;
  assign d_data   = ddata_q;
  assign d_denied = ddenied_q;
  assign d_valid  = dvalid_q;

  // ---------------------------------------------------------------------
  // Sequential state update (`tlulStep`)
  // ---------------------------------------------------------------------
  always_ff @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      dvalid_q  <= 1'b0;
      dopcode_q <= TL_ACCESS_ACK;
      dsize_q   <= 3'd0;
      dsource_q <= '0;
      ddata_q   <= '0;
      ddenied_q <= 1'b0;
    end else begin
      // Channel D: raised by an accepted request, held until handshake.
      dvalid_q <= a_fire | (dvalid_q & ~d_ready);

      if (a_fire) begin
        dopcode_q <= is_get ? TL_ACCESS_ACK_DATA : TL_ACCESS_ACK;
        dsize_q   <= a_size;
        dsource_q <= a_source;
        ddata_q   <= is_get ? mem[a_address] : ddata_q;
        ddenied_q <= 1'b0;
      end

      // Register-file bit-masked write (`memNext`, `writeMemMasked`).
      if (a_fire & is_put) begin
        for (int i = 0; i < DATA_W; i++) begin
          if (write_mask[i]) begin
            mem[a_address][i] <= a_data[i];
          end
        end
      end
    end
  end

endmodule

module wr_slice_1based(input logic clk, we, d, input logic [1:0] s,
                       input logic [3:1][3:0] din, output logic [3:0] dout);
  logic [1:0][3:1][3:0] m;
  always_ff @(posedge clk) if (we) m[d] <= din;
  assign dout = (s >= 2'd1 && s <= 2'd3) ? m[d][s] : 4'h0;
endmodule

module rd_slice_unpacked_1based(input logic clk, we, d, input logic [1:0] s,
                                input logic [3:0] din, output logic [3:0] dout [2:1]);
  logic [3:0] m [1:0][2:1];
  always_ff @(posedge clk) if (we && (s == 2'd1 || s == 2'd2)) m[d][s] <= din;
  assign dout = m[d];
endmodule

module wr_slice_ascending(input logic clk, we, d, input logic [1:0] s,
                          input logic [0:3][3:0] din, output logic [3:0] dout);
  logic [1:0][0:3][3:0] m;
  always_ff @(posedge clk) if (we) m[d] <= din;
  assign dout = m[d][s];
endmodule

module wr_slice_multidim_nonpow2(input logic clk, we, d, input logic [1:0] a, b,
                                 input logic [2:0][2:0][3:0] din, output logic [3:0] dout);
  logic [1:0][2:0][2:0][3:0] m;
  always_ff @(posedge clk) if (we) m[d] <= din;
  assign dout = (a < 2'd3 && b < 2'd3) ? m[d][a][b] : 4'h0;
endmodule

module subword_1based(input logic clk, we, input logic [3:0] a,
                      input logic [7:0] din, output logic [32:1] dout);
  reg [32:1] m [15:0];
  always_ff @(posedge clk) if (we) m[a][8:1] <= din;
  assign dout = m[a];
endmodule

module row_write_1based(input clk, d, input [2:1] din, output dout);
  logic [1:0][2:1] m;
  always_ff @(posedge clk) m[d] <= din;
  assign dout = m[d][1];
endmodule

module asc_partial(input logic clk, we, input logic [3:0] a, input logic [4:0] j,
                   input logic [7:0] din, output logic [0:31] dout, output logic bit_o);
  logic [0:31] m [15:0];
  always_ff @(posedge clk) if (we) m[a][0:7] <= din;
  assign dout = m[a];
  assign bit_o = m[a][j];
endmodule

module mixed_partial(input logic clk, we, input logic [3:0] a, input logic [2:0] i, input logic [1:0] j,
                     input logic [3:0][3:0] din, output logic bit_o);
  logic [7:0][3:0] m [15:0];
  always_ff @(posedge clk) if (we) m[a][7:4] <= din;
  assign bit_o = m[a][i][j];
endmodule

module neg_idx(input logic clk, we, d, input logic [1:0] s,
               input logic [1:-1][3:0] din, output logic [3:0] dout);
  logic [1:0][1:-1][3:0] m;
  always_ff @(posedge clk) if (we) m[d] <= din;
  assign dout = m[d][$signed(s)];
endmodule

module byte_en_24bit(input logic clk, input logic [2:0] we, input logic [3:0] addr,
                     input logic [23:0] din, output logic [23:0] dout);
  reg [23:0] m [15:0];
  always_ff @(posedge clk) begin
    if (we[0]) m[addr][7:0] <= din[7:0];
    if (we[1]) m[addr][15:8] <= din[15:8];
    if (we[2]) m[addr][23:16] <= din[23:16];
  end
  assign dout = m[addr];
endmodule

module signed_byte_en(input logic clk, we, input logic [3:0] addr,
                      input logic [7:0] din, output logic [15:-16] dout);
  reg [15:-16] m [15:0];
  always_ff @(posedge clk) if (we) m[addr][7:0] <= din;
  assign dout = m[addr];
endmodule

module size1_dim_bit(input logic clk, we, input logic [3:0] a, input logic din, output logic dout);
  logic [0:0] m [15:0];
  always_ff @(posedge clk) if (we) m[a] <= din;
  assign dout = m[a][0];
endmodule

module size1_dim_word(input logic clk, we, input logic [2:0] a, input logic [3:0] din, output logic [3:0] dout);
  logic [1:1][3:0] m [7:0];
  always_ff @(posedge clk) if (we) m[a] <= din;
  assign dout = m[a][1];
endmodule

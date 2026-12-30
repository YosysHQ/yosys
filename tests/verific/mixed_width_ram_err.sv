module top(input clk, we, input [3:0] a, input [3:0] din, output [32:1] dout);
  reg [32:1] m [15:0];
  always @(posedge clk) if (we) m[a][7:4] <= din;
  assign dout = m[a];
endmodule

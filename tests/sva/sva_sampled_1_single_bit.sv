module top (input clk, a, b, input logic x);
	assume property (@(posedge clk) a |=> b);
`ifdef FAIL
	assert property (@(posedge clk) $sampled(x) != x);
`else
	assert property (@(posedge clk) $sampled(x) == x);
	assert property (@(posedge clk) a |-> ##1 $sampled(b));
`endif
endmodule

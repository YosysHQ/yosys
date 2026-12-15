module top (input clk);
	reg [3:0] cyc = 0;
	reg ack = 0;
	always @(posedge clk) begin
		cyc <= cyc + 1;
	end
	always @(posedge clk) if (cyc == 3) ack <= 1; else ack <= 0;
`ifdef FAIL
	assert property (@(posedge clk) 0);
`else
	assert property (@(posedge clk) disable iff ($sampled(cyc) != 3) 1'b1 |=> ack);
`endif
endmodule

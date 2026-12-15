module top (input clk);
	logic[1:0] x = 1; initial x <= 2;
	int cntr = 0;

	always_ff @(posedge clk) begin
		cntr += 1;
		`ifdef FAIL
			assert ($past(x) == 2);
		`else
			assert (x == 2);
			assert (( cntr != 1 ) || ( $past(x) == 1 ));
		`endif
	end
endmodule

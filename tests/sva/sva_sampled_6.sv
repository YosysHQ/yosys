module top (input clk1, input clk2);
`ifdef ERROR // $sampled not supported in immediate asserts
	typedef logic[0:0] cntr_t;
	logic init1 = 0;
	cntr_t cntr1 = 3;
	logic init2 = 0;
	cntr_t cntr2 = 3;

	always_ff @(posedge clk1) begin
		init1 <= 1;
		cntr1 <= cntr1 + 1;
		if (init1) begin
		  assert (cntr_t'(cntr1 + cntr2) == $sampled(cntr_t'(cntr1 + cntr2 + 1)));
	  end
	end

	always_ff @(posedge clk2) begin
		init2 <= 1;
		cntr2 <= cntr2 + 1;
		if (init2) begin
		  assert (cntr_t'(cntr1 + cntr2) == $sampled(cntr_t'(cntr1 + cntr2 + 1)));
	  end
	end

`endif
endmodule

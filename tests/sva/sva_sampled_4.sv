module top (input clk);
    typedef logic cntr_t;
	logic init = 0;
    cntr_t cntr = 3;

	always_ff @(posedge clk) begin
		init <= 1;
		cntr <= cntr + 1;
		if (init) begin
`ifdef ERROR // $sampled unsupported  in immediate assertions
		  assert (cntr == cntr_t'($sampled(cntr) + 1));
`endif
	  end
	end
endmodule

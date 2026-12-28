module top (input clk);
    typedef logic[3:0] cntr_t;
    cntr_t cntr = 3;

	always_ff @(posedge clk) begin
		cntr = cntr + 1;
		pi1: assert (cntr == cntr_t'($sampled(cntr) + 1));
`ifdef FAIL
		pi2: assert (cntr == cntr_t'($sampled(cntr)));
`endif
	end

    pc: assert property (@(posedge clk) (cntr == $sampled(cntr)));
endmodule

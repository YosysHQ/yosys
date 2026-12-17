module top (input clk);
    typedef logic[10:0] cntr_t;
    cntr_t cntr = 3;

	always_ff @(posedge clk) begin
		cntr <= cntr + 1;
`ifdef ERROR // fails due unsupported $sampled in immediate assert
		assert (cntr == cntr_t'($sampled(cntr) + 1));
`endif
	end

`ifndef ERROR
    assert property (@(posedge clk) (cntr == $sampled(cntr)));
`endif
endmodule

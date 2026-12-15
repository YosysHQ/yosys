module top (input clk);
    typedef logic[3:0] cntr_t;
	logic init = 0;
	
    cntr_t cntr = 3;

	always_ff @(posedge clk) begin
	  init <= 1;
	  cntr <= cntr + 1;
`ifdef ERROR // $sampled unsupported in immediate assertions
	  if (!init) begin
		  assert ($sampled(cntr) == 3);
		  assert ($sampled(cntr) == cntr);

		  assert (cntr == $sampled(1 + 2));
		  assert (1'(cntr) != $sampled(1 + 2));
		  assert (3 == $sampled(1 + 2));
	  end
	  if (init) begin
	    assert (cntr == cntr_t'($sampled(cntr + 1)));
	    assert (cntr == $sampled(cntr + 1));
	    assert (cntr == $sampled(cntr) + 1);
	    assert (cntr == $sampled(cntr) + $sampled(1));
	    assert (1'(cntr) == 1'($sampled(cntr) + 1));
	    assert (1'(cntr) == $sampled(1'(cntr + 1)));
	  end
`endif
	end
	// special cases where verific creates a OPER_SVA_SAMPLED with input wire
	// size being not equal to output wire size due to constant paddings
	assert property (@(posedge clk) (cntr_t'(cntr + 1) == $sampled(cntr + 1)));
	// special cases where verific creates a OPER_SVA_SAMPLED where some
	// output bits are not connected to anything
	assert property (@(posedge clk) (cntr_t'(cntr + 1) == cntr + cntr_t'($sampled(1))));
endmodule

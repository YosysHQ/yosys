module top(input clk);
    typedef logic[3:0] cntr_t ;
    cntr_t x = 0, y = 0, sum_ref = 0;

    always @(posedge clk) begin
        sum_ref <= sum_ref + 3;
        x = x + 1;
        y = y + 2;
        a1: assert ($sampled(x + y) == sum_ref);
		a2: assert (cntr_t'(x + y) == cntr_t'(sum_ref + 3));
`ifdef FAIL
		f1: assert ($sampled(x + y) == cntr_t'(sum_ref + 3));
`endif
    end
endmodule

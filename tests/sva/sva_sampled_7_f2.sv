module top(input clk);
  int cyc = 0; 
  reg en = 0;
  logic a;
  always @(posedge clk) begin
	  cyc <= cyc + 1;
	  case (cyc) 
		  0: en <= 0;
		  1: en <= 1;
		  2: en <= 0;
	  endcase
  end
  assign a = en;
  sampled_en dut(.*);
endmodule

module sampled_en(input clk, en, input a);
    reg en_q = 0;
    always @(posedge clk) begin
        en_q = en;
        // if (en_q) p1: assert property (a);
        // if (en  ) p2: assert property (a);
`ifdef FAIL
        // if ($sampled(en_q))
        //     f1: assert property (a);
        f2: assert property (en_q ? a : 1'b1);
        // f3: assert property ($sampled(en_q) ? a : 1'b1);
`endif
    end
endmodule

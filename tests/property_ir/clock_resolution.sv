module top (input clk, input a, b);
    sequence s2; @(posedge clk) a ##2 b; endsequence
    property p2; not s2; endproperty
    ap2: assert property (p2);

    property p3; @(posedge clk) not (a ##2 b); endproperty
    ap3: assert property (p3);

    always @(posedge clk) ap1: assert property (not (a ##2 b));

    clocking primary_clk @(posedge clk);
        property p3; not (a ##2 b); endproperty
    endclocking
    ap3_2: assert property (primary_clk.p3);

    default clocking primary_clk ; // primary clock as defined above
    property p4; (a ##2 b); endproperty
    ap4: assert property (p4);
endmodule

module nesting_always_1 (input a, b, input x);
    property p; @(posedge a) x endproperty

    always @(posedge a) begin
        a_0: assert property (x ##1 x);
        a_1: assert property (x);
        a_2: assert property (@(posedge a) x);
        a_3: assert property (@(posedge b) @(posedge a) x);
        a_4: assert property (p);
        a_5: assert property (@(posedge a) p);
        a_6: assert property (@(posedge b) @(posedge a) p);
    end
endmodule

module nesting_always_2 (input a, b, input x);
    property p; @(posedge a) x endproperty

    always @(posedge b) begin
        ba_0: assert property (x ##1 x);
        ba_1: assert property (x);
        ba_2: assert property (@(posedge a) x);
        ba_3: assert property (@(posedge b) @(posedge a) x);
        ba_4: assert property (p);
        ba_5: assert property (@(posedge a) p);
        ba_6: assert property (@(posedge b) @(posedge a) p);
    end
endmodule

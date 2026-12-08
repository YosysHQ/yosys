module top (input clk, clk1, clk2, input a, b, c, d, e, f);
    sequence s1;
        a ##1 b; // unclocked sequence
    endsequence
    sequence s2;
        c ##1 d; // unclocked sequence
    endsequence

    sequence mult_s;
        @(posedge clk) a ##1 @(posedge clk1) s1 ##1 @(posedge clk2) s2;
    endsequence
    ap_a: assert property (mult_s);

    property mult_p1;
        @(posedge clk) a ##1 @(posedge clk1) s1 ##1 @(posedge clk2) s2;
    endproperty
    ap_b: assert property (mult_p1);

    property mult_p2;
        mult_s;
    endproperty
    ap_c: assert property (mult_p2);

    property mult_p3;
        @(posedge clk) a ##1 @(posedge clk1) s1 |=> @(posedge clk2) s2;
    endproperty
    ap_d: assert property (mult_p3);

    property mult_p6;
        mult_s |=> mult_s;
    endproperty
    ap_e: assert property (mult_p6);

    property mult_p7;
        @(posedge clk) a ##1 b |-> c ##1 @(posedge clk1) d;
    endproperty
    ap_f: assert property (mult_p7);

    property mult_p8;
        @(posedge clk) a ##1 b |->
        if (c)
            (1 |=> @(posedge clk1) d)
        else
            e ##1 @(posedge clk2) f ;
    endproperty
    ap_g: assert property (mult_p8);
endmodule

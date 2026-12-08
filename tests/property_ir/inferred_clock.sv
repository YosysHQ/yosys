module explicit (input a, b, c, input x);
    property p; @(posedge a) x; endproperty
    property q; @(posedge c) p; endproperty
    property r; @(posedge c) @(posedge a) x; endproperty

    always @(posedge a) begin
        a_1: assert property (x);
        a_2: assert property (@(posedge a) x);
    end

    a_3: assert property (@(posedge a) x);
    a_4: assert property (@(posedge b) @(posedge a) x);
    a_5: assert property (@(posedge b) p);
    a_6: assert property (@(posedge b) q);
    a_7: assert property (@(posedge b) @(posedge c) p);
    a_8: assert property (@(posedge b) @(posedge c) @(posedge a) x);
    a_9: assert property (@(posedge b) r);

    always @(posedge b) begin
        ba_1: assert property (@(posedge a) x);
        ba_2: assert property (p);
        ba_3: assert property (q);
        ba_4: assert property (@(posedge c) p);
        ba_5: assert property (@(posedge c) @(posedge a) x);
        ba_6: assert property (r);
        ba_7: assert property (@(posedge b) @(posedge a) x);
        ba_8: assert property (@(posedge b) p);
    end
endmodule

module inferred (input a, b, c, input x);
    property p (clk = $inferred_clock);
        @clk x;
    endproperty
    property q; p(posedge a); endproperty
    property r; @(posedge c) p(posedge a); endproperty

    always @(posedge a) begin
        a_1: assert property (p);
        a_2: assert property (p(posedge a));
    end

    a_3: assert property (p(posedge a));
    a_4: assert property (@(posedge b) p(posedge a));
    a_5: assert property (@(posedge b) @(posedge a) p);
    a_7: assert property (@(posedge b) @(posedge c) p(posedge a));
    a_8: assert property (@(posedge b) @(posedge c) @(posedge a) p(posedge a));
    a_9: assert property (q);
    a_10: assert property (@(posedge b) q);
    a_11: assert property (r);
    a_12: assert property (@(posedge b) r);

    always @(posedge b) begin
        ba_1: assert property (p(posedge a));
        ba_2: assert property (@(posedge a) p);
        ba_3: assert property (@(posedge c) p(posedge a));
        ba_4: assert property (@(posedge c) @(posedge a) p);
        ba_5: assert property (q);
        ba_6: assert property (r);
        ba_7: assert property (@(posedge c) q);
    end
endmodule

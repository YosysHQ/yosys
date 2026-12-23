module top (input clk, input a, b, c);
    property p;
        a ##1 b |-> always(c);
    endproperty
    inline: assert property (@(posedge clk) a ##1 b |-> always(c));
    always @(posedge clk) begin
        ap: assert property (p);
        se: assert property (s_eventually [2:$] a);
    end
endmodule

(* gold_pir_count = 14 *)
module ops (input clk, input a, b, c);
    always @(posedge clk) begin
        // the second check here ensures we are checking literal values
        (* gold_pir_contains_node = {
            "(clk-prop-nexttime 1 (clk-prop-bool b));",
            "~(clk-prop-nexttime 4 (clk-prop-bool b))"} *)
        nt1: assert property (nexttime b);
        (* gold_pir_contains_node = "(clk-prop-nexttime 2 (clk-prop-bool b))" *)
        nt2: assert property (nexttime[2] b);
        (* gold_pir_contains_node = "(clk-prop-strong-nexttime 1 (clk-prop-bool b))" *)
        snt1: assert property (s_nexttime b);
        (* gold_pir_contains_node = "(clk-prop-strong-nexttime 2 (clk-prop-bool b))" *)
        snt2: assert property (s_nexttime[2] b);
        (* gold_pir_contains_node = "(clk-prop-clk-seq (clk-seq-bool c))"*)
        zp0: assert property (##0 c);
        (* gold_pir_contains_node = "(clk-seq-delay (range 1 1) (clk-seq-bool c))"*)
        zp1: assert property (##1 c);
        (* gold_pir_contains_node = "(clk-seq-delay (range 2 2) (clk-seq-bool c))"*)
        zp2: assert property (##2 c);
        (* gold_pir_contains_node = "(clk-seq-fusion (clk-seq-bool a) (clk-seq-bool c))"*)
        ap0: assert property (a ##0 c);
        (* gold_pir_contains_node = "(clk-seq-concat (clk-seq-bool a) (clk-seq-bool c))"*)
        ap1: assert property (a ##1 c);
        (* gold_pir_contains_node = "(clk-seq-concat (clk-seq-bool a) (clk-seq-delay (range 2 2) (clk-seq-bool c)))"*)
        ap2: assert property (a ##2 c);
        (* gold_pir_contains_node = "(clk-prop-overlapped-followed-by (clk-seq-bool a) (clk-prop-bool b))" *)
        fb1: assert property (a #-# b);
        (* gold_pir_contains_node = "(clk-prop-non-overlapped-followed-by (clk-seq-bool a) (clk-prop-bool b))" *)
        fb2: assert property (a #=# b);
        (* gold_pir_contains_node = "(clk-seq-throughout a (clk-seq-bool b))" *)
        to: assert property (a throughout b);
    end
endmodule

(* gold_pir_count = 9 *)
module rep (input clk, input a, b, c);
    always @(posedge clk) begin
        (* gold_pir_contains_node = "(clk-seq-repeat (range 3 3) (clk-seq-bool b))" *)
        ra1: assert property (b [*3]);
        (* gold_pir_contains_node = "(clk-seq-repeat (range 1 3) (clk-seq-bool b))" *)
        ra2: assert property (b [*1:3]);
        (* gold_pir_contains_node = "(clk-seq-repeat (range 3 $) (clk-seq-bool b))" *)
        ra3: assert property (b [*3:$]);
        (* gold_pir_contains_node = "(clk-seq-goto-repeat (range 3 3) b)" *)
        gr1: assert property (b [->3]);
        (* gold_pir_contains_node = "(clk-seq-goto-repeat (range 1 3) b)" *)
        gr2: assert property (b [->1:3]);
        (* gold_pir_contains_node = "(clk-seq-goto-repeat (range 3 $) b)" *)
        gr3: assert property (b [->3:$]);
        (* gold_pir_contains_node = "(clk-seq-nonconsecutive-repeat (range 3 3) b)" *)
        nr1: assert property (b [=3]);
        (* gold_pir_contains_node = "(clk-seq-nonconsecutive-repeat (range 1 3) b)" *)
        nr2: assert property (b [=1:3]);
        (* gold_pir_contains_node = "(clk-seq-nonconsecutive-repeat (range 3 $) b)" *)
        nr3: assert property (b [=3:$]);
    end
endmodule

(* gold_pir_count = 2 *)
module ite (input clk, input a, b, c);
    property p;
        @(posedge clk)
            if (a)
                b ##1 c
            else
                c ##1 b;
    endproperty

    (* gold_pir_contains_sexpr = "clk-prop-if-else" *)
    assert property (p);

    property q;
        @(posedge clk)
            if (a)
                b ##1 c
    endproperty

    (* gold_pir_contains_sexpr = "clk-prop-if" *)
    assert property (q);
endmodule

module nested (input clk, input a, b, c);
    sequence p;
        a ##1 b;
    endsequence
    sequence q;
        p ##1 c;
    endsequence
    ap: assert property (@(posedge clk) q);
endmodule

// module immediate (input clk, input a);
//     always @(posedge clk) begin
//         assert (a);
//     end
// endmodule

module sampled_val (input clk, input a, b);
    always @(posedge clk) begin
        assert property ($rose(a) |=> b);
    end
endmodule

module submod (input clk, input a, b, c);
    property p;
        a ##1 b |-> always(c);
    endproperty

    inner: assert property (@(posedge clk) p);
endmodule

module mod (input clk, input a, b, c);
    property p;
        a |-> s_eventually [1:2] b;
    endproperty

    submod sub (clk, a, b, c);

    outer: assert property (@(posedge clk) p);
endmodule

module flopped (input clk, input d);
    reg q;
    always @(posedge clk)
        q <= d;

    default clocking @(posedge clk); endclocking
    ra: assert property ($rose(d) |=> q);
    fa: assert property ($fell(d) |=> !q);
endmodule

(* gold_pir_count = 4 *)
module binops (input clk, input a, b, c);
    property q;
        b |-> c;
    endproperty

    sequence s;
        a ##[2:4] b;
    endsequence

    sequence t;
        s or c[*1:3];
    endsequence

    sequence t2;
        s and c[*1:3];
    endsequence

    always @(posedge clk) begin
        (* gold_pir_contains_sexpr = "clk-prop-or" *)
        assert property ((a #-# b) or not q);
        (* gold_pir_contains_sexpr = "clk-prop-and" *)
        assert property ((a #-# b) and not q);
        (* gold_pir_contains_sexpr = "clk-seq-or" *)
        assert property (a && b throughout t);
        (* gold_pir_contains_sexpr = "clk-seq-and" *)
        assert property (a && b throughout t2);
    end
endmodule

module restrict_prop (input clk, input a, b, c);
    always @(posedge clk) begin
        restrict property (a |=> b);
        assert property (b ##1 c);
    end
endmodule

module multi_clk (input clk_a, clk_b, input c, d, e);
    property prop_a;
        @(posedge clk_a) c ##1 d;
    endproperty
    property prop_b;
        @(negedge clk_b) d ##1 e;
    endproperty
    assert property(prop_a and prop_b);
endmodule

module clock_ctrl (input a, b, c, d, input x, y);
    sequence seq;
        x ##1 y;
    endsequence

    a1: assert property (@(posedge a) seq);
    a2: assert property (@(negedge b) seq);
    a3: assert property (@(edge c) seq);
    a4: assert property (@(posedge a, negedge b) seq);
    a5: assert property (@(posedge c or negedge c) seq);
    a6: assert property (@(posedge c iff d) seq);
    a7: assert property (@(d) seq);
    a8: assert property (@(posedge a, d) seq);
endmodule

module clock_ctrl_nested (input clk, a, b, c, d, input x, y);
    sequence seq;
        x ##1 y;
    endsequence

    property p1; @(posedge a) seq; endproperty
    property p2; @(negedge b) seq; endproperty
    property p3; @(edge c) seq; endproperty
    property p4; @(posedge a, negedge b) seq; endproperty
    property p5; @(posedge c or negedge c) seq; endproperty
    property p6; @(posedge c iff d) seq; endproperty
    property p7; @(d) seq; endproperty
    property p8; @(posedge a, d) seq; endproperty

    // clk should be on the :enable
    always @(posedge clk) begin
        ap1: assert property (p1);
        ap2: assert property (p2);
        ap3: assert property (p3);
        ap4: assert property (p4);
        ap5: assert property (p5);
        ap6: assert property (p6);
        ap7: assert property (p7);
        ap8: assert property (p8);
    end

    // various clocks that should be on the :enable
    always @(posedge a)
        ac1: assert property (@(posedge clk) seq);
    always @(negedge b)
        ac2: assert property (@(posedge clk) seq);
    always @(edge c)
        ac3: assert property (@(posedge clk) seq);
    always @(posedge a, negedge b)
        ac4: assert property (@(posedge clk) seq);
    always @(posedge c or negedge c)
        ac5: assert property (@(posedge clk) seq);
    always @(posedge c iff d)
        ac6: assert property (@(posedge clk) seq);
    always @(d)
        ac7: assert property (@(posedge clk) seq);
    always @(posedge a, d)
        ac8: assert property (@(posedge clk) seq);

    // clk can be ignored (not on the :enable)
    a1: assert property (@(posedge clk) p1);
    a2: assert property (@(posedge clk) p2);
    a3: assert property (@(posedge clk) p3);
    a4: assert property (@(posedge clk) p4);
    a5: assert property (@(posedge clk) p5);
    a6: assert property (@(posedge clk) p6);
    a7: assert property (@(posedge clk) p7);
    a8: assert property (@(posedge clk) p8);
endmodule

module recursive (input clk, input p);
    property check_p;
        p and (1'b1 |=> check_p);
    endproperty

    assert property (@(posedge clk) check_p);
endmodule

module mutual_recursive (input clk, input s1, s2, p1, p2);
    property check_p1;
        s1 |-> (p1 and (1'b1 |=> check_p2));
    endproperty
    property check_p2;
        s2 |-> (p2 and (1'b1 |=> check_p1));
    endproperty

    ap1: assert property (@(posedge clk) check_p1);
endmodule

module non_recursive_ref (input clk, input a, b, c);
    property p;
        a ##1 b;
    endproperty
    always @(posedge clk) begin
        assert property(p and (c |-> p));
    end
endmodule

module global_clocking (input clk, input a, b);
    global clocking gclk @(posedge clk); endclocking
    assert property (@($global_clock) a |-> b);
endmodule

module gclk_attr (input a, b);
    (* gclk *) reg clk;
    assert property (@(clk) a |-> b);
endmodule

(* gold_pir_count = 1 *)
module clocked_disable (input clk, input a, b, c);
    property prop;
        @(posedge clk) a |-> ##1 b;
    endproperty;

    (* gold_pir_disable = "c" *)
    outer: assert property (disable iff (c) prop);

    property prop2;
        disable iff (c) b #-# a;
    endproperty

    // TODO
    // (* gold_pir_disable = "c" *)
    // inner: assert property (@(posedge clk) prop);
endmodule

module clocked_outer (input clk_i, clk_o, input a);
    // These should be the same (assert a clocked by clk_i)
    always @(posedge clk_i)
        single_1: assert property (a);
    single_2: assert property (@(posedge clk_i) a);

    // These two are semantically different and should not be the same
    always @(posedge clk_o) begin
        double_1: assert property (@(posedge clk_i) a);
    end
    double_2: assert property (@(posedge clk_o) @(posedge clk_i) a);
endmodule

(* gold_pir_count = 3 *)
module default_disable (input clk, rst, input a, b, c);
    default clocking @(posedge clk); endclocking
    default disable iff (rst);
    property prop;
        a |-> ##1 b;
    endproperty;

    property prop2;
        disable iff (c) b and ##1 a;
    endproperty

    (* gold_pir_disable = "rst" *)
    none: assert property (prop);
    (* gold_pir_disable = "c" *)
    inner: assert property (prop2);
    (* gold_pir_disable = "c" *)
    outer: assert property (disable iff (c) prop);
endmodule

module clock_enable (input clk, ce, rst, input a);
    ap: assert property (@(posedge clk) a);
    ap_d: assert property (@(posedge clk) disable iff (rst) a);

    ap_ce: assert property (@(posedge clk iff ce) a);
    ap_ce_d: assert property (@(posedge clk iff ce) disable iff (rst) a);

    ap_nce: assert property (@(posedge clk iff !ce) a);
    ap_nce_d: assert property (@(posedge clk iff !ce) disable iff (rst) a);

    always @(posedge clk) begin
        c_ap: assert property (a);
        c_ap_d: assert property (disable iff (rst) a);

        if (ce) begin
            c_ap_ce: assert property (a);
            c_ap_ce_d: assert property (disable iff (rst) a);
        end else begin
            c_ap_nce: assert property (a);
            c_ap_nce_d: assert property (disable iff (rst) a);
        end

        // this produces the same netlist as c_ap_ce, but it's probably fine?
        c_edge: assert property (ce ? a : 1'b1);
    end
endmodule

// TODO vacuity (currently unsupported in Verific?)
module vacuity (input clk, input a);
    always @(posedge clk) begin
        ap_default: assert property (a);
        $assertnonvacuouson();
        ap_on: assert property (a);
        $assertnonvacuousoff();
        ap_off: assert property (a);
    end
endmodule

module parametric_prop (input clk, input a, b, c);
    property check(p, q);
        p and q;
    endproperty;

    always @(posedge clk) begin
        ab: assert property (check(a, b));
        bc: assert property (check(b, c));
    end
endmodule

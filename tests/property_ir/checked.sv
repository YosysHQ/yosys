(* gold_pir_count = 4 *)
module declares (input clk, input a, b);
    always @(posedge clk) begin
        (* gold_pir_contains_sexpr = "document" *) // implicit in evaluating the other checks
        (* gold_pir_defs = "named" *) // should this be forced?
        named: assert property (a);

        (* gold_pir_signals = "clk,a" *)
        assert property (a);
    end

    (* gold_pir_signals = "clk,b" *)
    assert property (@(posedge clk) b);
endmodule

(* gold_pir_count = 4 *)
module properties (input clk, input a);
    always @(posedge clk) begin
        (* gold_pir_directive = "assert-property" *)
        assert property (a);

        (* gold_pir_directive = "assume-property" *)
        assume property (a);

        (* gold_pir_directive = "cover-property" *) // could this equally be cover-sequence?
        cover property (a);

        (* gold_pir_directive = "restrict-property" *)
        restrict property (a);
    end
endmodule

(* gold_pir_count = 2 *)
module scope (input clk, input a);
    initial begin
        (* gold_pir_scope = "initial" *)
        ia: assert property (@(posedge clk) a);
    end

    (* gold_pir_scope = "always" *)
    aa: assert property (@(posedge clk) a);
endmodule

(* gold_pir_count = 4 *)
module enables (input clk, en, input a);
    always @(posedge clk) begin
        (* gold_pir_enable = "(rising-gclk clk (constant false))" *)
        assert property (@(posedge clk) a);

        if (en) begin
            (* gold_pir_enable = "(and (rising-gclk clk (constant false)) en)" *)
            assert property (@(posedge clk) a);

            // TODO
            // (* gold_pir_enable = "(and (rising-gclk clk (constant false)) en)" *)
            // assert property (a);
        end
    end

    // should we check this is the first child of a 'clk-prop-clocked'?
    (* gold_pir_contains_node = "(and (rising-gclk clk (constant false)) en)" *)
    (* gold_pir_enable = "" *)
    assert property (@(posedge clk iff en) a);
endmodule

(* gold_pir_count = 2 *)
module disables (input clk, rst, input a);
    (* gold_pir_disable = "rst" *)
    assert property (@(posedge clk) disable iff (rst) a);

    (* gold_pir_disable = "" *)
    assert property (@(posedge clk) a);
endmodule

(* gold_pir_count = 6 *)
module full_checks (input clk, en, rst, input a);
    initial begin
        (* gold_pir = {
            "(document (declare-input clk) (declare-input a)",
            "  (declare ia (clk-prop-clocked (rising-gclk clk (constant false)) (clk-prop-bool a)))",
            "  (assert-property ia :evaluation-scope initial))"
        } *)
        ia: assert property (@(posedge clk) a);

        (* gold_pir = {
            "(document (declare-input clk) (declare-input a)",
            "  (declare ic (clk-prop-clocked (rising-gclk clk (constant false)) (clk-prop-bool a)))",
            "  (cover-property ic :evaluation-scope initial))"
        } *)
        ic: cover property (@(posedge clk) a);
    end

    /* clocked initial block currently unsupported */
    // initial @(posedge clk) begin
    //     (* gold_pir = {
    //         "(document (declare-input clk) (declare-input a)",
    //         "  (declare clk_ia (clk-prop-clocked (rising-gclk clk (constant false)) (clk-prop-bool a)))",
    //         "  (assert-property clk_ia :evaluation-scope initial))"
    //     } *)
    //     clk_ia: assert property(a);
    // end

    (* gold_pir = {
        "(document (declare-input clk) (declare-input a)",
        "  (declare aa (clk-prop-clocked (rising-gclk clk (constant false)) (clk-prop-bool a)))",
        "  (assert-property aa :evaluation-scope always))"
    } *)
    aa: assert property (@(posedge clk) a);

    always @(posedge clk) begin
        if (en) begin
            (* gold_pir = {
                "(document (declare-input clk) (declare-input en) (declare-input a)",
                "  (declare ea (clk-prop-clocked (rising-gclk clk (constant false)) (clk-prop-bool a)))",
                "  (assert-property ea :evaluation-scope always :enable (and (rising-gclk clk (constant false)) en)))"
            } *)
            ea: assert property (@(posedge clk) a);
        end
    end

    (* gold_pir = {
        "(document (declare-input clk) (declare-input en) (declare-input a)",
        "  (declare ca (clk-prop-clocked (and (rising-gclk clk (constant false)) en) (clk-prop-bool a)))",
        "  (assert-property ca :evaluation-scope always))"
    } *)
    ca: assert property (@(posedge clk iff en) a);

    (* gold_pir = {
        "(document (declare-input clk) (declare-input rst) (declare-input a)",
        "  (declare da (clk-prop-clocked (rising-gclk clk (constant false)) (clk-prop-bool a)))",
        "  (assert-property da :evaluation-scope always :disable-iff rst))"
    } *)
    da: assert property (@(posedge clk) disable iff (rst) a);
endmodule

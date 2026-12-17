(* gold_pir_count = 5 *)
module declares (input clk, input a, b);
    always @(posedge clk) begin
        (* gold_pir_contains = "document" *)
        assert property (a);

        (* gold_pir_contains = "declare-input clk" *)
        assert property (a);

        (* gold_pir_contains = "declare-input a" *)
        assert property (a);

        (* gold_pir_contains = "declare named" *)
        named: assert property (a);

        (* gold_pir_not_contains = "declare-input a" *)
        assert property (b);
    end
endmodule

(* gold_pir_count = 2 *)
module properties (input clk, input a);
    always @(posedge clk) begin
        (* gold_pir_contains = "assert-property a1" *)
        a1: assert property (a);

        (* gold_pir_contains = "cover-property a2" *)
        a2: cover property (a);
    end
endmodule

(* gold_pir_count = 2 *)
module scope (input clk, input a);
    initial begin
        (* gold_pir_contains = ":evaluation-scope initial" *)
        ia: assert property (@(posedge clk) a);
    end

    (* gold_pir_contains = ":evaluation-scope always" *)
    aa: assert property (@(posedge clk) a);
endmodule

(* gold_pir_count = 5 *)
module enables (input clk, en, input a);
    always @(posedge clk) begin
        (* gold_pir_contains = ":enable" *)
        assert property (@(posedge clk) a);

        (* gold_pir_contains = ":enable (rising-gclk clk (constant false))" *)
        assert property (@(posedge clk) a);

        if (en) begin
            (* gold_pir_contains = ":enable (and (rising-gclk clk (constant false)) en)" *)
            assert property (@(posedge clk) a);

            // TODO
            // (* gold_pir_contains = ":enable (and (rising-gclk clk (constant false)) en)" *)
            // assert property (a);
        end
    end

    (* gold_pir_contains = "(clk-prop-clocked (and (rising-gclk clk (constant false)) en)" *)
    assert property (@(posedge clk iff en) a);

    (* gold_pir_not_contains = ":enable" *)
    assert property (@(posedge clk iff en) a);
endmodule

(* gold_pir_count = 2 *)
module disables (input clk, rst, input a);
    (* gold_pir_contains = ":disable-iff rst" *)
    assert property (@(posedge clk) disable iff (rst) a);

    (* gold_pir_not_contains = ":disable-iff" *)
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

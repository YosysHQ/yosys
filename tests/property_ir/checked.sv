(* gold_pir_count = 3 *)
module scope (input clk, en, rst, input a);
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
endmodule

(* gold_pir_count = 2 *)
module enables (input clk, en, rst, input a);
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
endmodule

(* gold_pir_count = 1 *)
module disables (input clk, en, rst, input a);
    (* gold_pir = {
        "(document (declare-input clk) (declare-input rst) (declare-input a)",
        "  (declare da (clk-prop-clocked (rising-gclk clk (constant false)) (clk-prop-bool a)))",
        "  (assert-property da :evaluation-scope always :disable-iff rst))"
    } *)
    da: assert property (@(posedge clk) disable iff (rst) a);
endmodule

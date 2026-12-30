module lhs_concat_dynamic_nba (
    input clk, en, override_write,
    input [10:0] data,
    output state_ok,
    output read_ok
);
    reg [3:0] v = 0, expected_v = 0;
    reg [1:0] idx = 0, expected_idx = 0;
    reg q = 0, expected_q = 0;
    reg [6:0] observed = 0, expected_observed = 0;

    always @(posedge clk) begin
        {v[3], q} <= data[10:9];
        if (en)
            {{v[2], q}, {v[idx[0]], idx}} <= data[8:4];
        observed <= {v, idx, q};
        if (override_write) begin
            idx <= data[3:2];
            v[1] <= data[1];
        end
    end

    always @(posedge clk) begin
        expected_v[3] <= data[10];
        expected_q <= data[9];
        if (en) begin
            expected_v[2] <= data[8];
            expected_q <= data[7];
            if (expected_idx[0])
                expected_v[1] <= data[6];
            else
                expected_v[0] <= data[6];
            expected_idx <= data[5:4];
        end
        expected_observed <= {expected_v, expected_idx, expected_q};
        if (override_write) begin
            expected_idx <= data[3:2];
            expected_v[1] <= data[1];
        end
    end

    assign state_ok = {v, idx, q} == {expected_v, expected_idx, expected_q};
    assign read_ok = observed == expected_observed;
endmodule

module lhs_concat_dynamic_nba_memory (
    input clk, addr, sel,
    input [3:0] data,
    output memory_ok
);
    reg [3:0] words [0:1];
    reg [3:0] expected_words [0:1];
    reg [1:0] echo = 0, expected_echo = 0;

    initial begin
        words[0] = 0;
        words[1] = 0;
        expected_words[0] = 0;
        expected_words[1] = 0;
    end

    always @(posedge clk)
        {{echo[1], {words[addr][sel +: 2]}}, echo[0]} <= data;

    always @(posedge clk) begin
        if (sel)
            expected_words[addr][2:1] <= data[2:1];
        else
            expected_words[addr][1:0] <= data[2:1];
        expected_echo <= {data[3], data[0]};
    end

    assign memory_ok = {words[0], words[1], echo} == {expected_words[0], expected_words[1], expected_echo};
endmodule

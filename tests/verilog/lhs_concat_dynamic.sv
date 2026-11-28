module lhs_concat_dynamic (
    input [1:0] sel,
    input [15:0] data,
    output old_index_ok,
    output nested_ok,
    output part_select_ok,
    output static_subconcat_ok
);
    reg [1:0] idx, expected_idx;
    reg [3:0] bit_target, expected_bit_target;
    reg [1:0] nested_target, expected_nested_target;
    reg nested_bit, expected_nested_bit;
    reg [31:0] a, b, expected_a, expected_b;
    reg [3:0] mixed_target;
    reg static_bit, expected_static_bit;

    always @* begin
        idx = sel;
        bit_target = 0;
        {bit_target[idx], idx} = data[2:0];

        expected_bit_target = 0;
        expected_bit_target[sel] = data[2];
        expected_idx = data[1:0];
    end

    always @* begin
        nested_target = 0;
        {{nested_target[sel[0]]}, nested_bit} = data[1:0];

        expected_nested_target = 0;
        expected_nested_target[sel[0]] = data[1];
        expected_nested_bit = data[0];
    end

    always @* begin
        a = 0;
        b = 0;
        {a[sel*8 +: 8], b[sel*8+7 -: 8]} = data;

        expected_a = 0;
        expected_b = 0;
        expected_a[sel*8 +: 8] = data[15:8];
        expected_b[sel*8+7 -: 8] = data[7:0];
    end

    always @* begin
        mixed_target = 0;
        {{static_bit, static_bit}, mixed_target[sel]} = data[2:0];
        {expected_static_bit, expected_static_bit} = data[2:1];
    end

    assign old_index_ok = {bit_target, idx} == {expected_bit_target, expected_idx};
    assign nested_ok = {nested_target, nested_bit} == {expected_nested_target, expected_nested_bit};
    assign part_select_ok = {a, b} == {expected_a, expected_b};
    assign static_subconcat_ok = static_bit == expected_static_bit;
endmodule

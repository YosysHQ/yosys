module lhs_concat_dynamic (
    input [1:0] sel,
    input [15:0] data,
    output old_index_ok,
    output nested_ok,
    output part_select_ok,
    output static_subconcat_ok,
    output nested_index_ok
);
    reg [1:0] idx, expected_idx;
    reg [3:0] bit_target, expected_bit_target;
    reg [1:0] nested_target, expected_nested_target;
    reg nested_bit, expected_nested_bit;
    reg [31:0] a, b, expected_a, expected_b;
    reg [3:0] mixed_target, expected_mixed_target;
    reg static_bit, expected_static_bit;
    reg [1:0] nested_idx;
    reg tag;
    reg [15:0] c, d, expected_c, expected_d;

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
        expected_mixed_target = 0;
        expected_mixed_target[sel] = data[0];
    end

    always @* begin
        nested_idx = sel;
        c = 0;
        d = 0;
        {{c[nested_idx*4 +: 4], d[nested_idx*4+3 -: 4]}, {tag, nested_idx}} = {data[8:0], nested_idx ^ data[10:9]};

        expected_c = 0;
        expected_d = 0;
        expected_c[sel*4 +: 4] = data[8:5];
        expected_d[sel*4+3 -: 4] = data[4:1];
    end

    assign old_index_ok = {bit_target, idx} == {expected_bit_target, expected_idx};
    assign nested_ok = {nested_target, nested_bit} == {expected_nested_target, expected_nested_bit};
    assign part_select_ok = {a, b} == {expected_a, expected_b};
    assign static_subconcat_ok = {static_bit, mixed_target} == {expected_static_bit, expected_mixed_target};
    assign nested_index_ok = {c, d, tag, nested_idx} == {expected_c, expected_d, data[0], sel ^ data[10:9]};
endmodule

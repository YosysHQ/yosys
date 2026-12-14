(* techmap_celltype = "$pmux" *)
module pmux_x (A, B, S, Y);
    parameter WIDTH = 1;
    parameter S_WIDTH = 1;

    (* force_downto *)
    input [WIDTH-1:0] A;
    (* force_downto *)
    input [WIDTH*S_WIDTH-1:0] B;
    (* force_downto *)
    input [S_WIDTH-1:0] S;
    (* force_downto *)
    output reg [WIDTH-1:0] Y;

    wire [1023:0] _TECHMAP_DO_ = "proc;;";

    integer i;
    reg found_active_sel_bit;

    always @* begin
        Y = A;
        found_active_sel_bit = 0;
        for (i = 0; i < S_WIDTH; i = i + 1) begin
			if (S[i]) begin
                Y = found_active_sel_bit ? {WIDTH{1'bx}} : B[WIDTH*i +: WIDTH];
                found_active_sel_bit = 1;
            end
        end

    end
endmodule

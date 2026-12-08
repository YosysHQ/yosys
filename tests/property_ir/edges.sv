module edges (input a, b, c, input x);
    default clocking @(posedge b); endclocking

    a0_1: assert property (@(edge a) x);
    a0_2: assert property (@(posedge a or negedge a) x);
    always @(edge a) a0_3: assert property (x);

    a_1: assert property (@(a) x);
    a_2: assert property (@(a or !a) x);

    always @(a) b_1: assert property (x);
    always @(posedge a or negedge a) b_2: assert property (x);
    always @(posedge a or posedge c) b_3: assert property (x);
endmodule

module complex_legal (input clock, reset, input x, output reg [3:0] cnt);
    always @(posedge clock iff reset == 0 or posedge reset) begin
        cnt <= reset ? 0 : cnt + 1;
        ap1: assert property (x);
        ap2: assert property (@(posedge clock iff reset == 0) x);
    end
endmodule

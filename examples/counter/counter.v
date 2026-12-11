// 4-bit counter from Figure 1 of the Axilicon plan.
module counter (
    input  wire       clk,
    input  wire       rst,
    input  wire       en,
    output reg  [3:0] q
);
  always @(posedge clk)
    if (rst)     q <= 4'd0;
    else if (en) q <= q + 1;
endmodule

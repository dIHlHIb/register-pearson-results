// Use alongside sum_tree in adder_tree.v. Unsigned bytes, row 0 at the LSB.
// MODE 0 is the reference, 1 rounds its ordinary rows to even inputs.
// MODE 2 uses the six-bit encoding and 3 shifts its ordinary thresholds.
// Only (main,flag) passes from the encoders to the decoder.
module split_tree #(parameter K=8, MODE=2)
  (input [8*(1<<K)-1:0] samples, output [K+7:0] report);
  localparam T=1<<K;
  localparam W=K+2;
  localparam D=51*(T/2)-1;
  localparam ORIGIN=MODE==3 ? 4 : 0;
  wire [T*W-1:0] words;
  wire [W-1:0] main;
  wire flag;
  genvar i;
  generate
    for(i=0;i<T;i=i+1) begin : row
      wire [7:0] x;
      wire [2:0] q;
      assign x=samples[i*8 +: 8];
      if (MODE<2) begin : base
        if(i==0) begin : first
          assign flag=x>=153;
          assign q=x<51 ? 0 : x<102 ? 1 : x<153 ? 2 :
                   x<204 ? 0 : x<255 ? 1 : 2;
        end else begin : rest
          wire [7:0] y;
          assign y=(MODE==1 && i!=1) ? {x[7:1],1'b0} : x;
          assign q=y<51 ? 0 : y<102 ? 1 : y<153 ? 2 :
                   y<204 ? 3 : (i==1 && y==255) ? 5 : 4;
        end
      end else begin : lean_input
        if(i==0) begin : first
          wire [6:0] v;
          assign v=x[7:1];
          assign q=v<26 ? 0 : v<52 ? 1 : v<78 ? 2 : 3;
          assign flag=(v==25 || v==51 || v==77 || v>=103);
        end else begin : rest
          wire [5:0] v;
          assign v=x[7:2];
          assign q=v<13-ORIGIN/4 ? 0 : v<26-ORIGIN/4 ? 1 :
                   v<39-ORIGIN/4 ? 2 : v<52-ORIGIN/4 ? 3 : 4;
        end
      end
      assign words[W*i +: W]={{(W-3){1'b0}},q};
    end
    if (MODE<2) begin : gain51
      assign report=51*main+D+(flag ? 153 : 0);
    end else begin : gain52
      assign report=52*main+(D-ORIGIN*(T-1))+(flag ? 50 : 0);
    end
  endgenerate
  sum_tree #(K,W) tree(words,main);
endmodule

module split51(input [2047:0] samples, output [15:0] report);
  split_tree #(8,0) impl(samples,report);
endmodule
module rounded51(input [2047:0] samples, output [15:0] report);
  split_tree #(8,1) impl(samples,report);
endmodule
module split52(input [2047:0] samples, output [15:0] report);
  split_tree #(8,2) impl(samples,report);
endmodule
module phased52(input [2047:0] samples, output [15:0] report);
  split_tree #(8,3) impl(samples,report);
endmodule

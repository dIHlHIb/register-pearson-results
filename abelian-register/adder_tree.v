// The same balanced adder topology for every variant. Unsigned lanes.
// Reduction result is W bits. The reported result is 16 bits.
module sum_tree #(parameter K=8, W=16)
  (input [(1<<K)*W-1:0] x, output [W-1:0] y);
  generate
    if (K==0) begin : leaf
      assign y=x;
    end else begin : node
      localparam HALF=(1<<(K-1))*W;
      wire [W-1:0] l,r;
      sum_tree #(K-1,W) left(x[HALF-1:0],l);
      sum_tree #(K-1,W) right(x[2*HALF-1:HALF],r);
      assign y=l+r;
    end
  endgenerate
endmodule

module lanes #(parameter W=16, SHIFT=0, N=256, OFFSET=0)
  (input [2047:0] samples, output [15:0] report);
  wire [256*W-1:0] words;
  wire [W-1:0] total;
  wire [15:0] extended;
  genvar i;
  generate
    for(i=0;i<256;i=i+1) begin : input_word
      if(i<N) assign words[W*i +: W] = samples[8*i +: 8] >> SHIFT;
      else assign words[W*i +: W] = 0;
    end
  endgenerate
  sum_tree #(8,W) tree(words,total);
  assign extended=total;
  assign report=(extended << SHIFT)+OFFSET;
endmodule

module exact256(input [2047:0] samples, output [15:0] report);
  lanes #(16,0,256,0) impl(samples,report);
endmodule
module shift255(input [2047:0] samples, output [15:0] report);
  lanes #(11,5,255,4080) impl(samples,report);
endmodule
module shift256(input [2047:0] samples, output [15:0] report);
  lanes #(11,5,256,3968) impl(samples,report);
endmodule

// Integer gain 29. Last channel drops the top bin to keep the sum below 2048.
module clip29(input [2047:0] samples, output [15:0] report);
  wire [256*11-1:0] words;
  wire [10:0] total;
  genvar k;
  generate
    for (k=0; k<256; k=k+1) begin : lane
      wire [7:0] v;
      wire [3:0] q;
      assign v = samples[8*k +: 8];
      assign q = v<29 ? 0 : v<58 ? 1 : v<87 ? 2 : v<116 ? 3 :
                 v<145 ? 4 : v<174 ? 5 : v<203 ? 6 : v<232 || k==255 ? 7 : 8;
      assign words[11*k +: 11] = {7'b0,q};
    end
  endgenerate
  sum_tree #(8,11) tree(words,total);
  assign report = 29*total+3596;
endmodule

// Sharp 4096-radius point. The eight clipped lanes map 111 to 110.
// Their high two bits are unchanged and the low bit uses a single LUT3.
module clip32(input [2047:0] samples, output [15:0] report);
  wire [256*11-1:0] words;
  wire [10:0] total;
  genvar i;
  generate
    for (i=0; i<256; i=i+1) begin : lane
      wire [2:0] top;
      wire [2:0] q;
      assign top = samples[8*i+5 +: 3];
      if (i < 248) assign q = top;
      else assign q = {top[2:1], top[0] & ~(top[2] & top[1])};
      assign words[11*i +: 11] = {8'b0,q};
    end
  endgenerate
  sum_tree #(8,11) tree(words,total);
  assign report = {total,5'b0} + 16'd4096;
endmodule

// For x = 32a + b, floor(x/29) = a + [3a+b >= 29].
// Truth tables are indexed from the least significant bit.
module carry29(input [7:0] x, output c);
  localparam [15:0] A=16'hec3e, B=16'hce31, C=16'he0f8, D=16'hea80;
  wire a = A[{x[6],x[1],x[5],x[0]}];
  wire b = B[{x[3],a,x[6],x[1]}];
  wire t = C[{b,x[7],x[2],a}];
  assign c = D[{x[4],x[3],b,t}];
endmodule

// Each internal node consumes one correction. In-order numbering
// assigns exactly one node to each of the first 255 inputs.
module add29 #(parameter K=8)
  (input [3*(1<<K)-1:0] words, input [(1<<K)-1:0] carries, output [10:0] total);
  generate
    if (K==0) begin : leaf
      assign total = words;
    end else begin : node
      localparam H = 1<<(K-1);
      wire [10:0] l,r;
      add29 #(K-1) left(words[3*H-1:0],carries[H-1:0],l);
      add29 #(K-1) right(words[6*H-1:3*H],carries[2*H-1:H],r);
      assign total=l+r+carries[H-1];
    end
  endgenerate
endmodule

module fused29(input [2047:0] samples, output [15:0] report);
  wire [767:0] words;
  wire [255:0] carries;
  wire [10:0] total;
  genvar k;
  generate
    for (k=0; k<256; k=k+1) begin : lane
      wire [7:0] x = samples[8*k +: 8];
      wire c;
      carry29 correction(x,c);
      if (k==255) begin : last
        assign words[3*k +: 3] = (&x[7:5]) ? 3'd7 : x[7:5]+c;
        assign carries[k] = 0;
      end else begin : regular
        assign words[3*k +: 3] = x[7:5];
        assign carries[k] = c;
      end
    end
  endgenerate
  add29 tree(words,carries,total);
  assign report=29*total+3596;
endmodule

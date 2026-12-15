function [x,y,expected] = trillionCase(drifting)
% 10^18 template samples, 2^40 starting positions, threshold 9999/10000.
% Integer arithmetic also builds all runs longer than flintmax.
r=256; m=256;
P=bitshift(int64(1),32);
S=P*int64(r);
L=int64(100000000)*int64(100000000);
W=L*int64(100);
stop=S+int64(2)*(S+L);
a=int64(833549);
B=int64(32768); T=int64(16384);
x=[repmat([P-1,0,0;1,B,0],r-1,1);P,0,0; ...
   L+S,1,0;L+S,-1,0;W-1-stop,0,0; ...
   repmat([int64(1),B,0;P-1,0,0],r,1)];
y=[S,0,0;L,1,0;S,0,0;L,-1,0;S,0,0; ...
   1,a,0;1,-a,0;W-int64(2*m)-stop-2,0,0; ...
   repmat([int64(1),-T,0;1,T,0],m,1)];
starts=reshape((P.*int64(0:r-1)+int64((1:2:2*m).')),[],1);
expected=[starts starts];
if nargin>0 && drifting
    % Outgoing pulses have half the amplitude of incoming ones.
    x(2:2:2*(r-1),2)=int64(16384);
    expected=expected(end-3*m+1:end,:);
    expected(1,1)=1;
    expected([m+1 2*m+1],1)=expected([m 2*m],2)+2;
end
assert(isa(x,'int64') && isa(y,'int64'))
assert(sum(x(:,1),'native')==W+S-1 && sum(y(:,1),'native')==W)
end

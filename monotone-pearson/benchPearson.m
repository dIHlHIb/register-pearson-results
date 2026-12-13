function benchPearson()
% Synthetic one-query timing. Both inputs are prepared before timing.
% FFT baseline computes every valid dot, then returns merged intervals.
% MATLAB Python bridge cost is included in the compressed timings.
fprintf('N,W,text_runs,pattern_runs,fft_ms,compressed_ms,ratio,intervals,min_margin\n')
for row=[14 1;17 1;20 1;20 4;20 16;20 32]'
    N=2^row(1); repeats=row(2); W=N/4;
    a=N/(4*repeats);
    t=int64(repmat([a,0,1;a,a,-1;a,0,-1;a,-a,1],repeats,1));
    b=W/4;
    p=int64([b,0,1;b,b,-1;b,0,-1;b,-b,1]);
    x=expand(t)/a; y=expand(p)/b;
    fst=@() byfft(x,y,0.37);
    snd=@() pwlPearsonMatches(t,p,int64(37),int64(100));
    [ref,margin]=byfft(x,y,0.37);
    test=snd();
    assert(margin>1e-9 && isequal(test,ref))
    F=zeros(1,5); P=F;
    for i=1:5
        if mod(i,2)
            tic; fst(); F(i)=toc; tic; snd(); P(i)=toc;
        else
            tic; snd(); P(i)=toc; tic; fst(); F(i)=toc;
        end
    end
    fprintf('%d,%d,%d,%d,%.5f,%.5f,%.3f,%d,%.4g\n',N,W,size(t,1),size(p,1), ...
        median(F)*1e3,median(P)*1e3,median(F)/median(P),size(test,1),margin)
end
end

function x=expand(r)
x=zeros(1,sum(double(r(:,1)))); j=0;
for i=1:size(r,1)
    k=double(r(i,1));x(j+1:j+k)=double(r(i,2))+(0:k-1)*double(r(i,3));j=j+k;
end
end

function [v,margin]=byfft(x,y,p)
% Circular wrap affects only invalid starts. No zero-padding needed.
N=numel(x);W=numel(y); y=y-mean(y);
z=ifft(fft(x).*conj(fft(y,N)),'symmetric');
s=[0,cumsum(x)];q=[0,cumsum(x.*x)];
e=q(W+1:end)-q(1:end-W)-(s(W+1:end)-s(1:end-W)).^2/W;
rho=z(1:N-W+1)./sqrt(e*sum(y.*y));
if nargout>1, margin=min(abs(rho-p)); end
ok=rho>p;
v=int64([find(diff([false,ok])==1).',find(diff([ok,false])==-1).']);
end

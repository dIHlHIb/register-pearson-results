function benchAdaptive()
% A signed ramp train, its prefix, and a strict 0.97 threshold.
% Wall clock includes the MATLAB/Python bridge. Both run-based methods
% produce exact integer output. Dense double FFT tried at N and at the next 2,3,5-smooth size.
fprintf('kind,pattern_runs,text_runs,N,W,windows,hits,intervals,exact_ms,auto_ms,fft_ms,smooth_ms,smooth_len,ratio,certified\n')
for row=[8 1 0;32 1 0;80 1 0;192 1 0;320 1 0;80 8 0;80 8 1;64 7 1]'
    s=row(1); stretch=row(2); kind='train';
    r=3*s/2;
    j=(0:r-1)';
    d=(-1).^floor(j/4).*(1+mod(j,4));
    len=3000+mod(407*j+13*j.^2,3001);
    len=stretch*len;
    if row(3)==1
        kind='periodic';
        len=stretch*(4500+mod(57*j+13*j.^2,181)-90);
        len=reshape(len,8,[]); len(5:8,:)=len(1:4,:); len=len(:);
    end
    a=int64([len,[0;cumsum(len(1:end-1).*d(1:end-1))],d]);
    b=a(1:s,:);
    W=sum(len(1:s)); N=sum(len);
    f={@() pwlPearsonMatches(a,b,int64(97),int64(100)),...
       @() pwlPearsonMatches(a,b,int64(97),int64(100),"auto")};
    target=f{1}();
    [got,flag]=f{2}(); assert(isequal(got,target))
    pad=smoothLength(N);
    if N<=4500000
        u=repelem(d,len);
        x=[0;cumsum(u(1:end-1))].'; y=x(1:W);
        f{3}=@() oracle(x,y,N);
        f{4}=@() oracle(x,y,pad);
        assert(isequal(f{3}(),target) && isequal(f{4}(),target))
    end
    samples=NaN(4,5);
    for t=1:5
        for k=circshift(1:numel(f),t-1)
            tic; res=f{k}(); samples(k,t)=toc;
            assert(isequal(target,res))
        end
    end
    times=1000*median(samples,2);
    fprintf('%s,%d,%d,%d,%d,%d,%d,%d,%.4f,%.4f,%.4f,%.4f,%d,%.3f,%d\n', ...
        kind,s,r,N,W,N-W+1,sum(target(:,2)-target(:,1)+1),size(target,1), ...
        times(1),times(2),times(3),times(4),pad,times(1)/times(2),flag)
end
end

function k=smoothLength(n)
k=2^nextpow2(n);
for a=2.^(0:nextpow2(n))
    for b=3.^(0:ceil(log(n)/log(3)))
        c=5^max(0,ceil(log(n/(a*b))/log(5)));
        if a*b*c>=n, k=min(k,a*b*c); end
    end
end
end

function v=oracle(x,y,pad)
N=numel(x); W=numel(y); y=y-mean(y);
z=ifft(fft(x,pad).*conj(fft(y,pad)),'symmetric');
s=[0,cumsum(x)]; q=[0,cumsum(x.*x)];
e=q(W+1:end)-q(1:end-W)-(s(W+1:end)-s(1:end-W)).^2/W;
rho=z(1:N-W+1)./sqrt(e*sum(y.*y));
assert(min(abs(rho-0.97))>1e-10)
ok=rho>0.97;
v=int64([find(diff([false,ok])==1).',find(diff([ok,false])==-1).']);
end

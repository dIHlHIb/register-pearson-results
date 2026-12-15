function benchCatalog()
% Same catalogue at several bin sizes. All twelve disjoint 30-day templates.
% Prepare all input representations, common text sums and FFT outside timing.
t=readmatrix('quake_ms.csv');
t=1000*t(:,1)+t(:,2);
assert(numel(t)==127 && issorted(t) && all(t>=0 & t<365*86400000))
fprintf('seconds,case,N,W,r,s,K,step_ms,prefix_ms,fft_ms,ties,raw_fft_wrong\n')
control=jsondecode(fileread('catalog_checks.json'));
for seconds=[3600 600 60 0.001]
    refdata=control([control.bin_ms]==round(1000*seconds)).zero_based;
    day=round(86400/seconds); N=365*day; W=30*day;
    z=floor(t/round(1000*seconds));
    [u,~,ind]=unique([0;z;min(N,z+day);N]);
    v=cumsum(accumarray(ind,[0;ones(size(t));-ones(size(t));0]));
    x=int64([diff(u),v(1:end-1),zeros(length(u)-1,1)]);
    timing=NaN(12,3); K=zeros(12,1);
    if seconds>=60
        a=repelem(double(x(:,2)),double(x(:,1)));
        pre=[0;cumsum(a)]; q=[0;cumsum(a.*a)];
        sx=pre(W+1:end)-pre(1:end-W);
        vx=q(W+1:end)-q(1:end-W);
        vx=W*vx-sx.^2;
        tr=fft(a);
    end
    for k=1:12
        start=(k-1)*W;
        cut=max(0,min(u(2:end),start+W)-max(u(1:end-1),start));
        y=int64([cut,v(1:end-1),zeros(size(cut))]); y=y(cut>0,:);
        f={@() pwlPearsonMatches(x,y,int64(1),int64(2))};
        ties=NaN; wrong=NaN;
        if seconds>=60
            b=a(start+(1:W));
            f{2}=@() prefixQuery(pre,sx,vx,y,W);
            f{3}=@() fftQuery(tr,vx,sx,b);
            [~,ties,wrong]=fftQuery(tr,vx,sx,b);
            assert(all(vx>=0))
        end
        ref=f{1}(); K(k)=size(ref,1);
        assert(any(ref(:,1)<=start+1 & ref(:,2)>=start+1))
        assert(isequal(ref,int64(refdata(refdata(:,1)==k-1,2:3))+int64(1)))
        [~,fast]=stepPearson64(x,y,int64(1),int64(2));
        assert(fast==(seconds>=60))
        for j=2:numel(f), assert(isequal(ref,f{j}())), end
        ms=NaN(3,6);
        for r=1:6
            for i=1:numel(f)
                j=1+mod(i+r-1,numel(f));
                tic; out=f{j}(); ms(j,r)=toc*1000;
                assert(isequal(ref,out))
            end
        end
        timing(k,:)=median(ms,2).';
        fprintf('%g,%d,%d,%d,%d,%d,%d,%.4f,%.4f,%.4f,%g,%g\n',seconds,k,N,W,...
            size(x,1),size(y,1),K(k),timing(k,:),ties,wrong)
    end
    fprintf('%g,median,%d,%d,%d,NaN,%d,%.4f,%.4f,%.4f,NaN,NaN\n',seconds,N,W,...
        size(x,1),sum(K),median(timing))
end
end

function v=prefixQuery(pre,sx,vx,y,W)
% Each nonzero template run contributes a pair of shifted text prefixes.
m=numel(sx);
k=0; dot=zeros(m,1); s=0; q=0;
for i=1:size(y,1)
    w=double(y(i,1)); a=double(y(i,2));
    if a~=0
        dot=dot+a*(pre(k+w+1:k+w+m)-pre(k+1:k+m));
        s=s+a*w; q=q+a*a*w;
    end
    k=k+w;
end
v=ranges(gate(W*dot-s*sx,vx,W*q-s*s));
end

function [v,ties,wrong]=fftQuery(tr,vx,sx,b)
W=numel(b); s=sum(b); Y=W*sum(b.*b)-s*s;
z=ifft(tr.*conj(fft(b,numel(tr))),'symmetric');
z=z(1:numel(vx));
if nargout>1
    assert(max(abs(z-round(z)))<1e-5)
    raw=vx>0 & W*z-s*sx>0.5*sqrt(vx*Y);
end
[ok,ties]=gate(W*round(z)-s*sx,vx,Y);
v=ranges(ok);
if nargout>1, wrong=nnz(raw~=ok); end
end

function [ok,ties]=gate(c,x,y)
l=4*c.^2; r=x*y;
ok=x>0 & c>0 & l>r;
g=x>0 & c>0 & abs(l-r)<=1e-12*max(l,r);
ties=0;
if any(g)
    assert(max([l(g);r(g)])<9e18)
    ci=int64(c(g)); a=4*(ci.*ci); b=int64(x(g))*int64(y);
    ok(g)=a>b;
    ties=nnz(a==b);
end
end

function v=ranges(ok)
v=int64([find(diff([false;ok])==1),find(diff([ok;false])==-1)]);
end

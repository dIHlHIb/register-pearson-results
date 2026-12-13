function benchBox()
% Bipolar pulse pairs, including the equal-amplitude negative control.
% The exact reference, new certificate and FFT see the same shifts.
fprintf('W,N,pairs,peak,background,total_runs,intervals,exact_ms,box_ms,fft_ms,sparse_ms,certified,min_gap\n')
for row=[16384 18 1 0;16384 18 65536 0;1048576 18 65536 0;1048576 60 65536 0;2097152 120 65536 0;2097152 120 16777216 1]'
    W=row(1); N=5*W/4; m=row(2); peak=row(3); bg=row(4);
    rng(70490+m,'twister')
    step=floor(W/(2*m));
    k=W/3+(0:m-1)*step+randi(floor(step/3),1,m);
    k=floor(k); val=ones(1,m); val(ceil(m/2))=peak;
    [x,a]=pulses(k,val,N,bg);
    [y,b]=pulses(k-W/8,val,W,bg);
    f={@() pwlPearsonMatches(a,b,int64(1),int64(2)),...
       @() pwlPearsonMatches(a,b,int64(1),int64(2),"box",int64([1 4])),...
       @() denseScores(x,y)};
    target=f{1}();
    [got,flag]=f{2}();
    [ref,gap]=f{3}();
    assert(isequal(target,got,ref) && gap>1e-9)
    if peak>1, assert(flag && gap>0.25 && isequal(target,int64([W/8+1 W/8+1]))), end
    if ~bg
        ix=find(x); iy=find(y);
        u=x(ix); v=y(iy);
        assert(min(ix)>N-W && max(ix)<=W && sum(u)==0 && sum(v)==0 && isequal(u,v))
        f{4}=@() sparseScores(ix,u,iy,v,N-W);
        assert(isequal(f{4}(),target))
    end
    samples=NaN(4,5);
    for t=1:5
        for j=circshift(1:numel(f),t-1)
            tic; hits=f{j}(); samples(j,t)=toc;
            assert(isequal(hits,target))
        end
    end
    med=1000*median(samples,2);
    fprintf('%d,%d,%d,%d,%d,%d,%d,%.4f,%.4f,%.4f,%.4f,%d,%.6f\n',...
        W,N,m,peak,bg,size(a,1)+size(b,1),size(target,1),med(1),med(2),med(3),med(4),flag,gap)
end
end

function [x,a]=pulses(k,v,n,bg)
x=zeros(1,n); x(k+1)=v; x(k+2)=-v;
a=zeros(2*numel(k)+1,3);
a(1:2:end,1)=diff([-2 k n])-2;
a(2:2:end,:)= [2*ones(numel(k),1) v.' -2*v.'];
if bg
    a(1:2:end,2)=(-1).^(0:numel(k)).';
    x=repelem(a(:,2),a(:,1)).';
    x(k+2)=-v;
end
a=int64(a); assert(sum(a(:,1))==n && all(a(:,1)>0))
end

function [answ,gap]=denseScores(x,y)
n=numel(x); w=numel(y);
y=y-mean(y);
dot=ifft(fft(x).*conj(fft(y,n)),'symmetric');
s=[0 cumsum(x)]; e=[0 cumsum(x.^2)];
norm2=e(w+1:end)-e(1:end-w)-(s(w+1:end)-s(1:end-w)).^2/w;
rho=dot(1:n-w+1)./sqrt(norm2*sum(y.^2));
gap=min(abs(rho-0.5)); hit=rho>0.5;
answ=int64([find(diff([false,hit])==1).' find(diff([hit,false])==-1).']);
end

function answ=sparseScores(ix,u,iy,v,span)
% Special case only. Every shift sees the same zero-mean support and energy.
k=ix(:)-iy;
p=u(:).*v;
keep=k>=0 & k<=span;
[t,~,j]=unique(k(keep));
vals=accumarray(j,p(keep));
ok=t(2*vals>sum(v.^2))+1;
answ=int64([ok([true;diff(ok)>1]) ok([diff(ok)>1;true])]);
end

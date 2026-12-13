function benchGrid()
% Synthetic single-thread, prebuilt representations, MATLAB bridge included.
% Exact run algorithm, two certified alternatives and a small dense control.
rng(66123,'twister')
fprintf('kind,r,s,N,W,threshold,G,exact_ms,chord_ms,bucket_ms,dyadic_ms,fft_ms,fast_chord,fast_bucket,fast_dyadic,chord_cert,bucket_cert,dyadic_cert,intervals,hits,windows\n')
for cfg=[36 24 50000 9900 100; 192 128 30000 9900 100; ...
         480 320 30000 9900 100; 480 320 30000 9999 1000; ...
         384 256 1 9999 10000000]'
    r=cfg(1); s=cfg(2); L=cfg(3); p=int64(cfg(4)); q=int64(10000);
    G=int64(cfg(5));
    a=make(r,L); b=make(s,L);
    if L==1
        % A real transition between two slope regimes, at full grid resolution.
        b=a(1:s,:);
        for j=s+1:r
            a(j,2)=a(j-1,2)+int64(3+mod(j,2));
        end
    end
    W=sum(double(b(:,1))); N=sum(double(a(:,1)));
    assert(W<=N && N<=2*W)
    f={@() pwlPearsonMatches(a,b,p,q), ...
       @() pwlPearsonMatches(a,b,p,q,"chord",[int64(1) G]), ...
       @() pwlPearsonMatches(a,b,p,q,"bucket",[int64(1) G]), ...
       @() pwlPearsonMatches(a,b,p,q,"dyadic",[int64(1) G])};
    expected=f{1}();
    [c,cflag]=f{2}(); [d,dflag]=f{3}();
    [e,eflag]=f{4}();
    assert(isequal(expected,c) && isequal(expected,d) && isequal(expected,e))
    if N<=1000000
        x=expand(a); y=expand(b);
        f{5}=@() dense(x,y,double(p)/double(q));
        assert(isequal(expected,f{5}()))
    end
    times=NaN(5,3);
    for j=1:3
        for k=circshift(1:numel(f),j-1)
            tic; result=f{k}(); times(k,j)=toc;
            assert(isequal(expected,result))
        end
    end
    t=1000*median(times,2);
    fprintf('synthetic,%d,%d,%d,%d,%.5f,%d,%.4f,%.4f,%.4f,%.4f,%.5f,%.3f,%.3f,%.3f,%d,%d,%d,%d,%d,%d\n', ...
        r,s,N,W,double(p)/double(q),G,t,t(1)/t(2),t(1)/t(3),t(1)/t(4),cflag,dflag,eflag,size(c,1),sum(c(:,2)-c(:,1)+1),N-W+1)
end
end

function a=make(r,scale)
a=zeros(r,3,'int64'); z=int64(1);
for j=1:r
    if scale==1
        len=int64(1);
    else
        len=int64(randi([scale,2*scale]));
    end
    step=int64(randi([3,5]));
    a(j,:)=[len,z,step]; z=z+(len-1)*step+int64(randi([3,5]));
end
end

function x=expand(a)
x=zeros(1,sum(double(a(:,1)))); j=0;
for i=1:size(a,1)
    k=double(a(i,1)); x(j+1:j+k)=double(a(i,2))+(0:k-1)*double(a(i,3)); j=j+k;
end
end

function v=dense(x,y,p)
N=numel(x); W=numel(y); y=y-mean(y);
z=ifft(fft(x).*conj(fft(y,N)),'symmetric');
s=[0,cumsum(x)]; q=[0,cumsum(x.*x)];
e=q(W+1:end)-q(1:end-W)-(s(W+1:end)-s(1:end-W)).^2/W;
rho=z(1:N-W+1)./sqrt(e*sum(y.*y));
assert(min(abs(rho-p))>1e-10)
ok=rho>p;
v=int64([find(diff([false,ok])==1).',find(diff([ok,false])==-1).']);
end

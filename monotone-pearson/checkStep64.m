function checkStep64()
% Small signed samples with an independent integer, dense-window comparison.
rng(18311,'twister')
for j=1:1200
    x=int64([randi(7,10,1),randi([-5 5],10,1),zeros(10,1)]);
    y=int64([randi(5,2,1),randi([-5 5],2,1),zeros(2,1)]);
    if mod(j,7)==0, y=x; end
    if mod(j,8)==0, x(1:5,2)=3; end
    u=repelem(double(x(:,2)),double(x(:,1)));
    v=repelem(double(y(:,2)),double(y(:,1)));
    W=numel(v); n=numel(u)-W;
    q=randi(12); p=randi(q+1)-1;
    C=zeros(n+1,1); X=C; Y=W*sum(v.^2)-sum(v)^2;
    for i=1:n+1
        a=u(i:i+W-1);
        C(i)=W*sum(a.*v)-sum(a)*sum(v);
        X(i)=W*sum(a.^2)-sum(a)^2;
    end
    keep=C>0 & (q*C).^2>(p*p*Y)*X;
    ref=int64([find(diff([false;keep])==1),find(diff([keep;false])==-1)]);
    [out,ok]=stepPearson64(x,y,int64(p),int64(q));
    if isempty(ref), ref=zeros(0,2,'int64'); end
    assert(ok && isequal(out,ref))
end
% Strict tie and exact products larger than the binary64 integer range.
[got,ok]=stepPearson64(int64([30000 0 0;30000 1 0;30000 -1 0]), ...
    int64([30000 -1 0;30000 1 0;30000 0 0]),int64(1),int64(2));
assert(~ok && isempty(got))
assert(isempty(pwlPearsonMatches(int64([30000 0 0;30000 1 0;30000 -1 0]), ...
    int64([30000 -1 0;30000 1 0;30000 0 0]),int64(1),int64(2))))
% Consecutive products differ by one above the signed int64 range.
u=4100000000;
assert(u*u==(u-1)*(u+1))
assert(stepCompare64(u,u-1,1,1,uint64(u+1)))
assert(~stepCompare64(u,u,1,1,uint64(u)))
a=int64([12500 0 0;12500 1 0;12500 -1 0]);
b=int64([12500 -1 0;12500 1 0;12500 0 0]);
[got,ok]=stepPearson64(a,b,int64(1),int64(2));
assert(ok && isempty(got))
[got,ok]=stepPearson64(a,b,int64(1),int64(3));
assert(ok && isequal(got,int64([1 1])))
fprintf('PASS 1200 exact dense step comparisons, wide products, ties and overflow fallback.\n')
end

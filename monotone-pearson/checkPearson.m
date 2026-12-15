function checkPearson()
checkStep64();
rng(42017,'twister')
n=0;
for j=1:14
    x=int64([randi([6 20],5,1),randi([-30 30],5,1),randi([-6 6],5,1)]);
    y=int64([randi([3 7],3,1),randi([-30 30],3,1),randi([-5 5],3,1)]);
    u=dense(x); v=dense(y);
    if numel(v)>numel(u), continue; end
    rho=zeros(1,numel(u)-numel(v)+1);
    for k=1:numel(rho)
        c=corrcoef(u(k:k+numel(v)-1),v);
        rho(k)=c(1,2);
    end
    for p=[-81,-37,12,37,81,99]
        assert(all(abs(rho-p/100)>1e-9 | isnan(rho)))
        ismatch=rho>p/100;
        expct=int64([find(diff([false,ismatch])==1).',find(diff([ismatch,false])==-1).']);
        got=pwlPearsonMatches(x,y,int64(p),int64(100));
        assert(isequal(expct,got))
        assert(isequal(expct,pwlPearsonMatches(x,y,int64(p),int64(100),"auto")))
        n=n+1;
    end
end
assert(isempty(pwlPearsonMatches(int64([4 4 1]),int64([3 0 1]),int64(1),int64(1))))
assert(isempty(pwlPearsonMatches(int64([4 0 0]),int64([3 0 1]))))
r=pwlPearsonMatches(int64([1000000000000 7 4]),int64([1000000001 5 3]));
assert(isequal(r,int64([1 999000000000])))
assert(isequal(pwlPearsonMatches(int64(readmatrix('ov_text.csv')), ...
    int64(readmatrix('ov_pattern.csv'))),int64(readmatrix('ov_starts.csv'))))
[u,hit]=pwlPearsonMatches(int64([1000000000000 7 4]),int64([1000000001 5 3]),int64(99),int64(100),int64(8));
assert(hit && isequal(u,r))
[u,hit]=pwlPearsonMatches(int64([4 0 3]),int64([4 0 3]),int64(9999),int64(10000),int64(1));
assert(~hit && isequal(u,int64([1 1])))
ev=pwlPearsonMatches(int64(readmatrix('ov_text.csv')),int64(readmatrix('ov_pattern.csv')), ...
    int64(9999),int64(10000),"events",int64([1 10000]));
assert(isequal(ev,int64(readmatrix('ov_starts.csv'))))
x=int64([(41:52).' zeros(12,1) 4*ones(12,1)]);
x(:,2)=int64(9)+4*[int64(0);int64(cumsum(double(x(1:end-1,1))))];
y=x(1:8,:);
for mode=["chord","bucket","dyadic"]
    [res,hit]=pwlPearsonMatches(x,y,int64(3),int64(4),mode,int64([1 100]));
    assert(hit && isequal(res,int64([1 sum(x(9:end,1))+1])))
    [res,hit]=pwlPearsonMatches(x,y,int64(9999),int64(10000),mode,int64([1 1000000000000]));
    assert(~hit && isequal(res,int64([1 sum(x(9:end,1))+1])))
    a=int64(readmatrix('ov_text.csv')); b=int64(readmatrix('ov_pattern.csv'));
    res=pwlPearsonMatches(a,b,int64(9999),int64(10000),mode,int64([1 1000]));
    assert(isequal(res,int64(readmatrix('ov_starts.csv'))))
end
assert(isequal(r,pwlPearsonMatches(int64([1000000000000 7 4]),int64([1000000001 5 3]),int64(9999),int64(10000),"auto")))
assert(isempty(pwlPearsonMatches(int64([4 4 0]),int64([3 0 1]),int64(0),int64(1),"auto")))
for m=[2 5 12]
    L=2*m; W=m*L;
    x=int64([W-1 0 0]);
    for j=0:m-1
        x=[x;int64([1 2^j 0; L-1 0 0])]; %#ok<AGROW>
    end
    y=int64([W-L 0 0; ones(L,1) (-1).^(1:L).' zeros(L,1)]);
    want=int64((1:2:W).');
    [ansbox,proved]=pwlPearsonMatches(x,y,int64(0),int64(1),"box",int64([1 16]));
    assert(isequal(ansbox,[want want]) && proved)
end
assert(isequal(r,pwlPearsonMatches(int64([1000000000000 7 4]),int64([1000000001 5 3]),int64(99),int64(100),"box")))
assert(isempty(pwlPearsonMatches(int64([9 0 0]),int64([3 0 1]),int64(-1),int64(1))))
% The first valid window equals the strict threshold -1/2.
assert(isempty(pwlPearsonMatches(int64([2 0 1;1 -1 0]),int64([3 -1 1]),int64(-1),int64(2))))
[bigx,bigy,expected]=trillionCase();
assert(isequal(pwlPearsonMatches(bigx,bigy), expected))
[dx,dy,deltaExpected]=trillionCase(true);
assert(isequal(pwlPearsonMatches(dx,dy),deltaExpected))
% A solitary match at an index that cannot be represented as a double.
far=bitshift(int64(1),55)+1;
actual=pwlPearsonMatches([far,0,0;1,1,0],int64([1 0 0;1 1 0]));
assert(isequal(actual,[far far]))
fprintf('PASS 2^40 starts and 65536 intervals, 768 with drift, 3 signed box pulse families, %d dense Pearson cases, ties, constants, trillion-sample ramp, monotone OV, five screens, auto and fallback.\n',n);
end

function v=dense(x)
v=[];
for i=1:size(x,1)
    v=[v double(x(i,2))+(0:double(x(i,1))-1)*double(x(i,3))]; %#ok<AGROW>
end
end

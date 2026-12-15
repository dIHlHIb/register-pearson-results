function benchTrillion(drifting)
% Warm calls, rotating order, all inputs and expected answers prepared once.
if nargin<1, drifting=false; end
[x,y,want]=trillionCase(drifting);
calls={@() cubic(x,y,false), @() cubic(x,y,true), @() stepOnly(x,y), @() pwlPearsonMatches(x,y)};
ms=zeros(8,4);
for i=0:8
    for k=1:4
        j=1+mod(k+i-1,4);
        tic
        got=calls{j}();
        elapsed=toc;
        assert(isequal(got,want))
        if i>0, ms(i,j)=1000*elapsed; end
    end
end
fprintf('trial,cubic_row_ms,cubic_batch_ms,step_batch_ms,period_batch_ms,intervals\n')
for i=1:8
    fprintf('%d,%.3f,%.3f,%.3f,%.3f,%d\n',i,ms(i,:),size(want,1))
end
fprintf('median,%.3f,%.3f,%.3f,%.3f,%d\n',median(ms),size(want,1))
end

function out=cubic(x,y,batch)
persistent solve
if isempty(solve)
    folder=string(fileparts(mfilename('fullpath')));
    solve=pyrun(["import sys"; "sys.path.insert(0, root)"; "try:"; ...
        "    from ramp_match import Signal, cubic_matches"; ...
        "    from fractions import Fraction"; "finally:"; "    sys.path.pop(0)"; ...
        "def call(x,y,match=cubic_matches,signal=Signal,tau=Fraction(9999,10000)):"; ...
        "    return match(signal(x),signal(y),tau)"],"call",root=folder);
end
if batch
    vals=pyrun(["from array import array"; ...
        "pairs = solve(x.tolist(), y.tolist())"; ...
        "vals = array('q', (v+1 for pair in pairs for v in pair))"], ...
        "vals",solve=solve,x=x,y=y);
    out=reshape(int64(vals),2,[]).';
else
    pairs=cell(pyrun("pairs = solve(x,y)","pairs",solve=solve,x=slowPack(x),y=slowPack(y)));
    out=zeros(numel(pairs),2,'int64');
    for k=1:numel(pairs)
        row=cell(pairs{k});
        out(k,:)=[int64(row{1}),int64(row{2})]+int64(1);
    end
end
end

function out=stepOnly(x,y)
persistent solve
if isempty(solve)
    folder=string(fileparts(mfilename('fullpath')));
    solve=pyrun(["import sys"; "sys.path.insert(0, root)"; "try:"; ...
        "    from ramp_match import Signal"; "    from step_sweep import match_steps"; ...
        "finally:"; "    sys.path.pop(0)"; ...
        "def call(x,y,signal=Signal,query=match_steps):"; ...
        "    a,b = signal(x),signal(y)"; ...
        "    s = b.sums[-1]"; ...
        "    return query(a,b,10000**2,9999**2,s,b.n*b.squares[-1]-s*s,fold=False)"],"call",root=folder);
end
vals=pyrun(["from array import array"; ...
    "pairs = solve(x.tolist(), y.tolist())"; ...
    "vals = array('q', (v+1 for pair in pairs for v in pair))"], ...
    "vals",solve=solve,x=x,y=y);
out=reshape(int64(vals),2,[]).';
end

function result=slowPack(r)
result=py.list();
for i=1:size(r,1)
    result.append(py.tuple({r(i,1),r(i,2),r(i,3)}));
end
end

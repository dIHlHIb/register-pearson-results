function [answ,done]=stepPearson64(x,y,p,q)
% Exact bounded fast path. Inputs have int64 columns [length,level,step].
% If done is false the caller must switch to arbitrary precision.
answ=zeros(0,2,'int64'); done=false;
if ~ismatrix(x) || ~ismatrix(y) || ~isa(x,'int64') || ~isa(y,'int64') || size(x,2)~=3 || size(y,2)~=3 ...
        || isempty(x) || isempty(y) || size(x,1)*size(y,1)>100000 ...
        || ~isa(p,'int64') || ~isa(q,'int64') || ~isscalar(p) || ~isscalar(q) ...
        || p<0 || p>q || q<=0 || q>1000000
    return
end
if any(x(:,1)<=0) || any(y(:,1)<=0) || any(x(:,3)) || any(y(:,3)) ...
        || any(abs(x(:,2))>32) || any(abs(y(:,2))>32)
    return
end
q=double(q); p=double(p);
a=[0;cumsum(double(x(:,1)))]; b=[0;cumsum(double(y(:,1)))];
N=a(end); W=b(end); n=N-W;
if n<0 || N>2^20, return, end
u=double(x(:,2)); v=double(y(:,2));
sy=sum(diff(b).*v); fy=sum(diff(b).*v.^2); Y=W*fy-sy^2;
if Y==0 || p==q, done=true; return, end
dx=diff([0;u;0]); dy=diff([0;v;0]); df=diff([0;u.^2;0]);
% Sweep from lag -W (all moments zero) through N-W, including both ends.
lag=a-b.'; cross=-dx*dy.';
l=numel(a); h=numel(lag); o=zeros(l,1);
[t,~,idx]=unique([lag(:);a-W;a;0;n]);
delta=[cross(:);o;o;0;0];
e=[zeros(h,2);dx,df;-dx,-df;0,0;0,0];
slope=cumsum([accumarray(idx,delta),accumarray(idx,e(:,1)),accumarray(idx,e(:,2))],1);
m=[0,0,0;cumsum(diff(t).*slope(1:end-1,:),1)];
valid=t>=0 & t<=n;
t=t(valid); m=m(valid,:); slope=slope(valid,:);
% |C|, X and Y <= W * max(sum(x^2),sum(y^2)), via Cauchy-Schwarz.
if q*W*max(fy,max(m(:,3)))>4200000000, return, end
c=W*m(:,1)-sy*m(:,2);
v=m(:,2); f=W*m(:,3);
cs=W*slope(:,1)-sy*slope(:,2);
vs=slope(:,2); fs=W*slope(:,3);
py=uint64(p*Y);
ok=stepCompare64(c,f-v.^2,q,p,py);
if n==0
    if ok, answ=int64([1 1]); end
    done=true; return
end
% On a cell, max(C,0)^2 is convex and X is concave. Two misses
% certify the entire interval. Two hits need a lower bound.
j=find(ok(1:end-1) | ok(2:end));
left=t(j); right=t(j+1);
hits=zeros(0,2); budget=8*numel(t)+1024;
while ~isempty(j)
    budget=budget-numel(j);
    if budget<0, return, end
    a=left-t(j); b=right-t(j);
    ca=c(j)+a.*cs(j); cb=c(j)+b.*cs(j);
    va=v(j)+a.*vs(j); vb=v(j)+b.*vs(j);
    fa=f(j)+a.*fs(j); fb=f(j)+b.*fs(j);
    first=stepCompare64(ca,fa-va.^2,q,p,py);
    last=stepCompare64(cb,fb-vb.^2,q,p,py);
    near=max(0,max(min(va,vb),-max(va,vb)));
    allok=stepCompare64(min(ca,cb),max(fa,fb)-near.^2,q,p,py);
    take=(first|last) & (right-left<=1 | allok);
    hits=[hits;left(take)+~first(take),right(take)-~last(take)]; %#ok<AGROW>
    cut=(first|last) & ~take;
    mid=floor((left(cut)+right(cut))/2);
    j=[j(cut);j(cut)];
    left=[left(cut);mid]; right=[mid;right(cut)];
end
if ~isempty(hits)
    hits=sortrows(hits,1);
    fin=cummax(hits(:,2));
    brk=hits(2:end,1)>fin(1:end-1)+1;
    answ=int64([hits([true;brk],1),fin([brk;true])]+1);
end
done=true;
end

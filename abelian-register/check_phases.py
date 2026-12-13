"""Independent finite oracle. Use only integer observations and true sums."""
from itertools import product
from math import comb
import json


def small():
    # Z/5, t=2,N=5,D=1. Normalize f(0)=0, absorbing constants in the decoder.
    # Any local collision of width >1 is impossible since both rows have
    # a collision and their diameters add. This prunes the Cartesian product.
    rows=[(0,)+x for x in product(range(5),repeat=5)]
    keep=[x for x in rows if all(x[i]!=x[j] for i in range(6) for j in range(i-1))]
    def ok(a,b):
        lo,hi=[12]*5,[-1]*5
        for i,j in product(range(6),repeat=2):
            k=(a[i]+b[j])%5
            lo[k]=min(lo[k],i+j)
            hi[k]=max(hi[k],i+j)
            if hi[k]-lo[k]>2:
                return False
        return True
    winners=[(a,b) for a,b in product(keep,repeat=2) if ok(a,b)]
    expected=[tuple((j//2*d)%5 for j in range(6)) for d in range(1,5)]
    assert set(winners)=={(q,q) for q in expected}
    return dict(normalized_pairs=len(rows)**2,after_necessary_filter=len(keep)**2,
                optimal=len(winners),winning_rows=expected)


def ranges(g,c,t,hs):
    # Dynamic programming over true sums, exact extrema for each group value.
    n=g*(c+1)-1
    v={0:(0,0)}
    for h in hs+[0]*(t-len(hs)):
        one={}
        for x in range(n+1):
            z=(x+h)//g
            one[z]=(one.get(z,(x,x))[0],x)
        nxt={}
        for s,(u,w) in v.items():
            for z,(a,b) in one.items():
                x,y=nxt.get(s+z,(u+a,w+b))
                nxt[s+z]=min(x,u+a),max(y,w+b)
        v=nxt
    D=(g-1)*t//2
    a=sum(h>0 for h in hs)
    M=c*t+1+a
    assert set(v)==set(range(M))
    for k,(lo,hi) in v.items():
        low=max(0,hi-D)
        high=lo+D
        assert low<=max(0,g*k+D-sum(hs))<=high
        assert (low==high)==(a<=k<=c*t)
    # With one fewer state, the two end words alone contradict the budget.
    assert v[M-1][1]-v[0][0]>2*D
    return dict(g=g,c=c,t=t,shifted=a,states=M,unique=sum(lo+D==max(0,hi-D)
        for lo,hi in v.values()))


if __name__=='__main__':
    out=dict(small=small(),byte_examples=[ranges(32,7,256,[1+(7*i)%31 for i in range(j)])
        for j in (0,1,7,31,81,86)],phase_count_1874=sum(comb(256,j)*31**j for j in range(82)),
        phase_count_1824=sum(comb(256,j)*31**j for j in range(32)))
    print(json.dumps(out,indent=2))

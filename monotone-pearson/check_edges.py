"""Exact all-length potentials for the two-end existence test.

No search or numerical approximation is used in this verifier.
"""
from math import isqrt
from itertools import product
import json
from pathlib import Path

RATE=105000
UNIT=100000


def certify(word,f,pi):
    h=len(word)-1
    H=1<<h
    d=sum(v for v in f if v>0)
    assert len(f)==h+1 and all(type(v) is int for v in f+pi)
    assert all(t>=0 if b=='1' else t<=0 for t,b in zip(f,word))
    assert sum(f)==0 and d>0 and len(pi)==H and min(pi)==0 and max(pi)<RATE
    assert pi==pi[::-1]
    T=[u*d*d for u in pi]
    limit=RATE*d*d
    vals=[sum(u*((x>>j)&1) for j,u in enumerate(f))for x in range(2*H)]

    def moment(x,n):
        a=[vals[(x>>i)%(2*H)] for i in range(n)]
        return sum(a),sum((2*i+1-n)*y for i,y in enumerate(a))

    def grow(n,i,j,s,t):
        n+=1
        r=max(1,n*n-1)
        for x in (j,j+H):
            v=vals[x]
            u,w=s+v,t-s+(n-1)*v
            b=x>>1
            assert (r*u*u+3*w*w)*UNIT<=(limit+T[b]-T[i])*n*r
            if n+1<h:
                grow(n,i,b,u,w)

    # Choose the first bit to be zero, by complement symmetry.
    for i in range(0,H,2):
        grow(0,i,i,0,0)
    # For n>=h all interior bits have equal coefficients in each
    # moment. Convexity reduces to all-zero and all-one fillings, and
    # complementing both states reduces these to just the zero filling.
    left=[moment(i,h)for i in range(H)]
    right=[moment(i<<h,h)for i in range(H)]
    A=[(s,v,moment(i,h+1)[1]-v)for i,(s,v)in enumerate(left)]
    B=[(s,v,moment(i<<(h+1),h+1)[1]-v)for i,(s,v)in enumerate(right)]
    extra=0
    for i,(s0,t0,m0)in enumerate(A):
        base=limit-T[i]
        for j,(s1,t1,m1)in enumerate(B):
            a=base+T[j]
            s=s0+s1
            m=m0+m1
            v=t0+t1-h*m
            # Slack at n is a*n^3+b*n^2+c*n+d0, a>0.
            b= -UNIT*(s*s+3*m*m)
            c= -a-6*UNIT*m*v
            d0=UNIT*(s*s-3*v*v)
            assert ((a*h+b)*h+c)*h+d0>=0
            if 3*a*h+b>=0 and (3*a*h+2*b)*h+c>=0:
                continue
            g=b*b-3*a*c
            if g>0:
                # Check both integers straddling the local minimum.
                extra+=1
                x=max(h,(-b+isqrt(g))//(3*a))
                for y in (x,x+1):
                    assert ((a*y+b)*y+c)*y+d0>=0
    return dict(span=max(pi),short=H*(H-2)//2,tails=H*H,stationary=extra)


def main():
    data=json.loads(Path(__file__).with_name('edge_filters.json').read_text())
    out={}
    for word,(f,t) in data.items():
        out[word]=certify(word,f,t+t[::-1])
    records={}
    for tail in product('01',repeat=6):
        word='0000001'+''.join(tail)
        records[word]=next(v for v in data if v in word)
    print(json.dumps(dict(price=RATE,unit=UNIT,filters=out,exclusions=records,
                          total_short=sum(v['short'] for v in out.values()),
                          total_tails=sum(v['tails'] for v in out.values())),
                     indent=1,sort_keys=True))


if __name__=='__main__':
    main()

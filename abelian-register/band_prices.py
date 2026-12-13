"""Search for exact rational certificates. Only search requires z3-solver.
The standalone checker replays integer inequalities; Lean checks them separately.
"""
import argparse
from fractions import Fraction as F
from math import gcd, lcm
import json


def levels(n):
    """Pairs (residual, nonzero levels) at every jump of the row bound."""
    r=0
    while r<=n:
        q=n//(r+1)
        yield r,q
        r=n//q if q else n+1


def support(n,c):
    r=n//(c+1)
    jump=n+1-(r+1)*c
    if c<2 or not 1<=jump<=r+1:
        return None
    lo,hi=F(0),F(jump)
    for x,q in levels(n):
        if q>c:
            lo=max(lo,F(r-x,q-c))
        elif q<c:
            hi=min(hi,F(x-r,c-q))
        elif x<r:
            return None
    if hi<=0 or lo>hi:
        return None
    return hi.denominator,hi.numerator


def optimize(n,c,step):
    from z3 import Real,Optimize,sat
    r=n//(c+1)
    jump=n+1-(r+1)*c
    A,C,P,J=map(Real,'ACPJ')
    o=Optimize()
    o.add(A>=0,C>=0,P>=0,J>=0)
    for x,q in levels(n):
        y=A*x+C*q
        o.add(2*P<=2*y+C)
        w=int(q>=c) if step else q
        o.add(P<=y+J*(w if q>=2 else 0))
    room=P-A*r-C*c
    slope=A*jump-C
    if step:
        o.add(room==1)
        obj=slope+(c-1)*J
    else:
        o.add(2*room-J*c==1)
        obj=2*slope-J
    o.minimize(obj)
    if o.check()!=sat:
        raise ArithmeticError((n,c,step))
    m=o.model()
    xs=[m.eval(x).as_fraction() for x in (A,C,P,J)]
    z=lcm(*(v.denominator for v in xs))
    out=[int(v*z) for v in xs]
    return out


def record(n,c):
    a,b=support(n,c)
    r=n//(c+1)
    jump=n+1-(r+1)*c
    return [c,r,jump,a,b,*optimize(n,c,False),*optimize(n,c,True)]


def verify(n,row):
    c,r,jump,a,b,A,C,P,J,U,V,K,H=row
    assert all(type(i) is int and i>=0 for i in row)
    assert c>=2 and (r+1)*c+jump==n+1 and 1<=jump<=r+1
    assert a>0 and 0<b<=a*jump and H>0
    assert 2*(P-A*r-C*c)>J*c and K>U*r+V*c
    for x in range(n+1):
        q=n//(x+1)
        assert a*r+b*c<=a*x+b*q
        for alpha,beta,p,w in ((A,C,P,J*q),(U,V,K,H*int(q>=c))):
            y=alpha*x+beta*q
            assert 2*p<=2*y+beta and p<=y+(w if q>=2 else 0)


def eligible(row,t,k):
    """Sufficient conditions at the most expensive excluded integer radius."""
    c,r,jump,a,b,A,C,P,J,U,V,K,H=row
    if not 0<=k<=t:
        return False
    if k==0:
        return True
    M=c*t+1-k
    twice=2*((r*t+jump*k-1)//2)
    need=max(2,(c-1)*k)
    return (2*(A*twice+C*M)+J*M<2*(P*t+C+J)
            and U*twice+V*M+H*need<=K*t+V+H-1)


def allrows(n):
    for c in sorted(q for _,q in levels(n) if support(n,q)):
        row=record(n,c)
        verify(n,row)
        yield row


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('n',type=int,nargs='?',default=255)
    n=ap.parse_args().n
    print(json.dumps(list(allrows(n)),separators=(',',':')).replace('],[','],\n['))

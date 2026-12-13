"""Exhaustive bounds and exact fallback checks, including equality and large DC."""
from itertools import product
from fractions import Fraction
from random import Random
import json
from certified_match import bracket, certified, project, Signal
from ramp_match import matches
from check_matches import direct


def points(intervals):
    return {i for a,b in intervals for i in range(a,b+1)}


def form(a,base=0):
    values=[base]
    for d in a:
        values.append(values[-1]+d)
    return values,[(1,x,0) for x in values]


def check():
    profiles=scores=ambiguous=0
    def trial(x,y,blocks,q):
        nonlocal profiles,scores,ambiguous
        a,X=form(x,10**22)
        b,Y=form(y,-10**25)
        yes,maybe,err=bracket(X,Y,q,blocks)
        exact=direct(a,b,q)
        assert points(yes)<=points(exact)<=points(maybe)
        assert exact==certified(X,Y,q,blocks)
        P,S,offset,volume=project(Signal(Y),blocks)
        p=[v+i*d for n,v,d in P.ramps for i in range(n)]
        W=len(b)
        for i in range(len(a)-W+1):
            delta=sum(u*(S*v-w) for u,v,w in zip(a[i:],b,p))-offset
            assert 12*abs(delta)<=S*volume
            scores+=1
        profiles+=1
        ambiguous+=yes!=maybe
    for a in product([3,4,5],repeat=4):
        for b in product([3,4,5],repeat=2):
            for k in (1,2,3):
                trial(a,b,k,Fraction(9999,10000))
    rng=Random(991)
    for _ in range(120):
        W=rng.randrange(2,40)
        x=[rng.randrange(3,6) for _ in range(W+5)]
        y=[rng.randrange(3,6) for _ in range(W-1)]
        trial(x,y,rng.randrange(1,W+1),Fraction(rng.randrange(9900,10001),10000))
    # The analytic raw covariance error bound is attainable.
    y=[(13,0,3)]
    P,S,C,T=project(Signal(y),1)
    exact=sum((3*i)**2 for i in range(13))*S
    got=sum(3*i*(P.ramps[0][1]+4*S*i) for i in range(13))+C
    assert 12*abs(exact-got)==S*T
    return dict(profiles=profiles,windows=scores,uncertain_profiles=ambiguous,
                equality_witness=True)


if __name__=='__main__':
    print(json.dumps(check(),indent=2))


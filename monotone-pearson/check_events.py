from fractions import Fraction
from random import Random
import json
from event_screen import sandwich,condensed
from check_certified import points
from ramp_match import Signal,pieces,dot_at,matches
from literal_pearson import side,setup
from monotone_sum import CUT


def runs(rng,n,scale):
    x=rng.randrange(-10**25,10**25)
    data=[]
    for _ in range(n):
        k=rng.randrange(1,scale+1)
        d=rng.randint(3,5)
        data.append((k,x,d))
        x+=(k-1)*d+rng.randint(3,5)
    return data


def check():
    rng=Random(776)
    covered=active=windows=0
    for _ in range(145):
        a=runs(rng,rng.randint(4,16),21)
        b=runs(rng,rng.randint(1,6),16)
        x,y=Signal(a),Signal(b)
        if y.n>x.n: continue
        W=y.n
        gamma=rng.choice([Fraction(1,20),Fraction(1,9999),Fraction(1,10**10)])
        lim=rng.choice([CUT,Fraction(99,100),Fraction(1,2)])
        lo,hi,c=sandwich(a,b,lim,gamma)
        target=matches(a,b,lim)
        assert points(lo)<=points(target)<=points(hi)
        xp=[v+i*d for n,v,d in a for i in range(n)]
        yp=[v+i*d for n,v,d in b for i in range(n)]
        last=0
        for i,j,p,e in condensed(x,y,gamma):
            assert last==i<j and 8*e<=gamma*W**3
            last=j
            for k in range(i,j):
                truth=sum(u*v for u,v in zip(xp[k:],yp))
                err=abs(truth-dot_at(p,k+W-1))
                assert err<=e
                active+=bool(err)
                windows+=1
        assert last==x.n-W+1
        covered+=1
    examples=[]
    for m in [1,2,4,8,16]:
        rows=[[0]]*m
        a=side(rows,0,False,True)
        b=side(rows,0,True,True)
        _,step,_,W,_=setup(m,1,0,True)
        gap=Fraction(1,2*W**3)
        lo,hi,k=sandwich(a,b,CUT,gap)
        assert lo==hi==[(j*step,j*step) for j in range(m*m)]
        examples.append(dict(m=m,W=W,gap_den=gap.denominator,intervals=len(lo),runs=len(a)+len(b)))
    large=[]
    for gamma in [Fraction(1,100),Fraction(1,10000),Fraction(1,1000000)]:
        rng=Random(312)
        a,b=runs(rng,150,10**7),runs(rng,100,10**7)
        e=sum(1 for _ in pieces(Signal(a),Signal(b)))
        l,h,c=sandwich(a,b,CUT,gamma)
        ref=matches(a,b,CUT)
        assert all(any(x<=u<=v<=y for x,y in outer) for inner,outer in
            [(l,ref),(ref,h)] for u,v in inner)
        large.append(dict(gamma_den=gamma.denominator,full=e,condensed=c,agree=l==h))
    return dict(profiles=covered,windows=windows,nonzero_errors=active,output_family=examples,large=large)


if __name__=='__main__':
    print(json.dumps(check(),indent=2))


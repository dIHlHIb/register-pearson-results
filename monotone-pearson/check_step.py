"""Exercise all boundaries in the constant-run sweep against two oracles."""
import json
from fractions import Fraction
from itertools import product
from random import Random
from check_matches import dense, direct
from ramp_match import Signal, cubic_matches, matches
from step_sweep import report, impulses, shifted_dot
from edge_period import common_period, moment_period, shortest, tile


def replay():
    checked=shift=0
    def compare(x,y,tau):
        nonlocal checked,shift
        a,b = dense(x),dense(y)
        expected = direct(a,b,tau)
        assert matches(x,y,tau)==expected
        if len(set(b))>1 and tau<1:
            assert cubic_matches(Signal(x),Signal(y),tau)==expected
        checked+=1
        shift+=len(a)-len(b)+1

    for x in product(range(2),repeat=6):
        for y in product(range(2),repeat=3):
            for tau in (Fraction(0),Fraction(1,2),Fraction(99,100),Fraction(-1),Fraction(-1,2)):
                compare([(1,u,7) for u in x],[(1,v,-3) for v in y],tau)
    rng=Random(873316)
    def sample(n):
        dc=rng.choice([0,-8,10**30,-10**30])
        while n:
            k=min(rng.randint(1,6),n)
            yield k,dc+rng.randrange(-4,5),0
            n-=k
    for _ in range(1800):
        w=rng.randrange(1,23)
        x=list(sample(w+rng.randrange(22)))
        y=list(sample(w))
        compare(x,y,rng.choice([Fraction(rng.randrange(101),100),Fraction(0),
                                Fraction(1),Fraction(1,2),Fraction(9999,10000)]))
    for _ in range(800):
        x=[(rng.randrange(2,9),rng.randrange(-6,7),rng.randrange(-4,5)) for _ in range(7)]
        y=[(rng.randrange(1,6),rng.randrange(-5,6),rng.randrange(-2,3)) for _ in range(2)]
        compare(x,y,Fraction(-rng.randrange(1,101),100))
    for _ in range(600):
        n=10**18+rng.randrange(10**9)
        a,b,c,d,e,f = [rng.randrange(-10**8,10**8) for _ in range(6)]
        x=[(n,a,0),(n,b,0),(n,c,0),(n,a,0)]
        y=[(n+1,d,0),(3,e,0),(n-17,f,0)]
        tau=Fraction(rng.randrange(-1000,1000),1000)
        assert matches(x,y,tau)==cubic_matches(Signal(x),Signal(y),tau)
    for _ in range(12000):
        c,s,v,h,d = [rng.randint(-12,12) for _ in range(5)]
        q=rng.randrange(1,9)
        z=rng.randrange(9)
        n=rng.randint(1,50)
        out=[]
        report(out,0,n,c,s,v,h,d,q,z)
        got=[i for a,b in out for i in range(a,b+1)]
        assert got==[i for i in range(n) if c+i*s>0 and q*(c+i*s)**2>z*(v+i*h-(i*d)**2)]
    one=many=0
    def brute(seq,offsets,n):
        return next((p for p in range(1,n//2+1) if all(
            seq[j:j+n-p]==seq[j+p:j+n] for j in offsets)),0)
    for length in range(1,13):
        for seq in product(range(2),repeat=length):
            jumps=[(i,seq[i]-seq[i-1]) for i in range(1,length) if seq[i]!=seq[i-1]]
            assert shortest(jumps,0,length)==brute(seq,[0],length)
            one+=1
    for _ in range(5000):
        w,n=rng.randint(1,18),rng.randint(1,39)
        offsets=sorted({0,w,rng.randint(0,w),rng.randint(0,w)})
        data=[rng.randrange(-2,3) for _ in range(rng.randint(1,w+n))]
        seq=(data*(w+n))[:w+n]
        jumps=[(i,seq[i]-seq[i-1]) for i in range(1,n+w) if seq[i]!=seq[i-1]]
        assert common_period(jumps,offsets,n)==brute(seq,offsets,n)
        many+=1
    # In the first case the edge slices repeat but window mass drifts.
    for right in [2,1]:
        x=[(1,a,0) for a in [0,1]*10]+[(100,7,0)]+[(1,a,0) for a in [0,right]*10]
        y=[(30,0,0),(30,1,0),(60,0,0)]
        u,v=Signal(x),Signal(y)
        j=impulses(u)
        assert common_period(j,[0,30,60,120],20)==2
        p=moment_period(u,v,j,impulses(v,True),shifted_dot(u,v,0),*u.prefix(120))
        assert p==(2 if right==1 else 0)
        compare(x,y,Fraction(-1,3))
    for _ in range(280):
        n=rng.randint(3,17)
        x=[(1,rng.randint(-4,4),0) for _ in range(n)]*7
        y=list(sample(n*2))
        compare(x,y,Fraction(rng.randint(-4,4),4))
    assert tile([(0,0),(3,4)],5,12)==[(0,0),(3,5),(8,10)]
    assert tile([(0,2)],3,10**18)==[(0,10**18-1)]
    # Two separated nonconstant slices with coprime fundamental periods.
    seq=[0,1]*15+[1,2,3]*10
    jumps=[(i,seq[i]-seq[i-1]) for i in range(1,len(seq)) if seq[i]!=seq[i-1]]
    assert common_period(jumps,[0,30],30)==6
    return dict(binary_slices=one,multiple_slices=many,small_cases=checked,dense_windows=shift,long_cases=600,polynomial_cases=12000)


if __name__=="__main__":
    print(json.dumps(replay(),indent=2))

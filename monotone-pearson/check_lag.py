"""Small dense oracle, arbitrary-size ramps and interval boundaries."""
from fractions import Fraction as F
from itertools import product
from random import Random
import json
import lag_two as lag
from ramp_match import Signal,matches
from bench_lag import profile


def expand(ramps):
    return [a+i*d for n,a,d in ramps for i in range(n)]


def oracle(x,y,t):
    out = []
    W = len(y)
    Y = W*sum(v*v for v in y)-sum(y)**2
    for i in range(len(x)-W+1):
        row = x[i:i+W]
        X = W*sum(u*u for u in row)-sum(row)**2
        if X*Y==0:
            continue
        C = W*sum(u*v for u,v in zip(row,y))-sum(row)*sum(y)
        sign = (C*t.denominator)**2-X*Y*t.numerator**2
        yes = (C>0 and sign>0) if t>=0 else (C>=0 or sign<0)
        if yes:
            if out and out[-1][1]+1==i:
                out[-1] = (out[-1][0],i)
            else:
                out.append((i,i))
    return out


def main():
    rng = Random(226011)
    trials = totals = residuals = 0
    def check(x,y,ts):
        nonlocal trials,totals,residuals
        u,v = expand(x),expand(y)
        ds = dict(lag.defects(Signal(x)))
        assert ds=={i:d for i in range(len(u)-3)
                    if (d:=u[i+3]-u[i+2]-u[i+1]+u[i])}
        C = []
        for L,R,c in lag.cells(Signal(x),Signal(y),{}):
            assert L==len(C)
            for j in range(L,R):
                d = sum(a*b for a,b in zip(u[j:],v))
                assert lag.cubic(*c,j-L)==d
                C.append(d)
        assert len(C)==len(u)-len(v)+1
        residuals += len(C)
        for t in ts:
            ref = oracle(u,v,t)
            assert lag.matches(x,y,t)==ref
            trials += 1
            totals += len(C)
    def singleton(seq):
        return [(1,a,17) for a in seq]
    for x in product((-1,1),repeat=6):
        for y in product((-1,1),repeat=3):
            check(singleton(x),singleton(y),[F(-1),F(-1,2),F(0),F(1,2),F(1)])
    def ramps(n):
        out = []
        while n:
            k = min(n,rng.randint(1,21))
            out.append((k,rng.randint(-20,20),rng.randint(-9,9)))
            n -= k
        return out
    for _ in range(500):
        n = rng.randint(2,130)
        w = rng.randint(1,n)
        check(ramps(n),ramps(w),[F(-1),F(-3,7),F(0),F(3,7),F(1)])
    for k in range(1,10):
        x = [(2,3*i,3+(-1)**i) for i in range(4,15+k)]
        check(x,[(3,10,-1),(2,-1,2)],[F(-1,3),F(1,3)])
    # Exact equality and one-unit perturbations, including a constant
    # window and artificial boundaries in an otherwise affine run.
    B = 2**200
    targets = [F(-5,10),F(5,10),F(499999,10**6),F(-500001,10**6)]
    for n in range(5):
        for j in range(12):
            w = 9+j
            x = [(1,rng.randint(-B,B),rng.randint(-B,B)) for _ in range(w+n)]
            y = [(1,rng.randint(-B,B),-B) for _ in range(w)]
            check(x,y,targets)
        check([(5,B,-3*B),(6,-14*B,-3*B),(n+1,-32*B,-3*B)],[(12,1,1)],targets)
    check(singleton([0,1,0,0,0,0,1,1,0,0,1,0]),singleton([1,0,0]),targets)
    check(singleton([0,1,0,0,0,0,1,1,0,0,1,0]),singleton([0,1,1]),targets)
    huge = 2**58
    x = [(huge,12,2),(huge,5,-3),(100,-100,0),(huge,-5,3)]
    y = [(huge//3,-12,4),(huge//5,1,-9),(117,2,0)]
    huge_rows = []
    for t in map(F,['-1','-17/20','0','1/5','7/10','1']):
        actual = lag.matches(x,y,t)
        assert actual==matches(x,y,t)
        huge_rows.append([str(t),len(actual)])
    a,b,_,t = profile()
    stats = {}
    assert lag.matches(a,b,t,stats=stats)==[(i,i) for i in range(0,331,2)]
    assert lag.matches(a,b,t,cap=stats['pairs'])==[(i,i) for i in range(0,331,2)]
    try:
        lag.matches(a,b,t,cap=stats['pairs']-1)
    except lag.PairLimit:
        pass
    else:
        raise AssertionError('expected pair cap')
    # A linear trend of either sign, with an enormous number of starts.
    assert lag.matches([(huge,19,3)],[(50,-2,3)],F(1,2))==[(0,huge-50)]
    assert lag.matches([(huge,19,-3)],[(50,-2,3)],F(-1))==[]
    print(json.dumps(dict(dense_tests=trials,dense_windows=totals,
                          cubic_dots=residuals,large=huge_rows,profile=stats),
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()

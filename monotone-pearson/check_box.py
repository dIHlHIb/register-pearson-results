"""Integer oracle for the adaptive box convolution. No floating point scores."""
from fractions import Fraction
from random import Random
from collections import Counter
import json
from box_grid import certificate, solve, sweep, Index, Signal
from ramp_match import matches


def dense(x):
    return [a+i*d for n,a,d in x.ramps for i in range(n)]


def pointset(intervals):
    return {k for a,b in intervals for k in range(a,b+1)}


def check():
    rng = Random(121309)
    counts = Counter()
    def audit(x,y,seg):
        z,t = dense(x),dense(y)
        W = len(t)
        for a,b,read,e,scale in seg:
            for i in range(a,b):
                win = z[i:i+W]
                true = sum(p*q for p,q in zip(win,t))
                E = (W*sum(p*p for p in win)-sum(win)**2)*sum(p*p for p in t)
                assert abs(read(i)-scale*true) <= e, (win,t,i,true,read(i),e)
                assert E == 0 or (2*e*G)**2*W < scale**2*E
                counts['full_windows'] += 1
                counts['inexact_centers'] += int(read(i) != scale*true)
    def runs(n):
        while n:
            h = rng.randint(1,n)
            a,d = rng.randrange(-11,12),rng.randrange(-4,5)
            if rng.randrange(7) == 0:
                a *= 2**rng.randrange(20,80)
            yield h,a,d
            n -= h
    for it in range(70):
        W = rng.randint(2,36)
        G = rng.choice((1,2,17,65536))
        x = list(runs(W+rng.randrange(W+1)))
        y = list(runs(W))
        threshold = Fraction(rng.randrange(11),10)
        ref = matches(x,y,threshold)
        for mode in ('text','dual','auto'):
            stats = {}
            yes,maybe = certificate(x,y,G,threshold,rng=rng,mode=mode,initial=8,
                                    stats=stats,audit=audit)
            assert pointset(yes) <= pointset(ref) <= pointset(maybe)
            counts.update(stats)
            counts['certified'] += int(yes==maybe)
            counts['calls'] += 1
        answer,flag = solve(x,y,G,threshold,rng=Random(it),audit=audit)
        assert answer == ref
        counts['production_checks'] += 1
        counts['production_certified'] += int(flag)
    # Directly stress the signed moment routes with deliberately small tables.
    for trial in range(130):
        B = 1 << rng.randrange(6)
        seq = list(runs(rng.randint(2,185)))
        index = Index(Signal(seq))
        Y = dense(index.signal)
        X = []
        anchors = []
        for k in range(rng.randint(1,9)):
            a,d = rng.randrange(-31,32),rng.randrange(-12,13) if B>1 else 0
            m = max(abs(a),abs(a+(B-1)*d))
            if m:
                anchors.append((k*B,m,a,d))
            X.extend(a+i*d for i in range(B))
        if not anchors:
            continue
        budget = rng.choice((0,50,5000,50000,5000000,2**45))
        stats = Counter()
        seg = sorted(sweep(anchors,index,B,budget,1,len(X)+len(Y),rng,stats,2))
        last = 1
        for u,v,a,d,e in seg:
            assert u == last
            last = v
            for q in range(u,v):
                val = sum(X[i]*Y[q-1-i] for i in range(max(0,q-len(Y)),min(q,len(X))))
                assert abs(a+d*q-val) <= e <= budget, (B,u,q,v,a,d,e,val,anchors,seq)
                counts['atom_positions'] += 1
                counts['nonzero_errors'] += int(a+d*q != val)
        assert last == len(X)+len(Y)
        counts.update(stats)
    # A boundary straddling a very large and a very small component.
    x = [(12,1,0),(1,2**90,0),(9,-3,1),(2,0,0)]
    y = [(5,1,0),(7,0,0)]
    G = 20
    for x,y in [(x,y), ([(19,3,0)],[(7,3,2),(3,4,-1)]),
                ([(6,0,1),(5,9,1)],[(6,1,0)])]:
        assert solve(x,y,G,rng=rng,audit=audit)[0] == matches(x,y,Fraction(9999,10000))
    for it in range(100):
        W = rng.randint(2,15)
        G = 2
        x = list(runs(W*rng.randint(3,17)+it%W))
        y = list(runs(W))
        tau = Fraction(it%7,6)
        want = matches(x,y,tau)
        yes,maybe = certificate(x,y,G,tau,rng=rng,audit=audit)
        assert pointset(yes) <= pointset(want) <= pointset(maybe)
        got,flag = solve(x,y,limit=tau,rng=rng)
        assert got == want
        counts['long_checks'] += 1
        counts['long_certified'] += int(flag)
    assert solve([(10**12,7,4)],[(10**9+1,5,3)])[0] == [(0,10**12-10**9-1)]
    assert counts['nonzero_errors'] and counts['retries'] and counts['accepted_hash']
    return dict(sorted(counts.items()))


if __name__ == '__main__':
    print(json.dumps(check(),indent=2))

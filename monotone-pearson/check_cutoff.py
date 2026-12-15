"""Exact tests of retained jumps, the finite switch cutoff and its witnesses."""
from fractions import Fraction
from itertools import product
import json
from random import Random

from binary_cutoff import (Signal, beyond, coefficients, constant_if_promised,
                           first_dot, last_count, witness)
from check_alphabet import compare, parts
from check_cubic import ramps, values
from ramp_match import matches


def selector(u,v,cuts):
    # Unit jump positions on one oriented edge.
    d = [b-a for a,b in zip(u,u[1:])]
    pick = []
    for i,j in cuts:
        order = 1 if v[i] <= v[j-1] else -1
        pending = []
        for p in range(i,j):
            if not d[p]:
                continue
            if pending and d[pending[-1]] == order and d[p] == -order:
                pending.pop()
            else:
                pending.append(p)
        assert len(pending) <= 2
        pick.extend(pending)
    delta = sum(d)
    assert len(pick)+abs(delta) <= 2*len(cuts)
    assert sum(d[p] for p in pick) == delta
    assert sum(d[p]*v[p] for p in pick) >= sum(x*y for x,y in zip(d,v))
    W = len(v)
    C = sum(u[:-1])+sum(u[1:])
    m = [W*(a+b)-C for a,b in zip(u,u[1:])]
    assert sum(d[p]*m[p] for p in pick) == delta*(W-C)
    a,b = sum(u[:-1]),sum(u[1:])
    assert sum(j*j for j in m) == (2*W*(a*(W-a)+b*(W-b))-
                                    W*W*sum(abs(t) for t in d)+W*delta*delta)


def small():
    rng = Random(913)
    tests = 0
    for W in range(2,10):
        for bits in product((0,1),repeat=W+1):
            for v in ([i*i-2*W for i in range(W)],[-2*i for i in range(W)],
                      values(list(ramps(W,rng)))):
                cuts = [(0,W)] if all(a <= b for a,b in zip(v,v[1:])) or all(
                    a >= b for a,b in zip(v,v[1:])) else list(parts(v))
                selector(bits,v,cuts)
                tests += 1
    return tests


def profile(x,y,G,tau):
    """Use merged integer dot products, independently of the profile formulas."""
    p = Signal(y)
    W = p.n
    Y = W*p.squares[-1]-p.sums[-1]**2
    assert p.n > 0 and Y > 0
    X = []
    for i in (0,1):
        a = list(x)
        if i:
            n,u,d = a.pop(0)
            if n > 1:
                a.insert(0,(n-1,u+d,d))
        z = Signal(a)
        u,v = z.prefix(W)
        X.append(W*v-u*u)
        C = W*first_dot(z,p)-u*p.sums[-1]
        side = 2*i-1
        f = tau+Fraction(side,G)
        assert side*compare(C,X[-1]*Y,f.numerator,f.denominator) >= 0
    assert X[0] == X[1] and X[0] > 0
    return Fraction(X[0],W)


def main():
    records = []
    for k,G,W,tau in [(36,32,10**6,Fraction(0)),(64,32,10**6,Fraction(-1,3)),
                     (100,24,10**6,Fraction(1,2)),(2**16,4096,2**42,Fraction(1,2))]:
        w = k-3
        N = last_count(w,W,G,tau)
        x,y = witness(w,W,N,G,tau)
        assert max(len(x),len(y)) <= k
        V = profile(x,y,G,tau)
        assert V == Fraction(N*(W-N),W) and not beyond(k,V,G,tau)
        if k <= 100:
            assert matches(x,y,tau) == [(1,1)]
            assert constant_if_promised(x,y,G,tau) is None
        upper = last_count(k,W,G,tau)
        assert upper < W//2 and beyond(k,Fraction((upper+1)*(W-upper-1),W),G,tau)
        records.append(dict(k=k,G=G,W=W,tau=str(tau),minority=N,
                            coeff=coefficients(w,W,N,G,tau),upper=upper,
                            text=len(x),template=len(y)))
    # Strictly separated, nonconstant windows. Both outcomes are exercised.
    W=2**40
    x=[(W//2,5,0),(W//2,12,0),(W//16,5,0)]
    for y in (x[:2],x[1::-1]):
        v = constant_if_promised(x,y,128,Fraction(-1,3))
        assert v == matches(x,y,Fraction(-1,3))
        assert v == ([(0,W//16)] if y[0][1] == 5 else [])
    print(json.dumps(dict(dual_checks=small(),profiles=records),indent=2,sort_keys=True))


if __name__ == '__main__':
    main()

"""Independent finite tests of the fixed-length and near-cutoff formulas."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
import json

from binary_cutoff import Signal, first_dot, last_count, rigid_if_promised, intervals, binary_floor, monotone_count
from check_alphabet import sq, compare


def rotate(a,j):
    return a[j:]+a[:j]


def cyclic_checks(stats):
    for d in range(1,12):
        for a in product(range(2),repeat=d):
            h = sum(a)
            if not 0 < 2*h <= d:
                continue
            overlap = [sum(x*y for x,y in zip(a,rotate(a,j))) for j in range(d)]
            assert sum(overlap) == h*h and 2*min(overlap) <= h
            for v in range(d):
                for j in range(d):
                    assert abs(overlap[v]-overlap[(v+j)%d]) <= 2*(h-overlap[j])
                    stats['overlap_inequalities'] += 1
    for step in (13,50,137):
        for copies in (1,3,8):
            a = ([1]*step+[0]*(step*2))*copies
            d,h = len(a),sum(a)
            for b in (2*copies,4*copies):
                if h < 6*b:
                    continue
                # Overlaps of repetitions of a rectangular pulse.
                O = [copies*max(0,step-min(j%(3*step),(-j)%(3*step))) for j in range(d)]
                q = [i for i in range(d) if 2*(h-O[i]) <= b]
                assert 1 in q and len(q) <= 24*b
                for i in range(h//(6*b)):
                    low = (h+1)//2+3*b*i
                    v = next(j for j in range(d) if low+b <= O[j] < low+2*b)
                    assert all(low <= O[(v+j)%d] < low+3*b for j in q)
                    stats['overlap_bands'] += 1


def rank_checks(stats):
    for tm in range(1,64):
        t = [i for i in range(6) if tm >> i & 1]
        for sm in range(1,256):
            s = {i for i in range(8) if sm >> i & 1}
            for e in range((len(t)+1)//2):
                shifts = [a for a in range(-5,8) if sum(j+a not in s for j in t) <= e]
                assert len(shifts) <= 2*max(0,len(s)-len(t)+3*e+1)
                stats['rank_instances'] += 1


def inserted(stats):
    for P,d,U,a,pad,q,H in product([6,10],[0,2,4],[1,2,7],[1,3],[0,11],[1,2],[1,17]):
        if q > a:
            continue
        L,T = 3*a,4*a
        W = T*P+pad+H
        pat = [U]+[0]*(P-1-d)+[1]*d
        raw = pat*(T+a)
        x = raw[1:a*P+1]+[0]*pad+raw[a*P+1:]
        pos = 2*a*P+pad
        x[pos:pos] = [1]*H
        assert len(x) == W+a*P-1
        ripple = [-1,1]*(q*P//2)
        for i in range(a*P):
            v = x[i:i+W]
            assert sum(v) == T*(U+d)+H and sq(v) == T*(U*U+d)+H
            assert sum(v[-(L*P+H):]) == L*(U+d)+H
            assert sum(u*z for u,z in zip(v[-q*P:],ripple)) == (-1)**i*q*U
            stats['inserted_windows'] += 1


def crop(runs,index):
    for length,a,d in runs:
        if index < length:
            yield length-index,a+d*index,d
            index = 0
        else:
            index -= length


def long_profile(W,k,G,threshold,u,n):
    N = last_count(k,W,G,threshold)
    b = N-u
    assert n%2 == 0 and 0 < n < b and n+b < W-2*u
    wave = [(2,0,1)]
    X = N*(W-N)
    if threshold:
        x = (wave*(n//2)+[(b-n,1,0)]+wave*(u+n//2)+
             [(W-b-2*u-n,0,0)]+wave*(n//2))
    else:
        H = N-u-n//2
        x = wave*(n//2)+[(H,1,0),(W-2*u-n-H,0,0)]+wave*(u+n//2)
    C = 2*X-(u+n)*W
    Y = 4*X-2*u*W
    p,t = threshold.numerator,threshold.denominator
    B = 2**64
    A = isqrt(B*B*p*p*X*(2*u*W)//(t*t*C*C-p*p*X*Y))
    if p < 0:
        A = -A
    y = ([(b,2*A,0)]+[(2,A-B,2*B)]*u+[(W-b-2*u,0,0)] if threshold else
         [(W-2*u,0,0)]+[(2,-B,2*B)]*u)
    sig = Signal(y)
    den = W*sig.squares[-1]-sig.sums[-1]**2
    assert den == A*A*Y+B*B*2*u*W
    for i in range(n+1):
        text = Signal(crop(x,i))
        a,g = text.prefix(W)
        v = W*first_dot(text,sig)-a*sig.sums[-1]
        side = (-1)**i
        assert a == N and W*g-a*a == X
        assert v == A*C+side*B*u*W
        assert side*compare(v,X*den,p*G+side*t,t*G) >= 0
    result = rigid_if_promised(x,y,G,threshold)
    if len(y) >= 256:
        assert result == (True,True,n+1)
        assert list(intervals(result)) == [(j,j) for j in range(0,n+1,2)]
        # A negative affine scaling of the template reverses every decision.
        inv = [(l,3-a,-d) for l,a,d in y]
        assert rigid_if_promised(x,inv,G,-threshold,floor=Fraction(X,W)) == (False,True,n+1)
    return dict(W=W,G=G,threshold=str(threshold),minority=N,gate=result,
                r=len(x),s=len(y),count=n//2+1,positions=n+1,
                coefficient=A,scale=B)


def sweep_checks(stats):
    def check(ramps):
        v = [a+i*d for n,a,d in ramps for i in range(n)]
        costs = [0]
        for j in range(1,len(v)+1):
            best = len(v)
            for i in range(j):
                w = v[i:j]
                if w == sorted(w) or w == sorted(w,reverse=True):
                    best = min(best,1+costs[i])
            costs.append(best)
        assert costs[-1] == monotone_count(Signal(ramps))
        stats['monotone_partitions'] += 1

    for n in range(1,9):
        for bits in product(range(2),repeat=n):
            x = [(2,3+4*a,4*(b-a)) for a,b in zip(bits[::2],bits[1::2])]
            if n%2:
                x.append((1,3+4*bits[-1],0))
            check(x)
            for W in range(1,n+1):
                counts = [sum(bits[j:j+W]) for j in range(n-W+1)]
                best = min(a*(W-a) for a in counts)
                assert W*binary_floor(Signal(x),W,3,4) == best
                stats['binary_floor_checks'] += 1
    for ramp in product([(1,0,0),(4,3,-1),(2,1,0),(3,2,3),(2,-1,-1)],repeat=4):
        check(ramp)


def main():
    stats = Counter()
    # Every one of the 19W+1 windows has exactly W/2 ones. With only
    # two nonzero opposite template entries, |rho| <= sqrt(2/W).
    W = 2**36
    text = [(W//2,4,0),(W//2,7,0)]*20
    pattern = [(1,1,0),(1,-1,0)]+[(1,0,0)]*29+[(W-31,0,0)]
    for sign in (-1,1):
        v = rigid_if_promised(text,pattern,32,Fraction(sign,2))
        assert v == (sign < 0,False,19*W+1)
        assert list(intervals(v)) == ([(0,19*W)] if sign < 0 else [])
    stats['constant_gate_starts'] = 19*W+1
    sweep_checks(stats)
    inserted(stats)
    rank_checks(stats)
    cyclic_checks(stats)
    examples = [long_profile(2**34,k,512,tau,u,n) for k,u,n,tau in [
        (124,126,40,Fraction(1,2)),(255,256,128,Fraction(-1,3)),
        (500,501,256,Fraction(0)),(1000,1001,512,Fraction(2,3))]]
    examples.append(long_profile(2**42,65533,4096,Fraction(1,2),65534,16))
    print(json.dumps(dict(checks=stats,many=examples),indent=2,sort_keys=True))


if __name__ == '__main__':
    main()

"""Check the variation charges and the full scale interpolation with integers."""
from collections import Counter
from fractions import Fraction as F
from random import Random
import json
from ramp_match import matches


def charges(rng, counts):
    r = rng.randint(1,8)
    x, seg = [], []
    for _ in range(r):
        h = rng.randint(1,13)
        a,d = rng.randint(-12,12), rng.randint(-4,4)
        seg.append((len(x),len(x)+h-1,d))
        x.extend(a+j*d for j in range(h))
    if len(x) < 3:
        return
    W = rng.randint(2,len(x)-1)
    y = [rng.randint(-7,7) for _ in range(W)]
    T = [W*z-sum(y) for z in y]
    B = sum(t*t for t in T)
    if not B:
        return
    T.append(0)  # Both T[-1] and T[W] are zero.
    P,Q = [F(0)]*r,[F(0)]*r
    counts['signals'] += 1
    counts['long_signals'] += int(len(x)>2*W)
    for i in range(len(x)-W):
        if any(a<=i and i+W<=b for a,b,_ in seg):
            counts['flat_edges'] += 1
            continue
        c = sum(x[i+1:i+W])
        z = [(W-1)*v-c for v in x[i:i+W+1]]
        Z = sum(v*v for v in z)
        p = q = change = 0
        for j,(a,b,d) in enumerate(seg):
            l,h = max(0,a-i),min(W,b-i)
            if h < l:
                continue
            n = h-l+1
            E = sum(t*t for t in z[l:h+1])
            assert n*max(z[l]**2,z[h]**2) <= 4*E
            assert n==1 or n**3*((W-1)*d)**2 <= 16*E
            val = z[l]*T[l-1]-z[h]*T[h]+(W-1)*d*sum(T[l:h])
            fee = T[l-1]**2+T[h]**2+F(sum(t*t for t in T[l:h]),n*n)
            assert val*val <= 48*E*fee
            P[j] += fee
            p += fee
            change += val
            if l==0 or h==W:
                Q[j] += F(1,n*n)
                q += F(1,n*n)
        assert change == sum((z[k+1]-z[k])*T[k] for k in range(W))
        assert change**2 <= 48*Z*p
        assert (z[0]**2+z[-1]**2)**2 <= 32*Z*Z*q
        counts['charged_edges'] += 1
    assert max(P)<=7*B and max(Q)<=4


def pulse(m,b,counts):
    L,S = 2*m,2*m*m
    W = S+4*m
    x = [(S,0,0),(b,1,0),(W-1-S-b,0,0)]
    y = [(W-L,0,0)]+[(1,2*(j%2)-1,0) for j in range(L)]
    total = square = b
    low,high = None,0
    for j in range(m):
        A = 1 << (j//b)
        x.extend([(1,A,0),(L-1,0,0)])
        total += A
        square += A*A
        E = W*square-total**2
        assert b*A*A <= 4*square <= 12*b*A*A
        assert 2*E >= W*square
        low = E if low is None else min(E,low)
        high = max(E,high)
        # Pearson squared = W*A^2/(L*E).
        assert L*E <= 6*b*m*W*A*A
        assert W*A*A*b*m <= 4*L*E
    assert (1 << (2*(m//b-1)))*low <= 24*high
    assert high <= 24*(1 << (2*(m//b-1)))*low
    assert matches(x,y,F(0)) == [(i,i) for i in range(0,S,2)]
    counts['guarded_families'] += 1
    counts['guarded_intervals'] += m*m
    counts['constant_range'] += int(m==b)


if __name__ == '__main__':
    rng, counts = Random(210409), Counter()
    for _ in range(500):
        charges(rng,counts)
    for m in [2,3,4,5,6,8,10,12,16,24,32,48,64,80]:
        for b in range(1,m+1):
            if m%b == 0:
                pulse(m,b,counts)
    print(json.dumps(dict(sorted(counts.items())),indent=2))

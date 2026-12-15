"""Independent integer prefix, grid, radius and classification tests."""
from collections import Counter
from fractions import Fraction
from itertools import accumulate
from random import Random
import json

from check_alphabet import compare, sq, tv
from cubic_grid import Signal, screen, solve, grid, norm
from prefix_grid import packets, prefix
from box_grid import Index
from ramp_match import matches


def values(runs):
    return [a+d*i for n,a,d in runs for i in range(n)]


def ramps(n,rng):
    while n:
        k = rng.randint(1,n)
        yield k,rng.randint(-31,31),rng.randint(-7,7)
        n -= k


def flatten(v):
    return {i for a,b in v for i in range(a,b+1)}


def trial(rng,stats,force):
    x = Signal(ramps(rng.randint(1,51),rng))
    y = Signal(ramps(rng.randint(1,45),rng))
    a,b = values(x.ramps),values(y.ramps)
    h = rng.randint(1,53)
    c,e,d = grid(x,h)
    F = tv(a)
    assert norm(d) <= h*F and norm(e) <= h*h*F
    s = len(x.ramps)+1
    assert norm(e)**2 <= 64*s*sq(a)*h**3
    assert norm(d)**2 <= 144*s*sq(a)*h
    u = rng.randint(0,1000)
    sample = list(packets(Index(x),u))
    approx = dict((i,v) for i,_,v,_ in sample)
    z = 0
    for i,v in enumerate(a):
        z += v-approx.get(i,0)
        assert abs(z) <= u
    assert sum(map(abs,approx.values())) <= norm(x)
    target = [0]*(x.n+y.n+3)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            target[i+j] += v*w
    target = list(accumulate(target))
    B = rng.choice([0,1,4,90,1000,norm(x)*norm(y)//rng.randint(1,9)])
    lo = rng.randint(0,len(target)//2)
    hi = rng.randint(lo+1,len(target))
    prev = lo
    for l,r,v,err in sorted(prefix(x,y,B,lo,hi,stats,rng,2 if force else 16)):
        assert l == prev and l < r and 0 <= err <= B
        for i in range(l,r):
            assert abs(target[i]-v) <= err
            stats['prefix_sites'] += 1
        prev = r
    assert prev == hi


def audit(text,pat,G,tau,h,rng,stats):
    a,b = values(text),values(pat)
    W = len(b)
    Y = W*sq(b)-sum(b)**2
    cov,variance = [],[]
    true = set()
    gap = bool(Y)
    for i in range(len(a)-W+1):
        w = a[i:i+W]
        V = W*sq(w)-sum(w)**2
        C = W*sum(l*r for l,r in zip(w,b))-sum(w)*sum(b)
        cov.append(C)
        variance.append(V)
        if not V or not Y:
            gap = False
            continue
        p,q = tau.numerator,tau.denominator
        s = compare(C,V*Y,p,q)
        if s > 0:
            true.add(i)
        if not s or s*compare(C,V*Y,p*G+s*q,q*G) < 0:
            gap = False

    def check(lo,hi,read,err,den):
        for i in range(lo,hi):
            assert abs(read(i)-den*cov[i]) <= err
            stats['dot_sites'] += 1
            stats['nonzero_radii'] += int(err > 0)
    info = {}
    inside,outside = screen(text,pat,G,tau,width=h,audit=check,stats=info,rng=rng)
    if Y:
        assert info['min_variance'] == min(variance)
        if info['width'] > 1:
            stats['coarsened'] += 1
    assert flatten(inside) <= true <= flatten(outside)
    assert inside == outside or not gap
    got,cert = solve(text,pat,G,tau,stats={},rng=rng,width=h)
    assert got == matches(text,pat,tau) and flatten(got) == true
    stats['certified'] += int(cert)
    stats['promised'] += int(gap)
    stats['inputs'] += 1


def main():
    rng = Random(31117)
    stats = Counter()
    for j in range(235):
        trial(rng,stats,j%3 == 0)
    for j in range(500):
        W = rng.randint(2,45)
        x = list(ramps(rng.randint(W,2*W),rng))
        y = list(ramps(W,rng))
        if j%4 == 0:
            x = [(n,i%2,0) for i,(n,_,_) in enumerate(x)]
        if j%9 == 0:
            x = [(n,a+2**95,d) for n,a,d in x]
        if j%13 == 0:
            y = [(n,a*2**81,d*2**81) for n,a,d in y]
        tau = Fraction(rng.randint(-8,8),8)
        G = 1 << rng.randrange(7)
        audit(x,y,G,tau,rng.randint(1,W) if j%3 else None,rng,stats)
    # A two-piece template and a long step text, too large to expand.
    W = 2**40
    x = [(W//2,0,0),(W//2,1,0),(W//2,0,0)]
    y = [(W//2,0,0),(W//2,1,0)]
    info = {}
    lo,hi = screen(x,y,4,Fraction(1,2),stats=info,rng=rng)
    exact = matches(x,y,Fraction(1,2))
    assert lo == hi == exact == [(0,W//8-1)]
    assert info['grid'] <= 128 and stats['accepted_hash'] and stats['retries']
    # A substantially misaligned case, with two nonempty corrections.
    N,t = W+86,2**34
    x = [(N//2+t,0,0),(N//2+11,1,0),(N//32-t-11,0,0)]
    y = [(N//2-2*t,0,0),(N//2+2*t,1,0)]
    exact2 = matches(x,y,Fraction(1,2))
    mismatch = {}
    left,right = screen(x,y,4,stats=mismatch,rng=Random(43))
    assert left == right == exact2 and mismatch['direct'] > 0
    hashed = {}
    left,right = screen(x,y,4,stats=hashed,rng=Random(43),initial=8)
    assert left == right == exact2 and hashed['accepted_hash'] and hashed['early']
    print(json.dumps(dict(checks=stats,offset=dict(W=N,result=exact2,
          hashed=hashed,direct=mismatch),large=dict(W=W,result=exact,grid=info['grid'],
          width=info['width'],pieces=info['pieces'])),indent=2,sort_keys=True))


if __name__ == '__main__':
    main()

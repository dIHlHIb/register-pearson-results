"""Integer gap certificates for high-variance Pearson search.

One coarse convolution plus two certified prefix convolutions. All text
positions in one call use the same lower bound on centered window energy.
"""
from bisect import bisect_right
from fractions import Fraction
from math import isqrt
from random import SystemRandom

from box_grid import centered, unsigned, WorkLimit
from coarse_grid import classify, cuts, multiply
from dyadic_grid import pow2
from prefix_grid import prefix
from pwl_variance import moments, positive_intervals, newton_coefficients
from ramp_match import Signal, matches


def difference(x):
    """Backward difference, from zero and returning to zero."""
    previous = 0
    for n,a,d in x.ramps:
        yield 1,a-previous,0
        if n > 1:
            yield n-1,d,0
        previous = a+(n-1)*d
    yield 1,-previous,0


def norm(x):
    return sum(moments(n,a,d)[0] for n,a,d in unsigned(x.ramps))


def floor_variance(x,W):
    """Minimum W times centered squared norm. Use quartic turning points."""
    def var(i):
        a,b = x.prefix(i)
        p,q = x.prefix(i+W)
        return W*(q-b)-(p-a)**2

    best = var(0)
    nodes = sorted(cuts(x,W))
    for a,b in zip(nodes,nodes[1:]):
        best = min(best,var(a),var(b-1))
        if b-a >= 3:
            values = [var(i+1)-var(i) for i in range(a,min(b-1,a+4))]
            for u,_ in positive_intervals(newton_coefficients(values),b-a-2):
                best = min(best,var(a+u))
    return best


def grid(x,h):
    """Block sums, h times residual, and difference of repeated block sums."""
    sums = []
    residual = []
    jumps = []
    previous = 0
    for i in range(0,x.n,h):
        j = min(i+h,x.n)
        val = x.prefix(j)[0]-x.prefix(i)[0]
        sums.append(val)
        jumps.append((1,val-previous,0))
        previous = val
        if h > 1:
            jumps.append((h-1,0,0))
        while i < j:
            k = bisect_right(x.knots,i)-1
            n,a,d = x.ramps[k]
            length = min(j,x.knots[k+1])-i
            residual.append((length,h*(a+d*(i-x.knots[k]))-val,h*d))
            i += length
    if x.n % h:
        residual.append((h-x.n%h,-previous,0))
    jumps.append((1,-previous,0))
    return sums, Signal(residual), Signal(jumps)


def choose(W,s,G,F,X):
    # Choose largest dyadic h <= W with F² s G² h³ <= W X.
    h = 1
    while 2*h <= W and F*F*s*G*G*(2*h)**3 <= W*X:
        h *= 2
    return h


def segments(x,y,h,G,X,stats,rng,initial,audit):
    W = y.n
    start,stop = W-1,x.n
    D = isqrt(h**4*X*y.squares[-1]//W)//(16*G)
    b,rx,_ = grid(x,h)
    c,ry,dy = grid(y.reverse(),h)
    coarse = multiply(b,c)
    stats['grid'] = len(coarse)
    dx = Signal(difference(x))
    tests = [(dx,ry,h),(rx,dy,1)]
    pieces = []
    nodes = {j+start for j in cuts(x,W)}
    nodes.update(range((start//h+1)*h,stop,h))
    for u,v,k in tests:
        p = sorted(prefix(u,v,D//k,start,stop,stats,rng,initial))
        assert p[0][0] == start and p[-1][1] == stop
        assert all(a[1] == b[0] for a,b in zip(p,p[1:]))
        pieces.append(p[::-1])
        nodes.update(t[0] for t in p)
    knots = sorted(nodes)
    for left,right in zip(knots,knots[1:]):
        value = radius = 0
        for p,(_,_,k) in zip(pieces,tests):
            while p[-1][1] <= left:
                p.pop()
            value += p[-1][2]*k
            radius += p[-1][3]*k
        j = left//h
        a = coarse[j] if j < len(coarse) else 0
        b = coarse[j-1] if j else 0
        def read(i,a=a,b=b,v=value):
            t = (i+start)%h
            return v+(t+1)*a+(h-1-t)*b
        part = (left-start,right-start,read,radius,h*h)
        if audit is not None:
            audit(*part)
        yield part


def screen(text,pattern,G,limit=Fraction(1,2),*,width=None,stats=None,
           rng=None,initial=16,audit=None):
    x,p = Signal(text),Signal(pattern)
    W = p.n
    limit = Fraction(limit)
    if (type(G) is not int or G < 1 or not W <= x.n <= 2*W
            or not -1 <= limit <= 1):
        raise ValueError('require integer G >= 1, W <= N <= 2W, |threshold| <= 1')
    if stats is None:
        stats = {}
    stats.update(dict.fromkeys(('products','atoms','direct','retries','leaves',
                                'accepted_hash','early','grid','pieces'),0))
    y = centered(p,0,W)
    if not y.squares[-1]:
        return [],[]
    x = Signal((n,a-x.ramps[0][1],d) for n,a,d in x.ramps)
    X = floor_variance(x,W)
    F = norm(Signal(difference(x)))
    h = choose(W,len(y.ramps),G,F,X) if width is None else width
    if type(h) is not int or not 1 <= h <= W:
        raise ValueError('require 1 <= width <= W')
    stats.update(width=h,variation=F,min_variance=X)
    if stats.get('cap') and x.n//h > stats['cap']:
        raise WorkLimit
    parts = segments(x,y,h,G,X,stats,rng or SystemRandom(),initial,audit)
    lo,hi,stats['pieces'] = classify(x,y,limit,parts,mask=True)
    return lo,hi


def solve(text,pattern,G,limit=Fraction(1,2),**options):
    """Equality of inner and outer answers certifies the result even off promise."""
    text,pattern = list(text),list(pattern)
    stats = options.setdefault('stats',{})
    stats['cap'] = max(64,len(text)*len(pattern)+len(text)+len(pattern))
    try:
        lo,hi = screen(text,pattern,G,limit,**options)
        if lo == hi:
            return lo,True
    except WorkLimit:
        pass
    finally:
        stats.pop('cap',None)
    return matches(text,pattern,limit),False

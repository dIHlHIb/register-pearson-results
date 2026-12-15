"""Exact Pearson thresholding by period-two differences on integer ramps.

No promise on the scores. No iteration proportional to window length.
An optional pair cap permits dispatch to an independent exact algorithm.
"""
from bisect import bisect_right
from fractions import Fraction
from ramp_match import Signal,intersect,complement
from pwl_variance import append_interval,positive_intervals,newton_coefficients


class PairLimit(Exception):
    """The next defect/template intersection would exceed the cap."""


def dot(x,y,i):
    """One raw dot product from compressed input, at arbitrary start i."""
    j = bisect_right(x.knots,i)-1
    t = k = value = 0
    while t<y.n:
        _,a,d = x.ramps[j]
        _,b,e = y.ramps[k]
        a += (i+t-x.knots[j])*d
        b += (t-y.knots[k])*e
        end = min(x.knots[j+1]-i,y.knots[k+1])
        m = end-t
        value += m*a*b+(a*e+b*d)*(m*(m-1)//2)+d*e*(m*(m-1)*(2*m-1)//6)
        j += int(end+i==x.knots[j+1])
        k += int(end==y.knots[k+1])
        t = end
    return value


def defects(x):
    """Nonzero x[t+3]-x[t+2]-x[t+1]+x[t] away from padding."""
    table = {}
    for k,v in x.impulses():
        for t in (k-3,k-2):
            if 0<=t<x.n-3:
                table[t] = table.get(t,0)+v
    return [(t,v) for t,v in table.items() if v]


def events(x,y,stats,cap):
    last = x.n-y.n
    stop = max(0,last-2)
    E = {0:[0,0],last+1:[0,0]}
    for k in x.knots:
        for i in (k,k-y.n):
            if 0<i<=last:
                E[i] = [0,0]
    ds = defects(x) if stop else []
    stats.update(defects=len(ds),pairs=0)
    for t,v in ds:
        lo,hi = max(0,t-y.n+1),min(stop,t+1)
        if lo>=hi:
            continue
        j = bisect_right(y.knots,t-lo)-1
        while lo<hi:
            if cap is not None and stats['pairs']>=cap:
                raise PairLimit
            stats['pairs'] += 1
            _,b,d = y.ramps[j]
            end = min(hi,t-y.knots[j]+1)
            a = v*(b+d*(t-y.knots[j]))
            c = -v*d
            L = E.setdefault(lo,[0,0])
            R = E.setdefault(end,[0,0])
            L[0] += a
            L[1] += c
            R[0] -= a
            R[1] -= c
            lo,j = end,j-1
    stats['cells'] = len(E)-1
    return E


def cubic(first,second,delta,a,b,index):
    """Relative index from a cell's left endpoint. delta=C[2]-C[0]."""
    j,e = divmod(index,2)
    return ((second if e else first)+j*delta+a*j*(j-1+e)
            +b*(j*(j-1)*(4*j-5+6*e)//6))


def cells(x,y,stats,cap=None):
    """Yield [L,R) with coefficients of the two local cubics."""
    E = events(x,y,stats,cap)
    knots = sorted(E)
    f = dot(x,y,0)
    g = dot(x,y,1) if x.n>y.n else 0
    d = dot(x,y,2)-f if x.n>=y.n+2 else 0
    A = B = 0
    for L,R in zip(knots,knots[1:]):
        da,db = E[L]
        A += da
        B += db
        a = A+B*L
        yield L,R,(f,g,d,a,B)
        m = R-L
        f,g = cubic(f,g,d,a,B,m),cubic(f,g,d,a,B,m+1)
        d += a*m+B*(m*(m-1)//2)


def hits(x,y,limit,L,R,coeff,parity):
    start = L+parity
    if start>=R:
        return []
    W = y.n
    Y = W*y.squares[-1]-y.sums[-1]**2
    q2,p2 = limit.denominator**2,limit.numerator**2
    reject = limit<0
    last = (R-1-start)//2
    sign,strength = [],[]
    for j in range(min(last+1,7)):
        i = start+2*j
        sa,qa = x.prefix(i)
        sb,qb = x.prefix(i+W)
        s = sb-sa
        X = W*(qb-qa)-s*s
        C = W*cubic(*coeff,i-L)-s*y.sums[-1]
        sign.append(1-C if reject else C)
        strength.append(q2*C*C-p2*X*Y+reject)
    good = positive_intervals(newton_coefficients(sign[:4]),last)
    if good:
        mag = positive_intervals(newton_coefficients(strength),last)
        good = list(intersect(good,mag))
    return complement(good,last) if reject else good


def interlace(out,L,even,odd):
    # Enumerate individual indices only when the two parities disagree.
    toggles = {}
    for mask,ranges in ((1,even),(2,odd)):
        for a,b in ranges:
            for i in (a,b+1):
                toggles[i] = toggles.get(i,0)^mask
    prev = state = 0
    for j in sorted(toggles):
        if state==3:
            append_interval(out,L+2*prev,L+2*j-1)
        elif state:
            for k in range(prev,j):
                i = L+2*k+state-1
                append_interval(out,i,i)
        state ^= toggles[j]
        prev = j


def matches(text,template,limit=Fraction(1,2),*,stats=None,cap=None):
    """All maximal passing intervals. Constant windows always fail."""
    x,y = Signal(text),Signal(template)
    limit = Fraction(limit)
    if x.n<y.n or not -1<=limit<=1:
        raise ValueError('require template no longer than text and |threshold| <= 1')
    if stats is None:
        stats = {}
    stats.update(defects=0,pairs=0,cells=0)
    if limit==1 or y.n*y.squares[-1]==y.sums[-1]**2:
        return []
    out = []
    for L,R,c in cells(x,y,stats,cap):
        interlace(out,L,hits(x,y,limit,L,R,c,0),hits(x,y,limit,L,R,c,1))
    return out

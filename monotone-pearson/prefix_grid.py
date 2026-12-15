"""Certified inclusive convolution prefixes from compressed integer ramps.

Every piece (lo, hi, value, radius) covers the half-open range [lo,hi).
No floating point, promise or distributional assumption is used for soundness.
"""
from collections import defaultdict
from random import SystemRandom

from box_grid import Index, WorkLimit, sketch
from dyadic_grid import pow2


def packets(index, limit):
    """Replace each light dyadic group by its signed sum at its first site."""
    n = index.signal.n
    stack = [(0, pow2(n))]
    while stack:
        i, h = stack.pop()
        if i >= n:
            continue
        j = min(i+h, n)
        mass = index.abs.prefix(j)[0]-index.abs.prefix(i)[0]
        if not mass:
            continue
        if h == 1 or mass <= limit:
            v = index.signal.prefix(j)[0]-index.signal.prefix(i)[0]
            if v:
                yield i, abs(v), v, 0
        else:
            stack.extend([(i+h//2,h//2), (i,h//2)])


def split(node, h, read, allowance):
    t, a, spent, low, high = node
    children = [[2*t+e, a, spent, 0, 0] for e in (0,1)]
    observed = 0
    for p in (0,1):
        for b in (0,1):
            for c in (0,1):
                mass, v, _ = read(t-p,b,c)
                observed += mass
                z = b+c-2*p
                for e, child in enumerate(children):
                    if h == 2:
                        if z <= e:  # width one: both uncertain diagonals resolved
                            child[1] += v
                    elif z < e-1:
                        child[1] += v
                    elif z <= e:
                        child[4] += mass
    slack = observed-low
    assert slack >= 0 and low <= high
    if slack > allowance:
        return None
    for child in children:
        child[3] = max(0,child[4]-slack)
        child[2] += 5*slack
    return children


def prefix(u, v, budget, lo, hi, stats, rng=None, initial=16):
    """Estimate sum of u[i]*v[j] over i+j <= q, for all lo <= q < hi."""
    if not 0 <= lo < hi or budget < 0:
        raise ValueError('invalid interval or radius')
    if rng is None:
        rng = SystemRandom()
    left, right = Index(u), Index(v)
    U,V = left.abs.sums[-1], right.abs.sums[-1]
    if U*V <= budget:
        yield lo,hi,0,U*V
        return
    tu,tv = budget//(8*V),budget//(8*U)
    base = tu*V+tv*U
    x = list(packets(left,tu))
    y = list(packets(right,tv))
    stats['atoms'] += len(x)+len(y)
    mass = sum(z[1] for z in x)*sum(z[1] for z in y)
    if initial >= 16 and len(x)*len(y) <= 32*(len(x)+len(y)+mass//(1+budget)):
        stats['direct'] += len(x)*len(y)
        events = defaultdict(int)
        for i,_,a,_ in x:
            for j,_,b,_ in y:
                if i+j < hi:
                    events[max(lo,i+j)] += a*b
        start, val = lo,0
        for q in sorted(events):
            if q > start:
                yield start,q,val,base
            val += events[q]
            start = q
        yield start,hi,val,base
        return
    root = pow2(max(hi, u.n+v.n, 2))
    depth = root.bit_length()-1
    unit = budget//(32*depth*depth)
    layer = [(0,0,0,mass,mass)]
    h = root
    while layer:
        todo = []
        for node in layer:
            t,a,spent,low,high = node
            i,j = max(lo,t*h), min(hi,(t+1)*h)
            if i >= j:
                continue
            if h == 1 or 20*high <= budget:
                radius = base+spent+5*high
                assert radius <= budget
                yield i,j,a,radius
                stats['leaves'] += 1
                stats['early'] += int(h > 1)
            else:
                todo.append(node)
        layer = []
        Q = pow2(2+root//h)
        M = min(Q,pow2(max(2,initial)))
        tries = 0
        repeat = 3+len(todo).bit_length()
        while todo:
            if stats.get('cap') and M > stats['cap']:
                raise WorkLimit
            D = Q//M
            multiplier = 1 if D == 1 else 2*rng.randrange(Q//2)+1
            allowance = (root.bit_length()-h.bit_length()+1)*unit
            read = sketch(x,y,h,M,D,multiplier,True,stats)
            pending = []
            for node in todo:
                kids = split(node,h,read,allowance)
                if kids is None:
                    assert D > 1
                    pending.append(node)
                    stats['retries'] += 1
                else:
                    layer.extend(kids)
                    if D > 1:
                        stats['accepted_hash'] += 1
            todo = pending
            tries += 1
            if tries == repeat:
                M = min(2*M,Q)
                tries = 0
        h //= 2

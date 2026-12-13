"""Exact gap certificates via convolutions of aligned affine blocks and packets.

This is a proof-oriented implementation. All coordinates are integers. Query
q is one plus the zero-based convolution coordinate. A packet is addressed by
its left endpoint but retains its signed sum and its original first moment.
"""
from collections import defaultdict
from fractions import Fraction
from math import isqrt
from random import SystemRandom
from bisect import bisect_left, bisect_right

from coarse_grid import classify, multiply, first_moments, cuts
from dyadic_grid import pow2
from ramp_match import Signal, append_interval, matches
from pwl_variance import moments, positive_intervals, newton_coefficients


def blocks(start, end):
    while start < end:
        size = 1 << ((end-start).bit_length()-1)
        if start:
            size = min(size, start & -start)
        yield start, size
        start += size


def unsigned(ramps):
    for n, a, d in ramps:
        if d and (a < 0) != (a+(n-1)*d < 0):
            t = (-a+d-1)//d if d > 0 else a//(-d)+1
            yield t, abs(a), d if a >= 0 else -d
            a += d*t
            n -= t
        yield n, abs(a), d if a >= 0 else -d


class Index:
    def __init__(self, signal):
        self.signal = signal
        self.abs = Signal(unsigned(signal.ramps))
        self.first = first_moments(signal)

    def packets(self, B, T, stats):
        # Skip a whole subtree when every B-bin in it has l1 at most T.
        n = self.signal.n
        stack = [(0, pow2(max(n, B)))]
        while stack:
            a, h = stack.pop()
            if a >= n:
                continue
            b = min(n, a+h)
            stats['visited'] += 1
            if stats.get('cap') and stats['visited'] > stats['cap']:
                raise WorkLimit
            s, e = self.signal.prefix(b)
            u, v = self.signal.prefix(a)
            if h > B and B*(e-v) <= T*T:
                continue
            mass = self.abs.prefix(b)[0]-self.abs.prefix(a)[0]
            if not mass or h >= B and mass <= T:
                continue
            if h == 1 or h <= B and mass <= T:
                yield a, mass, s-u, self.first(b)-self.first(a)-(a//B*B)*(s-u)
                continue
            stack.extend([(a+h//2, h//2), (a, h//2)])


def sketch(long, atoms, h, M, D, multiplier, signed, stats):
    def slot(k):
        return (k*multiplier//D) % M

    def group(items):
        out = [[[0]*M for _ in range(3 if signed else 1)] for _ in range(2)]
        for pos, mass, v, d in items:
            row = out[(pos//(h//2)) % 2]
            j = slot(pos//h)
            row[0][j] += mass
            if signed:
                row[1][j] += v
                row[2][j] += d
        return out

    A, C = group(long), group(atoms)
    tables = {}
    for b in range(2):
        for c in range(2):
            x, y = A[b], C[c]
            products = [multiply(x[0], y[0])]
            if signed:
                products.extend([multiply(x[1], y[1]), multiply(x[2], y[1]),
                                 multiply(x[2], y[2])])
            tables[b,c] = products
            stats['products'] += len(products)

    def read(t, b, c):
        if t < 0:
            return (0,0,0)
        j = slot(t)
        def get(v):
            def cyc(i):
                return v[i]+(v[i+M] if i < M-1 else 0)
            return cyc(j)+(cyc((j-1) % M) if D > 1 else 0)
        table = tables[b,c]
        if not signed:
            return (get(table[0]),0,0)
        w, vs, ds, dm = map(get, table)
        return w, vs-dm, ds
    return read


def split_node(node, h, B, read, allowance, D):
    t, a, d, err, low, high = node
    kids = [[2*t+b,a,d,err,0,0] for b in range(2)]
    obs = 0
    if h > B:
        for p in (0,1):
            for b in (0,1):
                for c in (0,1):
                    w, v, slope = read(t-p,b,c)
                    obs += w
                    z = b+c-2*p
                    for e, child in enumerate(kids):
                        if z in (e-1,e):
                            child[5] += w
                        if h == 2*B and z == e-1:
                            child[1] += v + slope*(B-1-child[0]*B)
                            child[2] += slope
    else:
        # A long start is B-aligned. Only bit zero is possible.
        for p in (0,1):
            for c in (0,1):
                w, v, slope = read(t-p*(B//h),0,c)
                obs += w
                kids[c][5] += w
                if not c:
                    sign = 1-2*p
                    kids[1][1] += sign*(v+slope*(p*B-1-t*h//B*B))
                    kids[1][2] += sign*slope
    delta = obs-low
    assert delta >= 0
    if delta > allowance:
        assert D > 1
        return None
    for child in kids:
        child[4] = max(0,child[5]-delta)
        if h <= 2*B:
            child[3] += 5*delta
    return kids


class WorkLimit(Exception):
    """Use the exact compressed solver once a trial exceeds the work cap."""


def exact_packets(long, atoms, B, lo, hi, err):
    events = defaultdict(lambda:[0,0])
    for i,_,v,d in long:
        for j,_,s,m in atoms:
            a = max(lo,i+j+1)
            b = min(hi,i+j+B+1)
            if a >= b:
                continue
            slope = d*s
            bias = v*s-d*m-slope*(1+i+j//B*B)
            for k,sign in ((a,1),(b,-1)):
                events[k][0] += sign*bias
                events[k][1] += sign*slope
    points = sorted({lo,hi,*events})
    a = d = 0
    for u,v in zip(points,points[1:]):
        a += events[u][0]
        d += events[u][1]
        yield u,v,a,d,err


def sweep(long, index, B, budget, lo, hi, rng, stats, initial):
    # Each leaf emits [u,v), intercept, slope and absolute radius.
    L = sum(p[1] for p in long)
    T = budget//(24*L)
    atoms = list(index.packets(B,T,stats))
    stats['packets'] += len(atoms)
    root = pow2(max(hi,2*B, long[-1][0]+index.signal.n+1))
    depth = root.bit_length()-1
    unit = budget//(32*depth*depth)
    mass = L*sum(p[1] for p in atoms)
    if initial >= 16 and len(long)*len(atoms) <= min(65536,
            len(long)+len(atoms)+mass//(budget+1)):
        stats['direct_pairs'] = stats.get('direct_pairs',0)+len(long)*len(atoms)
        yield from exact_packets(long,atoms,B,lo,hi,12*L*T)
        return
    layer = [[0,0,0,12*L*T,mass,mass]]
    h = root
    while layer:
        todo = []
        for node in layer:
            t, a, d, err, low, high = node
            u, v = max(lo,t*h), min(hi,(t+1)*h)
            if u >= v:
                continue
            if h == 1 or 20*high <= budget:
                radius = err+(0 if h == 1 else 5*high)
                assert radius <= budget
                yield u, v, a, d, radius
                stats['leaves'] += 1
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
            stats['hashed'] += int(D != 1)
            allowance = (root.bit_length()-h.bit_length()+1)*unit
            read = sketch(long, atoms, h, M, D, multiplier, h <= 2*B, stats)
            pending = []
            for node in todo:
                kids = split_node(node,h,B,read,allowance,D)
                if kids is None:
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


def centered(signal, lo, hi):
    shift = signal.prefix(hi)[0]-signal.prefix(lo)[0]
    scale = hi-lo
    return Signal((n,a*scale-shift,d*scale) for n,a,d in signal.ramps)


def hulls(x, W, start, end, knots):
    def energy(i):
        return x.prefix(i+W)[1]-x.prefix(i)[1]

    def level(i):
        return (energy(i).bit_length()-1)//2

    # E is cubic between knots. Split at sign changes of its differences.
    bounds = defaultdict(list)
    def visit(a,b):
        stack = [(a,b)]
        while stack:
            u,v = stack.pop()
            j = level(u)
            if j == level(v-1):
                bounds[j].extend((u,v-1))
            else:
                mid = (u+v)//2
                stack.extend([(u,mid),(mid,v)])

    nodes = [start]+knots[bisect_right(knots,start):bisect_left(knots,end)]+[end]
    for a,b in zip(nodes,nodes[1:]):
        if a+1 == b:
            visit(a,b)
            continue
        delta = [energy(i+1)-energy(i) for i in range(a,min(b-1,a+3))]
        u = a
        for i,j in positive_intervals(newton_coefficients(delta), b-a-2):
            visit(u,a+i+1)
            visit(a+i,a+j+2)
            u = a+j+1
        visit(u,b)
    left = right = None
    for j, starts in sorted(bounds.items()):
        a,b = min(starts), max(starts)+1
        if left is None:
            yield a,b,j
            left,right = a,b
        else:
            if a < left:
                yield a,left,j
                left = a
            if b > right:
                yield right,b,j
                right = b


class Pieces:
    def __init__(self, x):
        self.x = x
        n = self.base = pow2(len(x.ramps))
        tree = self.tree = [0]*(2*n)
        for j,(a,b) in enumerate(zip(x.squares,x.squares[1:])):
            tree[n+j] = b-a
        for j in range(n-1,0,-1):
            tree[j] = max(tree[2*j:2*j+2])

    def select(self, left, right, cutoff):
        x = self.x
        a = bisect_left(x.knots,left)
        b = bisect_right(x.knots,right)-1
        ids = set()
        if x.knots[a] != left:
            ids.add(a-1)
        if x.knots[b] != right:
            ids.add(b)
        stack = [(1,0,self.base)]
        while stack:
            i,u,v = stack.pop()
            if v <= a or b <= u or self.tree[i] <= cutoff:
                continue
            if u+1 == v:
                ids.add(u)
            else:
                m = (u+v)//2
                stack.extend([(2*i,u,m),(2*i+1,m,v)])
        groups = defaultdict(list)
        for i in sorted(ids):
            _,value,d = x.ramps[i]
            for k,h in blocks(max(left,x.knots[i]),min(right,x.knots[i+1])):
                v = value+(k-x.knots[i])*d
                bound = max(abs(v),abs(v+(h-1)*d))
                if bound:
                    groups[h].append((k,bound,v,d if h > 1 else 0))
        return groups


def sparse_index(items, size):
    ramps = []
    end = 0
    for k,_,v,d in items:
        if end < k:
            ramps.append((k-end,0,0))
        ramps.append((size,v,d))
        end = k+size
    return Index(Signal(ramps))


def estimates(x, y, lo, hi, j, parts, pat, yidx, G, rng, stats, mode, initial, knots):
    W = y.n
    if j < 0:
        yield lo,hi,lambda _:0,0,1
        return
    Y = y.squares[-1]
    Z = isqrt((1 << (2*j))*Y)//(16*G)
    cutoff = Z**2//(len(x.ramps)*Y)
    active = parts.select(lo,hi-1+W,cutoff)
    p = sum(map(len,active.values()))
    dual = mode == 'dual' or mode == 'auto' and len(y.ramps) <= p*G*G
    tasks = []
    if dual:
        for U,xlist in active.items():
            for V,ylist in pat.items():
                if U >= V:
                    tasks.append((xlist,sparse_index(ylist,V),U))
                else:
                    tasks.append((ylist,sparse_index(xlist,U),V))
    else:
        tasks = [(items,yidx,U) for U,items in active.items()]
    stats['dual' if dual else 'text'] += 1
    changes = defaultdict(lambda:[0,0,0])
    for long,idx,B in tasks:
        for u,v,a,d,e in sweep(long,idx,B,Z//len(tasks),lo+W,hi+W,rng,stats,initial):
            for pos,sign in ((u-W,1),(v-W,-1)):
                ch = changes[pos]
                ch[0] += sign*(a+d*W)
                ch[1] += sign*d
                ch[2] += sign*e
    points = sorted({lo,hi,*changes,*knots[bisect_right(knots,lo):bisect_left(knots,hi)]})
    a = d = 0
    e = Z if cutoff else 0
    for l,r in zip(points,points[1:]):
        c = changes[l]
        a,d,e = a+c[0],d+c[1],e+c[2]
        assert 0 <= e <= 2*Z
        yield l,r,lambda i,a=a,d=d:a+d*i,e,1


def certificate(text, pattern, G, limit=Fraction(9999,10000), *, rng=None,
                stats=None, mode='auto', initial=32, audit=None):
    """Return inner and outer match sets. Equality certifies the exact answer."""
    x, y = Signal(text), Signal(pattern)
    W = y.n
    limit = Fraction(limit)
    if not W <= x.n or not 0 <= limit <= 1:
        raise ValueError('require W <= N and threshold in [0,1]')
    if type(G) is not int or G <= 0 or mode not in ('dual','text','auto'):
        raise ValueError('require positive integer G and known mode')
    if rng is None:
        rng = SystemRandom()
    if stats is None:
        stats = {}
    stats.update(dict.fromkeys(('visited','packets','products','hashed','accepted_hash',
                                'retries','direct_pairs','leaves','dual','text'),0))
    y = centered(y,0,W)
    if not y.squares[-1]:
        return [],[]
    rev = y.reverse()
    yidx = Index(rev)
    pat = Pieces(rev).select(0,W,0)
    if x.n <= 2*W:
        return slab(x,y,pat,yidx,G,limit,rng,stats,mode,initial,audit)
    # A slab of W starts intersects a knot only in the knot's slab or
    # its predecessor. The other slabs reduce to a slope sign.
    from adaptive_grid import extract
    last = x.n-W+1
    active = sorted({t*W for k in x.knots[1:-1]
                     for t in (k//W-1,k//W) if 0 <= t*W < last})
    slope = {d: bool(matches([(W,0,d)],y.ramps,limit)) for d in (-1,1)}
    slope[0] = False
    out = ([],[])
    previous = 0
    for lo in active+[last]:
        if previous < lo:
            d = x.ramps[bisect_right(x.knots,previous)-1][2]
            if slope[(d>0)-(d<0)]:
                for dest in out:
                    append_interval(dest,previous,lo-1)
        if lo == last:
            break
        previous = min(last,lo+W)
        part = Signal(extract(x,lo,previous+W-1))
        got = slab(part,y,pat,yidx,G,limit,rng,stats,mode,initial,audit)
        for dest,hits in zip(out,got):
            for l,r in hits:
                append_interval(dest,l+lo,r+lo)
    return out


def slab(x,y,pat,yidx,G,limit,rng,stats,mode,initial,audit):
    W = y.n
    knots = sorted(cuts(x,W))
    end = x.n-W+1
    inside,outside = [],[]
    for start in range(0,end,W//2+1):
        stop = min(end,start+W//2+1)
        z = centered(x,stop-1,start+W)
        parts = Pieces(z)
        for lo,hi,j in sorted(hulls(z,W,start,stop,knots)):
            seg = list(estimates(z,y,lo,hi,j,parts,pat,yidx,G,rng,stats,mode,initial,knots))
            if audit:
                audit(z,y,seg)
            yes,maybe,_ = classify(z,y,limit,seg,start=lo,stop=hi,mask=True)
            for out,hits in ((inside,yes),(outside,maybe)):
                for l,r in hits:
                    append_interval(out,l,r)
    return inside,outside


def solve(text, pattern, G=None, limit=Fraction(9999,10000), **options):
    """Double a missing precision. Every returned list is certified or exact."""
    text, pattern = list(text),list(pattern)
    stats = options.setdefault('stats',{})
    if stats is None:
        stats = options['stats'] = {}
    stats['cap'] = max(4096, len(text)*len(pattern))
    try:
        precision = 1 if G is None else G
        while True:
            yes,maybe = certificate(text,pattern,precision,limit,**options)
            if yes == maybe:
                return yes,True
            if G is not None or precision >= len(text)*len(pattern):
                break
            precision *= 2
    except WorkLimit:
        return matches(text,pattern,Fraction(limit)),False
    finally:
        stats.pop('cap',None)
    return matches(text,pattern,Fraction(limit)),False

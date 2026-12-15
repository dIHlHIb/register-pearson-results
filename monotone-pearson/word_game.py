"""Finite automaton for a fixed binary decision word. Exact integer arithmetic.

Bits in a packed word are ordered from low to high. A step consumes the
lowest bit. An edge consumes an entire template piece, leaving h lookahead
bits in the automaton. Each text piece is either constant or a pair.
"""
from fractions import Fraction
from math import lcm

READY,CONTINUE,CLOSE = range(3)


def extend(h,u):
    """Yield (next state, text starts, appended bit)."""
    a,mode = divmod(u,3)
    for b in (0,1):
        v = (a | (b << h)) >> 1
        if mode == CLOSE:
            yield 3*v+READY,0,b
            continue
        cost = int(mode == READY)
        yield 3*v+READY,cost,b
        if (a ^ v) & 1 == 0:
            yield 3*v+CONTINUE,cost,b
        if mode == READY:
            yield 3*v+CLOSE,1,b


def frontier(h,start,limit):
    """Low/high count representatives, discarding dominated budgets."""
    live = {(start,0): [(0,start//3)]}
    for n in range(1,limit+1):
        candidates = {}
        for (u,c),lohi in live.items():
            new_ones = (u//3) & 1
            for v,add,bit in extend(h,u):
                key = v,c+add
                dest = candidates.setdefault(key,[])
                high = bit << (n+h-1)
                for count,x in lohi:
                    dest.append((count+new_ones,x | high))
        live = {}
        spans = {}
        for key in sorted(candidates):
            v,c = key
            row = candidates[key]
            a,b = min(row),max(row)
            low,high = spans.get(v,(n+1,-1))
            if a[0] >= low and b[0] <= high:
                continue
            spans[v] = min(a[0],low),max(b[0],high)
            live[key] = [a] if a[0] == b[0] else [a,b]
            for count,x in live[key]:
                yield v,c,n,x,count


def coordinates(n,x,h,count):
    """Raw sum and slope moment at each shift, relative to shift zero."""
    sums = [0]
    slopes = [0]
    for i in range(h):
        a,b = (x >> i) & 1,(x >> (n+i)) & 1
        slopes.append(slopes[-1]+(n+1)*a+(n-1)*b-2*(count+sums[-1]))
        sums.append(sums[-1]+b-a)
    return sums,slopes


def form(n,x,h,count,pairs,D):
    """Gram matrix on pass-minus-fail contrasts, in upper triangular order."""
    sums,slopes = coordinates(n,x,h,count)
    a = [sums[i]-sums[j] for i,j in pairs]
    b = [slopes[i]-slopes[j] for i,j in pairs]
    u = D//n
    v = 3*D//(n*(n*n-1)) if n>1 else 0
    return tuple(u*a[i]*a[j]+v*b[i]*b[j] for i in range(len(a)) for j in range(i,len(a)))


def dominates(a,b):
    return a[0] <= b[0] and all(x >= y for x,y in zip(a[1],b[1]))


def prune(edges):
    result = []
    for e in edges:
        if any(dominates(r,e) for r in result):
            continue
        result = [r for r in result if not dominates(e,r)]
        result.append(e)
    return result


def game(word,*,limit=None):
    """Return graph order, denominator, contrast labels and pruned edges.

    A smaller override for limit is for testing only. Vertices are the
    h-bit states with a three-valued text partition mode.
    """
    if set(word) != {'0','1'}:
        raise ValueError('nonconstant decision word over 0,1 required')
    h = len(word)-1
    if limit is None:
        limit = 32*(h+3)-1
    pairs = [(i,j) for i,a in enumerate(word) if a == '1'
             for j,b in enumerate(word) if b == '0']
    D = lcm(*(n*max(1,n*n-1) for n in range(1,limit+1)))
    order = 3 << h
    graph = {}
    for u in range(order):
        dest = {}
        for v,c,n,x,count in frontier(h,u,limit):
            f = form(n,x,h,count,pairs,D)
            dest.setdefault(v,{}).setdefault((c,f),(c,f,n,x))
        for v,choices in dest.items():
            graph[u,v] = prune(choices.values())
    return order,D,pairs,graph


def evaluate(gram,weights):
    pos = s = 0
    for i,a in enumerate(weights):
        s += a*a*gram[pos]
        pos += 1
        for j in range(i+1,len(weights)):
            s += 2*a*weights[j]*gram[pos]
            pos += 1
    return s


def mean_cycle(order,edges):
    """Exact maximum cycle mean via Karp, using a free starting state."""
    values = [[0]*order]
    for _ in range(order):
        row = [None]*order
        for (u,v),w in edges.items():
            if values[-1][u] is None:
                continue
            x = values[-1][u]+w
            if row[v] is None or x > row[v]:
                row[v] = x
        values.append(row)
    return max(min(Fraction(a-values[i][v],order-i)
                   for i in range(order) if values[i][v] is not None)
               for v,a in enumerate(values[-1]) if a is not None)


def upper(instance,ratio,weights,price=0):
    """A dual upper certificate for 2R. Return bound and vertex potentials."""
    order,D,pairs,graph = instance
    price = Fraction(price)
    if min(weights) < 0 or sum(weights)<=0 or price<0 or len(weights)!=len(pairs):
        raise ValueError('invalid weights or price')
    den = D*sum(weights)**2
    prices = price.numerator*den
    edges = {(u,v):max(evaluate(f,weights)*price.denominator-c*prices
                        for c,f,n,x in row) for (u,v),row in graph.items()}
    scale = den*price.denominator
    avg = max(Fraction(0),mean_cycle(order,edges))
    distance = [0]*order
    for _ in range(order-1):
        for (u,v),value in edges.items():
            distance[v] = max(distance[v],distance[u]+value*avg.denominator-avg.numerator)
    for (u,v),value in edges.items():
        assert value*avg.denominator-avg.numerator <= distance[v]-distance[u]
    return avg/scale+price*ratio,[Fraction(d,scale*avg.denominator) for d in distance]


def tight_cycle(instance,ratio,weights,price):
    """Recover one maximizing simple cycle by following tight edges."""
    order,D,_,graph = instance
    ceiling,pot = upper(instance,ratio,weights,price)
    avg = ceiling-price*ratio
    if avg == 0:
        return ceiling,[]
    den = D*sum(weights)**2
    adj = [[] for _ in range(order)]
    for (u,v),row in graph.items():
        for e in row:
            cost,gram,_,_ = e
            if Fraction(evaluate(gram,weights),den)-price*cost == avg+pot[v]-pot[u]:
                adj[u].append((u,v,e))
                break
    seen = set()
    path = []
    stack = {}

    def walk(u):
        if u in stack:
            return path[stack[u]:]
        if u in seen:
            return
        seen.add(u)
        stack[u] = len(path)
        for e in adj[u]:
            path.append(e)
            ans = walk(e[1])
            if ans:
                return ans
            path.pop()
        del stack[u]
    for u in range(order):
        cycle = walk(u)
        if cycle:
            return ceiling,cycle
    raise AssertionError('missing tight cycle')


def poly(D,cycle):
    """One quadratic in p, using weights (1-p,p)."""
    if not cycle:
        return (Fraction(0),)*4
    charge = Fraction(sum(e[0] for _,_,e in cycle),len(cycle))
    a,b,c = [Fraction(sum(e[1][i] for _,_,e in cycle),D*len(cycle)) for i in range(3)]
    return charge,a,2*(b-a),a-2*b+c


def value(f,p):
    return f[1]+p*(f[2]+p*f[3])


def slope(f,p):
    return f[2]+2*p*f[3]


def blend(f,g,w):
    return tuple(x+w*(y-x) for x,y in zip(f,g))


def options(bank,ratio):
    """Vertices of the flow simplex intersected with one budget."""
    for f in bank:
        if f[0] <= ratio:
            yield f,[(f,Fraction(1))]
        if f[0] < ratio:
            for g in bank:
                if g[0] > ratio:
                    w = (ratio-f[0])/(g[0]-f[0])
                    yield blend(f,g,w),[(f,1-w),(g,w)]


def solve_pair(instance,ratio,bits=30):
    """Bracket the asymptotic margin constant for two contrast labels.

    Generates cycles as needed. Both bounds are rational and a feasible
    circulation certifies the lower one even at nondifferentiable optima.
    """
    if len(instance[2]) != 2:
        raise ValueError('two contrast labels required')
    ratio = Fraction(ratio)
    if ratio <= 0 or bits < 1:
        raise ValueError('positive parameters required')
    bank = {poly(1,[]):[]}
    scale = 1 << bits
    while True:
        rows = list(options(bank,ratio))
        def best(p):
            return max(rows,key=lambda fg: value(fg[0],p))
        lo,hi = 0,scale
        while hi-lo > 1:
            m = (hi+lo)//2
            p = Fraction(m,scale)
            if slope(best(p)[0],p) < 0:
                lo = m
            else:
                hi = m
        p = Fraction(lo,scale)
        left,L = best(p)
        right,R = best(Fraction(hi,scale))
        opt = value(left,p)
        price = max([Fraction(0)]+[(value(f,p)-opt)/(f[0]-ratio)
                                  for f in bank if f[0] > ratio])
        ceiling,cycle = tight_cycle(instance,ratio,[scale-lo,lo],price)
        if ceiling <= opt:
            break
        new = poly(instance[1],cycle)
        assert new not in bank
        bank[new] = cycle
    a,b = slope(left,p),slope(right,p)
    w = (Fraction(0) if a>=0 else
         Fraction(1) if b<=0 else -a/(b-a))
    primal = blend(left,right,w)
    t = max(Fraction(0),min(Fraction(1),-primal[2]/(2*primal[3]))) if primal[3] else (
        Fraction(1) if primal[2]<0 else Fraction(0))
    floor = value(primal,t)
    cert = {}
    for rows,mass in ((L,1-w),(R,w)):
        for f,k in rows:
            if mass*k and bank[f]:
                cert[f] = cert.get(f,0)+mass*k
    assert sum(k*f[0] for f,k in cert.items()) <= ratio
    assert sum(cert.values()) <= 1
    assert floor <= ceiling
    return floor/2,ceiling/2,p,price,[(k,bank[f]) for f,k in cert.items()]


def exclusions(instance,ratio,weights,price=0):
    """Parameters (a,b,L) for a finite bound with k pieces and r/k=ratio.

    If Y=2*gamma*M-h*abs(theta)/2>0, A=abs(theta)+gamma<1,
    Y²+max(0,Y*A-L)²/(1-A²) > M*(a*k+b) rules out the word.
    Returns the coefficient of k and the constant term of L separately.
    """
    val,pot = upper(instance,Fraction(ratio),weights,price)
    h = (instance[0]//3).bit_length()-1
    return val,max(pot)-min(pot),4*h,Fraction(h,2)


def gate(data,k,M,G,tau):
    """Exclude this decision word at a known normalized variance floor."""
    a,b,d,e = data
    M,tau = Fraction(M),abs(Fraction(tau))
    if M<=0 or k<=0 or G<=0:
        return False
    A = tau+Fraction(1,G)
    Y = Fraction(2,G)*M-e*tau
    if A>=1 or Y<=0:
        return False
    return Y*Y+max(0,Y*A-d*k-e)**2/(1-A*A) > M*(a*k+b)


def tangent(D,cycle,w):
    """A supporting affine function on the simplex of contrast weights."""
    n = len(w)
    fees = 0
    v = [0]*n
    for _,_,(c,f,_,_) in cycle:
        fees += c
        pos = 0
        for i in range(n):
            for j in range(i,n):
                v[i] += f[pos]*w[j]
                if i != j:
                    v[j] += f[pos]*w[i]
                pos += 1
    k = sum(w)
    u = sum(x*y for x,y in zip(v,w))
    return (Fraction(fees,len(cycle)),
            tuple(Fraction(2*k*x-u,D*len(cycle)*k*k) for x in v))


def master(rows,dim,ratio):
    """Exact simplex with Bland pivots. One variable per cycle tangent and
    one for the common payoff. Slacks form the initial feasible basis.
    """
    n = len(rows)
    A = [[-r[1][i] for r in rows]+[1] for i in range(dim)]
    A += [[1]*n+[0],[r[0] for r in rows]+[0]]
    b = [0]*dim+[1,ratio]
    m = len(A)
    table = [[Fraction(v) for v in (row+[int(i == j) for j in range(m)]+[b[i]])]
             for i,row in enumerate(A)]
    basis = list(range(n+1,n+1+m))
    obj = [Fraction(0)]*(n+1+m+1)
    obj[n] = Fraction(-1)
    while True:
        col = next((j for j,x in enumerate(obj[:-1]) if x<0),None)
        if col is None:
            break
        _,_,idx = min((r[-1]/r[col],basis[i],i) for i,r in enumerate(table) if r[col]>0)
        pivot = table[idx][col]
        row = [v/pivot for v in table[idx]]
        for r in table+[obj]:
            if r[col]:
                c = r[col]
                for j,y in enumerate(row):
                    if y:
                        r[j] -= c*y
        table[idx] = row
        basis[idx] = col
    masses = [Fraction(0)]*n
    for i,j in enumerate(basis):
        if j < n:
            masses[j] = table[i][-1]
    weights = obj[n+1:n+1+dim]
    T,price = obj[-3:-1]
    lower = obj[-1]
    assert all(x>=0 for x in masses) and sum(masses)<=1
    assert sum(r[0]*k for r,k in zip(rows,masses)) <= ratio
    assert all(sum(r[1][j]*k for r,k in zip(rows,masses))>=lower for j in range(dim))
    assert T>=0 and price>=0 and min(weights)>=0 and sum(weights)==1
    assert lower == T+price*ratio
    return lower,masses,weights,price


def solve(instance,ratio,*,bits=18,max_steps=80):
    """Rigorous brackets for any fixed nonconstant binary decision word.

    Return the best interval so far when the iteration cap is reached.
    No tolerance assumption is required for the validity of either bound.
    """
    ratio = Fraction(ratio)
    if ratio<=0 or bits<1 or max_steps<1:
        raise ValueError('positive ratio, precision and iteration limit required')
    dim = len(instance[2])
    D = instance[1]
    target = Fraction(1,1<<bits)
    grid = 1 << (bits+12+dim.bit_length())
    saved = {}
    best = None
    for step in range(max_steps):
        lower,masses,x,price = master(list(saved),dim,ratio)
        w = [int(t*grid) for t in x]
        w[x.index(max(x))] += grid-sum(w)
        price = Fraction(int(price*grid),grid)
        upper_bound,cycle = tight_cycle(instance,ratio,w,price)
        if best is None or upper_bound < best[0]:
            best = upper_bound,w,price
        if best[0]-lower <= 2*target or step+1 == max_steps:
            break
        if not cycle:
            grid *= 16
            continue
        row = tangent(D,cycle,w)
        if row in saved:
            grid *= 16
        else:
            saved[row] = cycle,w
    high,w,price = best
    assert lower <= high
    mixture = [(mass,c,v) for mass,(c,v) in zip(masses,saved.values()) if mass]
    return lower/2,high/2,w,price,mixture

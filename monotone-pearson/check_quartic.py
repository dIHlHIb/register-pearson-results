"""Exact simultaneous text/template threshold certificates for length four.

Polynomials have increasing coefficients. All operations, including the
test of signs at a selected real algebraic root, use integers or fractions.
"""
from fractions import Fraction as F
from itertools import product,permutations,combinations
from functools import lru_cache
from math import gcd,lcm
from pathlib import Path
import json
from check_complete import code,matrix

ONE = (1,)
X = (0,1)


def tidy(v):
    v = list(v)
    while len(v)>1 and not v[-1]:
        v.pop()
    return tuple(v) or (0,)


def add(*args):
    out = [0]*max(map(len,args))
    for v in args:
        for i,x in enumerate(v):
            out[i] += x
    return tidy(out)


def scale(c,v):
    return tidy(c*x for x in v)


def sub(u,v):
    return add(u,scale(-1,v))


def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return tidy(c)


def primitive(v):
    d = lcm(*(x.denominator for x in v))
    a = [int(x*d) for x in v]
    g = gcd(*a)
    if a[-1]<0:
        g = -g
    return tidy(x//g for x in a)


def signs(t):
    return (t>0)-(t<0)


def at(v,x):
    r = 0
    for a in reversed(v):
        r = r*x+a
    return r


def det(M):
    n = len(M)
    terms = []
    for p in permutations(range(n)):
        v = ONE
        for i,j in enumerate(p):
            v = mul(v,M[i][j])
        terms.append(scale((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)),v))
    return add(*terms)


def features(word):
    return [(i,j) for i,a in enumerate(word) if a=='1'
            for j,b in enumerate(word) if b=='0']


def gram(pairs,n,x):
    """Scaled integer Gram for each pair difference on one true piece."""
    s,t = [],[]
    for i,j in pairs:
        v = [x[k+i]-x[k+j] for k in range(n)]
        s.append(sum(v))
        t.append(sum((2*k+1-n)*a for k,a in enumerate(v)))
    den = n*max(1,n*n-1)
    return den,[[max(1,n*n-1)*a*b+3*r*u for b,u in zip(s,t)] for a,r in zip(s,t)]


def cycle(word,path):
    h = len(word)-1
    pairs = features(word)
    q = [[F(0) for _ in pairs] for _ in pairs]
    for i,(a,b,c,n,v) in enumerate(path):
        x = tuple(v>>j & 1 for j in range(n+h))
        assert code(x[:h]) == a//3 and code(x[n:]) == b//3
        assert path[(i+1)%len(path)][0] == b
        assert matrix(x,n)[3*(a%3)+b%3] == c
        den,G = gram(pairs,n,x)
        for r,row in zip(q,G):
            for j,v in enumerate(row):
                r[j] += F(v,den*len(path))
    return F(sum(e[2] for e in path),len(path)),q


def lincomb(terms):
    coeff = [k for k,_ in terms]
    return [[sum(k*v for k,v in zip(coeff,item)) for item in zip(*row)]
            for row in zip(*(Q for k,Q in terms))]


def forms(data):
    # Fit the first two active energies by T+r*P. Every additional
    # active cycle must lie on that same line at the optimal contrast.
    (r,A),(s,B),*rest = data
    assert s != r
    P = lincomb([(1/(s-r),B),(-1/(s-r),A)])
    T = lincomb([(1,A),(-r,P)])
    return T,P,[lincomb([(1,M),(-u,P),(-1,T)]) for u,M in rest]


def roots(word,equalities):
    if word=='0011':
        M, = equalities
        return primitive([M[2][2],2*M[1][2],M[1][1]]),[(0,),X,ONE,(0,)]
    def quad(M):
        return (M[2][2],2*M[0][2],M[0][0]),(2*M[1][2],2*M[0][1]),M[1][1]
    (A,B,C),(D,E,J) = map(quad,equalities)
    # Unknown unnormalized pair weights (x,y,1). Eliminate y².
    N = sub(scale(C,D),scale(J,A))
    H = sub(scale(J,B),scale(C,E))
    den = lcm(*(v.denominator for v in N+H))
    H = tuple(int(v*den) for v in H)
    N = tuple(int(v*den) for v in N)
    g = gcd(*N,*H)
    H,N = tuple(v//g for v in H),tuple(v//g for v in N)
    if not C:
        A,B,C = D,E,J
    P = add(mul(A,mul(H,H)),mul(B,mul(N,H)),scale(C,mul(N,N)))
    return primitive(P),[mul(X,H),N,H]


def load_input(word):
    rows = json.loads(Path(__file__).with_name('patterns_checks.json').read_text())
    row = next(t for t in rows if t['word']==word)
    order = [0,2,1,3] if word=='0001' else [0,1,2,3] if word=='0010' else [0,1,2]
    return [row['support'][i]['cycle'] for i in order]


def rem(u,p):
    out = list(u)
    while len(out)>=len(p):
        c = F(out.pop(),p[-1])
        for j,a in enumerate(reversed(p[:-1])):
            out[-1-j] -= c*a
    return tidy(out)


def isolate(p):
    # A single sign variation gives at most one positive root.
    assert p[0]<0<p[-1]
    assert all(a<=0 or b>=0 for i,a in enumerate(p) for b in p[i+1:])
    d = 10**32
    a,b = 0,8*d
    assert at(p,8)>0
    while a+1<b:
        m = (a+b)//2
        if at(p,F(m,d))>0:
            b = m
        else:
            a = m
    assert at(p,F(a,d))<0<at(p,F(b,d))
    return a,b,d


class Root:
    def __init__(self,p):
        self.p = p
        a,b,d = isolate(p)
        self.interval = [a,b,d]
        self.lo = [a**j*d**(len(p)-2-j) for j in range(len(p)-1)]
        self.hi = [b**j*d**(len(p)-2-j) for j in range(len(p)-1)]

    def sign(self,v):
        if len(v)>=len(self.p):
            v = rem(v,self.p)
        lo = sum(c*(self.lo[i] if c>0 else self.hi[i]) for i,c in enumerate(v))
        hi = sum(c*(self.hi[i] if c>0 else self.lo[i]) for i,c in enumerate(v))
        assert lo>0 or hi<0 or lo==hi==0, (v,lo,hi)
        return signs(lo)

    def bracket(self,v,w):
        assert self.sign(w)>0
        d = 10**18
        a,b = 0,5*d
        def test(m):
            return self.sign(sub(scale(d,v),scale(m,w)))
        assert test(a)>0>test(b)
        while a+1<b:
            m = (a+b)//2
            if test(m)>0:
                a = m
            else:
                b = m
        assert test(a)>0>=test(b)
        return [a,b,d]


def matvec(M,z):
    return [add(*(scale(t,x) for t,x in zip(row,z))) for row in M]


def dot(v,w):
    return add(*(mul(a,b) for a,b in zip(v,w)))


def lower(root,data,z,k):
    active = [i for i,y in enumerate(z) if root.sign(y)>0]
    assert len(data)==len(active)+(k is not None)
    gradients = [matvec(M,z) for _,M in data]
    rows = [[ONE for _ in data]]
    if k is not None:
        rows.append([(r,) for r,_ in data])
    rows += [[sub(v[i],v[active[-1]]) for v in gradients] for i in active[:-1]]
    den = det(rows)
    s = root.sign(den)
    assert s
    den = scale(s,den)
    nums = []
    for j in range(len(data)):
        rhs = [ONE]+([] if k is None else [(k,)])+[(0,)]*(len(active)-1)
        q = [r[:j]+[v]+r[j+1:] for r,v in zip(rows,rhs)]
        nums.append(scale(s,det(q)))
    assert root.sign(sub(add(*nums),den))==0
    if k is not None:
        assert root.sign(sub(add(*(scale(r,g) for (r,_),g in zip(data,nums))),scale(k,den)))==0
    gradient = [dot(nums,row) for row in zip(*gradients)]
    for i,v in enumerate(gradient):
        t = root.sign(sub(v,gradient[active[-1]]))
        assert t>=0 and (i not in active or t==0), (i,t)
    return nums,den


def setup(word):
    data = [cycle(word,path) for path in load_input(word)]
    T,P,eq = forms(data)
    p,z = roots(word,eq)
    root = Root(p)
    orientation = root.sign(z[-2] if word=='0011' else z[-1])
    z = [scale(orientation,v) for v in z]
    assert all(root.sign(v)>=0 for v in z) and root.sign(add(*z))>0
    for Q in eq:
        assert root.sign(dot(z,matvec(Q,z)))==0
    return root,data,z,T,P


def prime_witness(p):
    for q in range(2,100):
        if any(q%i==0 for i in range(2,q)) or not p[-1]%q:
            continue
        if any(at(p,i)%q==0 for i in range(q)):
            continue
        if len(p)==5 and any(all(a%q==0 for a in rem(p,(i,j,1)))
                             for i,j in product(range(q),repeat=2)):
            continue
        assert len(p) in (3,5)
        return q
    raise ValueError(p)


def minimal(p,u,v):
    """Polynomial of the quotient u/v using maximal minors in Q[x]/p."""
    d = len(p)-1
    cols = []
    for j in range(d+1):
        w = ONE
        for i in range(d):
            w = rem(mul(w,u if i<j else v),p)
        cols.append([(c,) for c in w+(0,)*(d-len(w))])
    coeff = [(-1)**i*det(cols[:i]+cols[i+1:])[0] for i in range(d+1)]
    assert coeff[-1] # independence of 1, ..., (u/v)^(d-1)
    for row in zip(*cols):
        assert sum(a*x[0] for a,x in zip(coeff,row))==0
    return primitive(coeff)


def bounds(root,data,z):
    # Numerators of the mixing fractions are affine in the budget.
    a,d = lower(root,data,z,F(0))
    b,e = lower(root,data,z,F(1))
    assert e==d
    slopes = [sub(t,u) for t,u in zip(b,a)]
    def mass(k):
        return [add(u,scale(k,v)) for u,v in zip(a,slopes)]
    assert all(root.sign(t)>0 for t in mass(F(3,2)))
    left,right = [],[]
    for i,(u,v) in enumerate(zip(a,slopes)):
        if root.sign(v)>0 and root.sign(u)<0:
            left.append((root.bracket(scale(-1,u),v),i))
        if root.sign(v)<0 and root.sign(add(u,scale(5,v)))<0:
            right.append((root.bracket(u,scale(-1,v)),i))
    L,i = max(left)
    R,j = min(right)
    lo = F(L[1],L[2])
    hi = F(R[0],R[2])
    assert lo<F(3,2)<hi
    for k in lo,hi:
        nums,den = lower(root,data,z,k)
        assert all(root.sign(v)>=0 for v in nums)
        assert den==d and all(root.sign(sub(v,w))==0 for v,w in zip(nums,mass(k)))
    return dict(left=L,right=R,vanishing=[i,j])


def upper(word,root,z,T,P,*,normalize=False):
    h = len(word)-1
    n0 = h+6
    pairs = features(word)
    def den(n):
        return n*max(1,n*n-1)
    # Store every energy and price in the same positive units.
    R = [rem(mul(u,v),root.p) for u in z for v in z]
    D = lcm(*(x.denominator for r in R for x in r))
    R = [tuple(int(t*D) for t in v) for v in R]
    common = gcd(*(x for r in R for x in r)) if normalize else 1
    if common>1:
        R = [tuple(x//common for x in r) for r in R]
    L = lcm(*(den(n) for n in range(1,n0+4)),
            *(t.denominator for M in (T,P) for row in M for t in row))
    def evaluate(G,m):
        assert all(m%c.denominator==0 for row in G for c in row)
        return add(*(scale(int(c*m),r) for row,rr in zip(G,groups)
                     for c,r in zip(row,rr)))
    groups = [R[j:j+len(z)] for j in range(0,len(R),len(z))]
    t,p = evaluate(T,L),evaluate(P,L)
    sign = root.sign
    assert sign(p)>=0 and sign(t)>0
    def piece(bits,n):
        d,G = gram(pairs,n,bits)
        return evaluate(G,L//d)
    edges = {}
    @lru_cache(None)
    def modes(i,j,mat):
        return [(3*i+a//3,3*j+a%3,c) for a,c in enumerate(mat) if c<10**6]
    def key(x,n):
        return (code(x[:h]),code(x[n:]),matrix(x,n))
    paths = {}
    def insert(K,e,n,x):
        # Max over each distinct mode matrix and bit fields.
        if K not in edges or sign(sub(e,edges[K]))>0:
            edges[K] = e
            paths[K] = []
        if not sign(sub(e,edges[K])):
            paths[K].append((n,code(x)))
    small = 0
    for n in range(1,n0):
        for x in product((0,1),repeat=n+h):
            insert(key(x,n),piece(x,n),n,x)
            small += 1
    tails = []
    for w in product((0,1),repeat=2*h+3):
        Es = []
        for n in range(n0,n0+4):
            x = w[:h+1]+(w[h+1],)*(n-h-2)+w[h+2:]
            if n==n0:
                K = key(x,n)
            assert key(x,n)==K
            e = piece(x,n)
            insert(K,e,n,x)
            Es.append(e)
        tails.append((K,Es))

    # Longest walk potentials. Check every edge inequality after relaxation.
    weights = {}
    for K,e in edges.items():
        for i,j,c in modes(*K):
            w = sub(e,add(t,scale(c,p)))
            if (i,j) not in weights or sign(sub(w,weights[i,j]))>0:
                weights[i,j] = w
    pi = [(0,)]*(3<<h)
    for _ in range(len(pi)-1):
        moved = False
        for (i,j),w in weights.items():
            q = add(pi[i],w)
            if sign(sub(q,pi[j]))>0:
                pi[j] = q
                moved = True
        if not moved:
            break
    def cap(K):
        best = None
        for i,j,c in modes(*K):
            q = add(t,scale(c,p),sub(pi[j],pi[i]))
            if best is None or sign(sub(q,best))<0:
                best = q
        return best
    caps = {K:cap(K) for K in edges}
    for K,e in edges.items():
        assert sign(sub(caps[K],e))>=0, (K,e,caps[K])

    extra = 0
    for K,Es in tails:
        fee = caps[K]
        assert sign(fee)>=0
        if not sign(fee):
            assert all(sign(e)==0 for e in Es)
            continue
        ds = [scale(den(n),sub(fee,e)) for n,e in enumerate(Es,n0)]
        a,b,c,d = ds
        b,c,d = sub(b,a),sub(c,b),sub(d,c)
        c,d = sub(c,b),sub(d,c)
        d = sub(d,c)
        assert d==scale(6,fee)
        step = 0
        while True:
            assert sign(a)>=0
            if sign(b)>=0 and sign(c)>=0:
                break
            step += 1
            a,b,c = add(a,b),add(b,c),add(c,d)
        # Strict positivity at all lengths beyond the four sampled ones.
        assert step<=3
        for _ in range(step,4):
            a,b,c = add(a,b),add(b,c),add(c,d)
        assert sign(a)>0
        extra = max(step,extra)
    graph = [[] for _ in pi]
    for K,e in edges.items():
        for i,j,c in modes(*K):
            if sign(sub(e,add(t,scale(c,p),sub(pi[j],pi[i]))))==0:
                # If the allowed energy is zero then any omitted longer
                # representative has zero gradient as well.
                for n,x in (paths[K] if sign(e) else paths[K][:1]):
                    graph[i].append((i,j,c,n,x))
    dual = dict(short=small,families=len(tails),max_extra=extra,
                scale=D*L,intercept=t,price=p,potentials=pi)
    if normalize:
        dual['divisor'] = common
    return graph,dual


def verify(word):
    root,data,z,T,P = setup(word)
    q = prime_witness(root.p)
    t,p = [dot(z,matvec(M,z)) for M in (T,P)]
    u = add(t,scale(F(3,2),p))
    v = scale(2,mul(add(*z),add(*z)))
    f = minimal(root.p,u,v)
    interval = bounds(root,data,z)
    graph,cert = upper(word,root,z,T,P)
    for a,b in [(t,'intercept'),(p,'price')]:
        assert root.sign(sub(scale(cert['scale'],a),cert[b]))==0
    whole = maximal(word,root,z,graph)
    for k in ('left','right'):
        assert whole[k]['bracket']==interval[k]
    if len(root.p)==5:
        whole['degree_test'] = uniform(root.p,t,p,v)
    return dict(word=word,cycles=load_input(word),root_poly=root.p,root=root.interval,
                prime=q,weights=z,minimal_poly=f,rho=root.bracket(u,v),
                inner_segment=interval,maximal=whole,dual=cert)


def main():
    from check_complete import EQUAL,times
    cube = times(EQUAL,times(EQUAL,EQUAL))
    assert times(cube,EQUAL)==cube
    print(json.dumps([verify(w) for w in ('0001','0010','0011')],sort_keys=True,indent=2))


def uniform(p,t,u,v):
    """No rational point (a:b) makes (a*t+b*u)/v drop in degree."""
    d = len(p)-1
    D = lcm(*(x.denominator for x in t+u+v))
    t,u,v = (scale(D,z) for z in (t,u,v))
    for q in range(2,100):
        if p[-1]%q==0 or any(q%i==0 for i in range(2,q)):
            continue
        def test(a,b):
            y = add(scale(a,t),scale(b,u))
            cols = []
            for j in range(d):
                w = ONE
                for i in range(d-1):
                    w = rem(mul(w,y if i<j else v),p)
                cols.append([((x.numerator*pow(x.denominator,-1,q))%q,)
                             for x in w+(0,)*(d-len(w))])
            return det(cols)[0]%q
        residues = [test(1,i) for i in range(q)]+[test(0,1)]
        if all(residues):
            return dict(prime=q,residues=residues)
    raise ValueError(p)


def tight_cycles(graph):
    def walk(path,prev):
        for e in graph[prev[-1]]:
            j = e[1]
            if j==prev[0]:
                yield path+[e]
            elif j>prev[0] and j not in prev:
                yield from walk(path+[e],prev+[j])
    for i in range(len(graph)):
        yield from walk([],[i])


def maximal(word,root,z,graph):
    sign = root.sign
    first = add(*(scale(i-j,a) for (i,j),a in zip(features(word),z)))
    assert sign(first)!=0
    # All hit and miss marginals are positive. In the 2 by 2 case
    # the fourth gradient equality follows from the other two.
    for k in range(len(word)):
        assert sign(add(*(a for pair,a in zip(features(word),z) if k in pair)))>0
    size = len(word)-1
    assert len(z)==size or word=='0011'
    bank = {}
    total = 0
    for path in tight_cycles(graph):
        total += 1
        r,Q = cycle(word,path)
        v = matvec(Q,z)
        cols = (ONE,)+tuple(sub(y,v[0]) for y in v[1:size])
        if word=='0011':
            assert not sign(sub(add(v[0],v[3]),add(v[1],v[2])))
        bank.setdefault((r,cols),path)
    low = high = None
    count = 0
    def cmp(a,b):
        return sign(sub(mul(a[0],b[1]),mul(a[1],b[0])))
    for m in range(1,size+1):
        for keys in combinations(bank,m):
            mat = list(zip(*(v for r,v in keys)))
            for rows in combinations(range(size),m):
                A = [mat[i] for i in rows]
                den = det(A)
                s = sign(den)
                if s:
                    break
            else:
                continue
            den = scale(s,den)
            x = []
            for j in range(m):
                M = [mat[i][:j]+((int(i==0),),)+mat[i][j+1:] for i in rows]
                x.append(scale(s,det(M)))
            if any(sign(v)<0 for v in x):
                continue
            if sign(sub(add(*x),den)) or any(sign(dot(row,x)) for row in mat[1:]):
                continue
            num = add(*(scale(k[0],v) for k,v in zip(keys,x)))
            point = (num,den,[list(bank).index(k) for k in keys])
            count += 1
            if low is None or cmp(point,low)<0:
                low = point
            if high is None or cmp(point,high)>0:
                high = point
    def record(point):
        a,b,index = point
        return dict(bracket=root.bracket(a,b),cycles=index,
                    numerator=list(map(str,a)),denominator=list(map(str,b)))
    assert low and high and cmp(low,high)<0
    return dict(paths=list(bank.values()),cycles_before_merging=total,
                feasible_bases=count,left=record(low),right=record(high))


if __name__=='__main__':
    main()

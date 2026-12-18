"""Integer certificates for the affine Rademacher bound in SWITCH.md."""
from collections import Counter
from fractions import Fraction as F
from math import comb, lcm

ROOTS = (390, 1175, 1973, 2800, 3673, 4628, 5752)


def product(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i+j] += a*b
    return r


def majorant():
    """P(z^2) is tangent to z at each listed positive node."""
    d = 2*len(ROOTS)-1
    a = []
    for r in ROOTS:
        x = F(r, 1000)
        a.append([x**(2*i) for i in range(d+1)]+[x])
        a.append([F(0)]+[2*i*x**(2*i-1) for i in range(1,d+1)]+[F(1)])
    for i in range(d+1):
        t = a[i][i]
        a[i] = [v/t for v in a[i]]
        for j in range(d+1):
            if i != j and (t := a[j][i]):
                a[j] = [x-t*y for x,y in zip(a[j],a[i])]
    q = lcm(*(v[-1].denominator for v in a))
    p = [int(v[-1]*q) for v in a]
    h = [0]*(2*d+1)
    h[::2] = p
    h[1] = -q
    for r in ROOTS*2:
        z = []
        for v in h[:-1]:
            z.append(F(1000*z[-1]-v if z else -v, r))
        assert 1000*z[-1] == h[-1]
        h = z
    assert min(h)>0 and q>0
    return p,q


def moments(n,d):
    """Even moments of sum (u+w(2j+1-n)) B_j in ascending powers of w^2."""
    k = [0]
    for j in range(1,d+1):
        k.append(1-sum(comb(2*j-1,2*i-1)*k[i] for i in range(1,j)))
    # k[j] above is the order-2j cumulant of one sign.
    coords = [sum((2*a+1-n)**(2*i) for a in range(n)) for i in range(d+1)]
    k = [[k[j]*comb(2*j,2*i)*coords[i] for i in range(j+1)] for j in range(d+1)]
    m = [[1]]+[[0]*(j+1) for j in range(1,d+1)]
    for j in range(1,d+1):
        for i in range(1,j+1):
            z = comb(2*j-1,2*i-1)
            m[j] = [a+z*b for a,b in zip(m[j],product(m[j-i],k[i]))]
    return m


def difference(n,p,q):
    d = len(p)-1
    m = moments(n,d)
    powers = [[1]]
    for _ in range(d):
        powers.append(product(powers[-1],m[1]))
    s = [827*q*x for x in powers[d]]
    for i,a in enumerate(p):
        s = [x-1000*a*y for x,y in zip(s,product(m[i],powers[d-i]))]
    return s


def large():
    p,q = majorant()
    d = len(p)-1
    a = [difference(n,p,q) for n in range(20,20+3*d+2)]
    count = 0
    for j in range(d+1):
        r = [v[j] for v in a]
        for _ in range(1+d+2*j):
            assert r[0]>=0
            count += 1
            r = [y-x for x,y in zip(r,r[1:])]
        assert not any(r)
    return count


def histogram(n):
    data = Counter({(0,0): 1})
    for j in range(n):
        nxt = Counter()
        for (u,v),w in data.items():
            for s in (-1,1):
                nxt[u+s,v+s*(2*j+1-n)] += w
        data = nxt
    h = Counter()
    for (u,v),w in data.items():
        h[abs(u),abs(v)] += w
    assert sum(h.values()) == 1<<n
    return h


def small(n):
    h = histogram(n)
    e = n*(n*n-1)//3
    best = F(0)
    for a,b in [(1,0)]+list(h):
        if not a:
            continue
        x = sum(u*w for (u,v),w in h.items() if v*a<=u*b)
        y = sum(v*w for (u,v),w in h.items() if v*a>u*b)
        best = max(best,(F(x*x,n)+F(y*y,e))/4**n)
    assert best < F(841 if n<7 else 827,1000)**2
    return str(best)


def checks():
    return {"square_bounds": [small(m) for m in range(4,20)],"newton": large()}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(checks())

"""Exact interval certificates for the two Fourier multipliers in SPECTRAL.md."""
from math import comb
from functools import lru_cache


# (positive lag coefficients, power, numerator, denominator, last short length)
CONTRAST = ((3426,2124,617,811,488,290,463,287,145,268,217,106,149,156,
             110,91,52,41,78,64,17), 2, 8, 3, 42)
PAIRS = ((5379,2822,89,751,240,0,336,99,0,176,107), 1, 247, 100, 45)


def add(a, b, w=1):
    p = a + [0] * max(0, len(b)-len(a))
    for i, v in enumerate(b):
        p[i] += w*v
    return p


def multiply(a, b):
    p = [0]*(len(a)+len(b)-1)
    for i, v in enumerate(a):
        for j, u in enumerate(b):
            p[i+j] += v*u
    return p


@lru_cache(None)
def chebyshev(n):
    if n == 0:
        return [1]
    if n == 1:
        return [0, 1]
    return add([0]+[2*v for v in chebyshev(n-1)], chebyshev(n-2), -1)


def inequalities(spec):
    w, power, a, b, last = spec
    den = sum(w)**power
    t = [sum(w)]
    for i, v in enumerate(w, 1):
        t = add(t, chebyshev(i), -v)
    q = t if power == 1 else multiply(t, t)
    yield add([9*den, -9*den], q, -1)
    for m in range(1, last+1):
        for y in [[1]*m, [2*j+1-m for j in range(m)]]:
            e = sum(v*v for v in y)
            if not e:
                continue
            p = [e]
            for d in range(1,m):
                p = add(p, chebyshev(d), 2*sum(i*j for i,j in zip(y,y[d:])))
            yield add([a*e*den], multiply(q,p), -b)
    # m sin(w/2) <= 5/2, or > 5/2.
    m = last+1
    assert 18*25*b <= 4*m*a
    assert 18*3*49*m*b <= 25*(m*m-1)*a


def homogeneous(p):
    # (x+y)^d p((x-y)/(x+y)), coefficients in ascending power of y
    h = []
    for k, v in enumerate(reversed(p)):
        h = add(multiply(h, [1,-1]) if h else [], [v*comb(k,i) for i in range(k+1)])
    return h


@lru_cache(None)
def row(n):
    return [comb(n,i) for i in range(n+1)]


def left(p):
    # H(2x+y,y)
    q = [0]*len(p)
    for i, a in enumerate(p):
        for j, b in enumerate(row(len(p)-1-i)):
            q[i+j] += a*b
    return [a << (len(q)-1-i) for i,a in enumerate(q)]


def prove(p, remaining=26):
    if min(p) >= 0:
        return 1, 0
    if not remaining or min(p[0],p[-1]) < 0:
        raise ArithmeticError("failed subdivision")
    n, d = prove(left(p), remaining-1)
    m, f = prove(left(p[::-1]), remaining-1)
    return n+m, 1+max(d,f)


def check(spec):
    witnesses = [prove(homogeneous(p)) for p in inequalities(spec)]
    return dict(polynomials=len(witnesses), leaves=sum(n for n,d in witnesses),
                depth=max(d for n,d in witnesses))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(check(CONTRAST), check(PAIRS))

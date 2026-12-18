"""Exact finite inequalities for SWITCH.md. Entropies are enclosed in integer units."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt

UNIT = 10**18


def mantissa(x, y):
    assert y <= x <= 2*y
    # ln(x/y) = 2 atanh((x-y)/(x+y)). Each division loses <1.
    n = 22
    assert 3**(2*n+1) > 3*UNIT
    a,b = x-y,x+y
    p = sum((2*UNIT*a**j)//(j*b**j) for j in range(1,2*n,2))
    return p,p+n+1


LN2 = mantissa(2,1)


@lru_cache(None)
def ln(x):
    assert x>0
    n = x.bit_length()-1
    a,b = mantissa(x,1<<n)
    return a+n*LN2[0],b+n*LN2[1]


def entropy(counts):
    """Natural units times UNIT, outward-rounded at both ends."""
    total = sum(counts)
    a,b = ln(total)
    return (a-(sum(c*ln(c)[1] for c in counts if c)+total-1)//total,
            b-sum(c*ln(c)[0] for c in counts if c)//total)


def noisy5():
    # States hold six bits preceding the incoming bit. The middle
    # five-site response and its two neighbors then all fit.
    def field(word):
        return 2*(word & 31).bit_count()-5
    noise = []
    rates = []
    score = 0
    for word in range(128):
        z = field(word >> 1)
        changes = sum(z*field(word >> s)<0 for s in (0,2))
        e = (1,19,150)[changes] if abs(z)==1 else 0
        noise.append(e if z<0 else 1000-e)
        rates.append(entropy((e,1000-e))[0])
        score += abs(z)*(1000-2*e)
    assert score**2>827**2 * 128**2 * 5
    rows = [[1]*64]
    totals = []
    for k in range(10):
        out = []
        for row in rows:
            left,right = [0]*64,[0]*64
            for word,p in enumerate(noise):
                s = word & 63
                left[s] += row[word>>1]*(1000-p)
                right[s] += row[word>>1]*p
            out.extend((left,right))
        rows = out
        if k>=8:
            masses = list(map(sum,rows))
            assert sum(masses)==64*2000**(k+1)
            totals.append(entropy(masses))
    upper = totals[1][1]-totals[0][0]-sum(rates)//128
    assert 1000*upper<575*LN2[0]
    assert 1000*(LN2[0]-entropy((173,1827))[1])>575*LN2[1]
    return {"output_numerator":score,"cost_upper_millibits":575}


def majority3():
    # Reveal the first two bits, then the first six majorities.
    buckets = Counter()
    for word in range(512):
        key = word&3
        for i in range(6):
            key = 2*key + int(((word>>i)&7).bit_count()>=2)
        new = int(((word>>6)&7).bit_count()>=2)
        buckets[key,new] += 1
    hist = [(buckets[k,0],buckets[k,1]) for k in range(256)]
    hist = [(a,b) for a,b in hist if a+b]
    lower = sum((a+b)*entropy((a,b))[0] for a,b in hist)//512
    assert 1000*lower>761*LN2[1]
    target = LN2[1]-entropy((158,1842))[0]
    assert 1000*(target+entropy((23,977))[1])<760*LN2[0]
    assert F(1454,1000)**2/3+F(92,1000)**2/2 < F(842,1000)**2
    return {"majority_history":len(hist),"lower_millibits":761}


def root_upper(x):
    n = x.numerator*UNIT**2
    return F(isqrt(n//x.denominator)+1,UNIT)


def hyper(x,start):
    assert 0<x<=3
    # Terms increase in exponent by 2, then the tail ratio is below 1/2.
    last = 28+start
    p = sum(x**j/factorial(j) for j in range(start,last+1,2))
    return p,p+x**last/factorial(last)


def upper_log(x):
    return ln(x.numerator)[1]-ln(x.denominator)[0]


def vertex():
    target = LN2[1]-entropy((158,1842))[0]
    assert 3*842*UNIT-1000*target>2109*UNIT
    bound = 0
    for j in range(842,913,2):
        a,c = F(j,1000),F(j+2,1000)
        d = root_upper(2*(1-a*a))
        r = hyper(3*d,1)[1]/hyper(3*a,1)[0]
        assert r<1
        cost = 4*upper_log(hyper(3*c,0)[1])+upper_log(1/(1-r*r))
        bound = max(bound,cost)
    assert 1000*bound<4*2109*UNIT
    return {"vertex_millinats":(1000*bound+4*UNIT-1)//(4*UNIT)}


def checks():
    return {**noisy5(),**majority3(),**vertex()}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(checks())

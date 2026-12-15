"""Exact checks for the amplitude-band argument on the original samples."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random
import json

from carrier import Witness
from check_separate import select
from ramp_match import matches


def parts(x):
    a = 0
    while a < len(x):
        b = min(a+2, len(x))
        while b < len(x) and x[b]+x[b-2] == 2*x[b-1]:
            b += 1
        yield a, b
        a = b


def sq(v):
    return sum(a*a for a in v)


def tv(v):
    return abs(v[0])+abs(v[-1])+sum(abs(x-y) for x, y in zip(v, v[1:]))


def band(a):
    assert a > 0
    return a.bit_length()-1


def compare(c, e, p, q):
    # sign of c/sqrt(e) - p/q
    if c < 0:
        return -compare(-c, e, -p, q)
    if p < 0:
        return 1
    v = (c*q)**2-p*p*e
    return (v > 0)-(v < 0)


def audit(x, y, p, q, stats):
    W, n = len(y), len(x)-len(y)
    assert 0 <= n <= W
    yc = [W*v-sum(y) for v in y]
    Y = sq(yc)//W
    if not Y:
        return
    V, C, signs = [], [], []
    for i in range(n+1):
        u = x[i:i+W]
        v = W*sq(u)-sum(u)**2
        c = sum(a*b for a, b in zip(u, yc))
        s = compare(c, v*Y, p, q)
        if not v or not s:
            return
        V.append(v)
        C.append(c)
        signs.append(s)
    G = 1
    while any(s*compare(c, v*Y, p*G+s*q, q*G) < 0 for s, v, c in zip(signs, V, C)):
        G *= 2
    stats['signals'] += 1
    stats['windows'] += n+1
    stats['switches'] += sum(a != b for a, b in zip(signs, signs[1:]))
    xp, yp = list(parts(x)), list(parts(y))
    for a, b in yp:
        assert tv(yc[a:b])*sum(map(abs, yc[a:b])) <= 8*sq(yc[a:b])
    assert tv(yc)**2 <= 16*len(yp)*W*Y

    for lo in range(0, n+1, W//2+1):
        hi = min(n, lo+W//2)
        core = sorted(x[hi:lo+W])
        c = core[(len(core)-1)//2]
        z = [u-c for u in x]
        bins = {band(abs(u)) for u in z[lo:hi+W] if u}
        assert len(bins) < len(set(x))
        for i in range(lo, hi+1):
            assert W*sq(z[i:i+W]) <= 5*V[i]
        levels = set()
        for i in range(lo, hi):
            v = max(V[i:i+2])
            T = 1 << isqrt((v-1)//W).bit_length()
            assert W*T*T < 4*v <= 4*W*T*T
            levels.add(T)
            if signs[i] != signs[i+1]:
                if (2*G*(C[i]-C[i+1]))**2 >= W*Y*T*T:
                    stats['numerator'] += 1
                else:
                    assert p and 2*G*abs(z[i]-z[i+W]) >= T
                    stats['norm_only'] += 1
        original = Counter(band(m) for a, b in xp if (m := max(map(abs, z[a:b]))))
        charges = defaultdict(list)
        for T in sorted(levels):
            good = [i for i in range(lo, hi+1) if V[i] <= W*T*T]
            a, b = good[0], good[-1]+W
            assert sq(z[a:b]) <= 10*T*T
            runs, l1, variation = Counter(), Counter(), Counter()
            for l, r in xp:
                v = z[max(a, l):min(b, r)]
                if not v or not any(v):
                    continue
                m = max(map(abs, v))
                j = band(m)
                assert j in bins
                runs[j] += 1
                l1[j] += sum(map(abs, v))
                variation[j] += tv(v)
                assert m*m*len(v) <= 4*sq(v)
            for j in runs:
                assert runs[j] <= original[j]+2
                assert (1 << j)*l1[j] <= 40*T*T
                assert variation[j] <= (8 << j)*(original[j]+2)
            h = [i for i in range(lo, hi) if max(V[i:i+2]) <= 4*W*T*T and
                 (2*G*(C[i]-C[i+1]))**2 >= W*Y*T*T]
            if h:
                R = isqrt(W*Y)
                A = min(abs(u) for u in z[lo:hi+W] if R*T <= 4*G*tv(yc)*abs(u))
                assert R*len(h)*A <= 4*G*tv(yc)*208*T
                charges[band(A)].append((T, len(h)))
                stats['charged_edges'] += len(h)
            stats['hulls'] += 1
        for group in charges.values():
            for (T, count), (U, _) in product(group, repeat=2):
                assert U*count <= T*425984*len(yp)*G**2
            stats['repeated_tag'] += int(len(group) > 1)


def main():
    stats = Counter()
    for W in (2, 3, 4):
        for x, y, p in product(product((0, 1), repeat=2*W),
                               product((-1, 1), repeat=W), (-1, 0, 1)):
            audit(x, y, p, 3, stats)
    rng = Random(73129)
    for _ in range(480):
        W = rng.randint(4, 32)
        x = [rng.choice((0, 0, 0, 1, -5, 2**rng.choice((8, 145)))) for i in range(2*W)]
        y = [rng.randrange(-8, 9) for i in range(W)]
        audit(x, y, rng.randrange(-2, 3), 5, stats)
    # Changing value ranges while keeping the alphabet fixed.
    for h in (8, 127, 511):
        x = [0]*12+[1, 0, 2**h, 0, 0, -3, 0, 1, 2**h, 0]
        audit(x, list(range(13)), 1, 3, stats)
    for k, H, B in product((1, 2, 7, 200), (1, 5, 30), (1, 4, 17)):
        d = min(k, H, B)
        a, b, m, q = select(280, 83, 2800, d, 25)
        letters = {0} | {1 << (max(j, 0)//b) for j in range(1-q, a)}
        assert len(letters) <= k+1 and max(letters) <= 1 << (B-1)
        stats['bounded_constructions'] += 1
    for b, ratio in product((2, 4, 8), (1, 2)):
        a = b if ratio == 1 else 3*b+1
        w = Witness(a, 2, 16, 4*b, 2, 2, Fraction(8*b+ratio-1, 8*b),
                    Fraction(1), 256*b, Fraction(1, 8), spare=2048*b, hold=b)
        x, y = w.packed()
        assert 4*sum(n for n, v, _ in x if v) < w.W
        bins = {band(v) for _, v, _ in x if v}
        assert len(bins) <= (2 if ratio == 1 else 6)
        assert matches(x, y, w.target) == list(w.intervals())
        stats['grouped_constructions'] += 1
    print(json.dumps(stats, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

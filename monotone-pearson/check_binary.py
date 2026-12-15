"""Threshold transition. Integer tests for the parameters, signals and signed costs."""
from collections import Counter
from fractions import Fraction
from itertools import product, groupby
from math import isqrt
from random import Random
import json

from check_alphabet import compare, sq, tv
from ramp_match import matches


def select(r, s, W, g, J):
    a = min(r, W, s*g*g)
    l, h = 1, 1+min(s, g*g, J*g, W//a)
    while h-l > 1:
        u = (h+l)//2
        if a*u*u <= s*g*g and a*u**3 <= s*g*g*J**2:
            l = u
        else:
            h = u
    m = l
    q = (max(a*m*J*J, a*m*m)-1)//(g*g*J*J)+1
    assert a <= r and a*m <= W and q*m <= 2*s and 1 <= q <= a
    assert a*m <= q*g*g and a*m*m <= q*g*g*J*J
    K = 2*a*m
    assert (min(W, r*s, r*g*g, s*g*g, r*J*g) <= K or r*s*g*g <= K*K or
            r*r*s*g*g*J*J <= K**3)


def packed(v):
    return [(len(list(group)), x, 0) for x, group in groupby(v)]


def audit(a, P, d, U, q, target, stats):
    # The first sample of the periodic stream is omitted before inserting the pad.
    L, T = 3*a, 4*a
    W = 3*T*P+7
    full = [U]+[0]*(P-1-d)+[1]*d
    raw = full*(T+a)
    x = raw[1:a*P+1]+[0]*(W-T*P)+raw[a*P+1:]
    assert len(x) == W+a*P-1 and len(set(x)) <= (2 if U == 1 else 3)
    base = [0]*(W-L*P)+[1]*(L*P)
    ripple = [0]*(W-q*P)+[-1, 1]*(q*P//2)
    assert sum(ripple) == sum(b*v for b, v in zip(base, ripple)) == 0
    X = W*T*(U*U+d)-(T*(U+d))**2
    H = L*P*(W-L*P)
    V = W*q*P
    C = L*(U+d)*(W-T*P)
    assert target**2 < Fraction(C*C, X*H)
    # Ratio of the coefficients from the desired middle correlation.
    # Round down on a fixed integer grid, then check both exact scores.
    B = 1 << 16
    p, t = target.numerator, target.denominator
    A = isqrt((p*p*X*V*B*B)//(t*t*C*C-p*p*X*H))
    if p < 0:
        A = -A
    y = [A*h+B*v for h, v in zip(base, ripple)]
    Y = W*sq(y)-sum(y)**2
    assert Y == A*A*H+B*B*V
    G = 1
    while any(sign*compare(A*C+sign*B*W*q*U, X*Y, p*G+sign*t, t*G) < 0
              for sign in (-1, 1)):
        G *= 2
        assert G <= 2**30
    for i in range(a*P):
        z = x[i:i+W]
        sign = 1 if i%2 == 0 else -1
        cov = W*sum(u*v for u, v in zip(z, y))-sum(z)*sum(y)
        assert W*sq(z)-sum(z)**2 == X and cov == A*C+sign*B*W*q*U
        assert sign*compare(cov, X*Y, p*G+sign*t, t*G) >= 0
        stats['windows'] += 1
    assert len(packed(y)) <= 2+q*P
    assert len(packed(x)) <= 6*(T+a)+3
    if p >= 0:
        assert matches(packed(x), packed(y), target) == [(i, i) for i in range(0, a*P, 2)]
        stats['compressed_reports'] += 1
    stats['carriers'] += 1
    stats['binary_carriers'] += int(U == 1)
    stats['negative_thresholds'] += int(p < 0)
    stats['max_reciprocal_gap'] = max(stats['max_reciprocal_gap'], G)


def cost(x, y, mask):
    W = len(y)
    y = [W*u-sum(y) for u in y]
    dx = [b-a for a, b in zip(x, x[1:])]
    F = sum(map(abs, dx))
    a = [sum(u*v for u, v in zip(x[i:i+W], y)) for i in range(len(mask))]
    v = [b-c for b, c in zip(a[1:], a)]
    e = [b-c for b, c in zip(mask[1:], mask)]
    signed = sum(u*w for u, w in zip(v, e))
    assert sq(v) <= F*F*sq(y)
    assert signed*signed <= sq(e)*F*F*sq(y)
    variation = sum(abs(u-w) for u, w in zip(v, v[1:]))
    assert abs(signed) <= abs(v[0])+2*variation
    assert variation <= F*tv(y)


def main():
    stats = Counter()
    for p in product((1, 2, 7, 127, 2**80), (1, 3, 45, 2**77), (1, 71, 2**170),
                     (1, 8, 53, 2**45), (1, 2, 43, 2**67)):
        select(*p)
        stats['parameter_choices'] += 1
    for a, P, U, target in product((1, 3, 6), (8, 16), (1, 2, 5),
                                   (Fraction(-1, 4), Fraction(0), Fraction(1, 64), Fraction(1, 3))):
        audit(a, P, P-2, U, max(1, a//2), target, stats)
    for a in (2, 4):
        audit(a, 16, 2, 1, a, Fraction(1, 12), stats)
    rng = Random(883)
    for _ in range(1200):
        W = rng.randint(2, 40)
        n = rng.randint(1, W)
        x = [rng.randrange(-10, 12) for _ in range(W+n)]
        y = [rng.randrange(-8, 8) for _ in range(W)]
        cost(x, y, [rng.randrange(2) for _ in range(n+1)])
        stats['signed_costs'] += 1
    print(json.dumps(stats, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

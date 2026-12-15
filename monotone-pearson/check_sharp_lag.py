"""Check explicit periods, signed moments and an endpoint perturbation."""

from itertools import product
from fractions import Fraction as F
import json


def test_short():
    cases = {}
    for h in range(1, 5):
        best = F(0)
        winners, checked = [], 0
        # Only the smallest sizes are enumerated bit-by-bit.
        for n in range(1, 3*h+1):
            q = n*n-1 or 1
            top = 0
            for b in product((0, 1), repeat=n+h-1):
                x = (0,) + b
                u, v = 0, 0
                for i in range(n):
                    d = x[i+h]-x[i]
                    u += d
                    v += d*(2*i+1-n)
                r = q*u*u+3*v*v
                assert (9*h*h-1)*r <= 16*h**3*n*q
                top = max(top, r)
                checked += 1
            e = F(top, n*q)
            best = max(best, e)
            if e == F(16*h**3, 9*h*h-1):
                winners.append(n)
        assert winners == ([2,3] if h == 1 else [3*h])
        cases[h] = dict(checked=checked, lengths=winners, best=str(best))
    return cases


def products(h, k):
    x = ([0]*h+[1]*(2*h))*k+[0]*h
    y = list(range(1-3*h, 3*h, 2))*k
    W = len(y)
    E = sum(t*t for t in y)
    assert E == k*h*(9*h*h-1) and sum(y) == 0

    def evaluate():
        return [sum(a*b for a, b in zip(x[i:i+W], y)) for i in range(h+1)]

    raw = evaluate()
    for i, v in enumerate(raw):
        assert sum(x[i:i+W]) == k*2*h
        assert v == 2*k*h*(h-2*i)
    assert (9*h*h-1)*(raw[0]-raw[-1])**2 == 16*h**3*k*E
    x[0] = 1
    changed = evaluate()
    loss = 3*h-1
    assert changed == [raw[0]-loss]+raw[1:]
    g = [h*a-(h-i)*changed[0]-i*changed[-1] for i,a in enumerate(changed)]
    assert g == [0]+[(h-i)*loss for i in range(1, h+1)]
    return dict(lag=h, pieces=k, width=W, energy=E,
                sharp_drop=raw[0]-raw[-1], one_bit_loss=loss,
                chord_deviation=str(F(max(g), h)))


def main():
    assert __debug__
    checks = test_short()
    sample = [products(h, k) for h,k in [(1,1),(2,3),(3,8),(41,4),(256,2),(513,1)]]
    print(json.dumps(dict(short=checks, periods=sample), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

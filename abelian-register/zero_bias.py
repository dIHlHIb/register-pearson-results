"""Exact first and second moments. The RMS example assumes independent bytes."""
from fractions import Fraction as F
from math import sqrt


def row(f):
    v = [f(x) for x in range(256)]
    m = F(sum(v), 256)
    return min(v), max(v), m, F(sum(t*t for t in v), 256) - m*m


def special(x, shift):
    q = min(3, max(0, (x-shift)//52))
    return x-52*q-50*(x-52*q >= 50)


def moments(k):
    t = 2**k
    for shift, odd in [(0, 0), (8, t//2)]:
        rows = [(1, row(lambda x: special(x, shift))),
                (t-1-odd, row(lambda x: x % 52)),
                (odd, row(lambda x: (x+4) % 52))]
        lo, hi, mean, variance = (sum(n*r[i] for n, r in rows) for i in range(4))
        bias = 51*t//2-1-mean
        if (lo, hi) != (0, 51*t-2) or (shift and bias != 0):
            raise ValueError("residual or centering check failed")
        mse = variance+bias*bias
        print(f"t={t} shift={shift} odd={odd} bias={bias} MSE={mse} RMS={sqrt(mse):.6f}")


if __name__ == "__main__":
    for k in (8, 9, 10):
        moments(k)

"""Count optimal byte encoders, up to each origin and the common generator.

The structure theorems are proved in Lean. This cross-check enumerates
one-row possibilities or factors them into independent per-input choices.
It never enumerates tuples of 256 rows.
"""
from collections import Counter
from itertools import product
from math import comb, prod
import json


def half_rows():
    rows = set()
    for h in range(4):
        choices = [[q for q in range(9) if 0 <= 2*x+h-57*q <= 57] for x in range(256)]
        rows.update(product(*choices))
    hist = Counter()
    for row in rows:
        assert row[0] == 0 and row[32] == 1 and row[-1] == 8
        residuals = [2*x-57*q for x, q in enumerate(row)]
        hist[max(residuals)-min(residuals), -min(residuals)] += 1
        assert all(any(row[x] != row[x ^ (1 << i)] for x in range(256)) for i in range(8))
    assert hist == {(56, h): 1 for h in range(3)} | {
        (57, 0): 15, (57, 1): 14, (57, 2): 14, (57, 3): 15}
    return rows


def rows_at_rate(c):
    hi = {tuple((x+h)//c for x in range(256)) for h in range(c) if (255+h)//c == 8}
    assert all(r[0] == 0 and r[32] == 1 and r[255] == 8 for r in hi)
    assert len(hi) == 9*c-255
    short = [[q for q in range(8) if c*q <= x <= c*q+255-7*c] for x in range(256)]
    assert all(x//32 in s and len(s) <= 2 for x, s in enumerate(short))
    assert short[0] == [0] and short[-1] == [7]
    size = prod(map(len, short))
    assert size == 2**(7*(256-8*c))
    return hi, size


def counts():
    t = 256
    shapes = {c: rows_at_rate(c) for c in (29, 30, 31)}
    phase = {tuple((x+h)//32 for x in range(256)) for h in range(32)}
    assert all(r[32] == 1 for r in phase)
    assert len(phase) == 32 and sum(r[255] == 7 for r in phase) == 1
    half = half_rows()
    assert not half.intersection(shapes[29][0])
    for c, (high, _) in shapes.items():
        assert not high.intersection(phase)
        for d in shapes:
            if c != d:
                assert not high.intersection(shapes[d][0])

    def mixed(c, k):
        high, low = shapes[c]
        return comb(t, k)*low**k*len(high)**(t-k)

    totals = {}
    for m in range(1793, 2050):
        if m <= 2017:
            value = sum(comb(t, j)*31**j for j in range(m-1793+1))
            if m == 2017:
                value += sum(mixed(c, 32) for c in shapes)
        elif m < 2049:
            value = mixed(29, 2049-m)
        else:
            value = 6**t+3**t+t*(len(half)-3)*3**(t-1)
        totals[m] = value
    return totals, len(half)-3


def main():
    totals, exceptional = counts()
    print(json.dumps({
        "normalized_counts": {m: str(totals[m]) for m in (1793, 2048, 2049)},
        "budgets": len(totals),
        "maximum_at": max(totals, key=totals.get),
        "crossing_digits": len(str(totals[2017])),
        "exceptional_rows": exceptional,
        "support": {m: (768 if m <= 2017 else 2048-5*(2049-m))
                    for m in (1793, 2017, 2018, 2048, 2049)}
    }, indent=2))


if __name__ == "__main__":
    main()

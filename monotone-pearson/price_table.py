"""Rational certificates for a concave boundary on a closed interval.

The oracle returns (lower, upper_at_x, slope). The upper line must
majorize the entire function. All numerical inputs must be exact.
"""
from fractions import Fraction as F


def line(x, offer, y):
    return offer[1]+(y-x)*offer[2]


def refine(oracle, left, right, tolerance, cap):
    """Dyadic bisection with inexact certificates. Return cached rows and levels."""
    left, right, tolerance, cap = map(F, (left, right, tolerance, cap))
    if left >= right or tolerance <= 0 or cap < 0:
        raise ValueError("increasing interval, positive tolerance and nonnegative slope cap required")
    rows = {}
    def get(x):
        if x not in rows:
            l,u,s = map(F, oracle(x))
            if not (0 <= u-l <= tolerance/8 and 0 <= s <= cap):
                raise ValueError("insufficient accuracy or price outside bounds")
            rows[x] = (l,u,s)
        return rows[x]
    levels = []
    todo = [(left,right)]
    width = right-left
    while todo:
        split = []
        for x,y in todo:
            a,b = get(x),get(y)
            r = line(x,a,y)-b[0]
            l = line(y,b,x)-a[0]
            assert min(l,r) >= 0 and y-x == width
            if l+r > tolerance:
                t = (x+y)/2
                split.extend([(x,t),(t,y)])
        count = len(split)//2
        assert count <= 2**len(levels) and count*tolerance/2 <= width*cap
        levels.append(count)
        todo = split
        width /= 2
    assert sum(levels)+2 == len(rows)
    return dict(sorted(rows.items())), levels


def compress(rows, tolerance):
    """Cover the entire polygonal lower bound. Return selected line anchors.

    Against each upper line find the maximal interval certified by the
    piecewise affine interpolation of sampled lower values. For noisy lower
    values, use the connected component containing the line's own anchor.
    """
    x = sorted(rows)
    segments = []
    for i,t in enumerate(x):
        def gap(j):
            return line(t, rows[t], x[j])-rows[x[j]][0]-tolerance
        assert gap(i) <= 0
        def end(step):
            j = i
            while 0 <= j+step < len(x):
                a = gap(j+step)
                if a > 0:
                    b = gap(j)
                    return x[j]+(x[j+step]-x[j])*(-b)/(a-b)
                j += step
            return x[j]
        segments.append((end(-1), end(1), t))
    segments.sort()
    covered, j, anchors = x[0], 0, []
    while covered < x[-1]:
        best = (covered, None)
        while j < len(segments) and segments[j][0] <= covered:
            _,r,t = segments[j]
            if r > best[0]:
                best = (r,t)
            j += 1
        if best[0] == covered:
            raise ValueError("uncovered gap")
        covered = best[0]
        anchors.append(best[1])
    return anchors


def packing(rows, tolerance):
    """Find points that cannot share even an arbitrary affine majorant.

    A strict violation of the chord through the inflated endpoint uppers
    rules out that pair. Concavity rules out all pairs farther apart.
    """
    x = sorted(rows)
    i = 0
    points = [x[i]]
    for k in range(2,len(x)):
        a,c = x[i],x[k]
        if any((rows[b][0]-tolerance)*(c-a) >
               (c-b)*rows[a][1]+(b-a)*rows[c][1] for b in x[i+1:k]):
            points.append(c)
            i = k
    return points

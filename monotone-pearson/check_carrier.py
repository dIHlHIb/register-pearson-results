"""Independent checks of positive-threshold examples and terminal formulas."""
from collections import Counter
from fractions import Fraction
import json

from carrier import Witness, test_guard
from ramp_match import matches, Signal


def literal(runs):
    return [a+i*d for n, a, d in runs for i in range(n)]


def closed(w):
    lam, scale = w.ratio, w.h[w.T]
    def series(n, power=1):
        return sum(lam**(-power*l) for l in range(n))
    a,b = w.h[1:w.T+1][::-1],w.h[:w.T][::-1]
    assert Fraction(w.U*sum(a)+w.B*sum(b),scale)==(w.U+w.B/lam)*series(w.T)
    raw = w.U**2*sum(x*x for x in a)+w.B*sum(x*x for x in b)
    assert Fraction(raw,scale**2)==(w.U**2+w.B/lam**2)*series(w.T,2)
    common = sum(lam**(-l-(l//w.hold)*w.hold) for l in range(w.L))
    base = sum((w.U*x+w.B*y)*v for x,y,v in zip(a,b,w.v))
    assert Fraction(base,scale*w.v[0])==(w.U+w.B/lam)*common
    assert Fraction(a[0]-b[-1],scale)==1-lam**(-w.T)
    assert Fraction(a[0]**2-b[-1]**2,scale**2)==1-lam**(-2*w.T)
    gain = sum((x-y)*v for x,y,v in zip(a,b,w.v))
    assert Fraction(gain,scale*w.v[0])==(1-1/lam)*common


def trial(w, dense, totals):
    closed(w)
    x, y = w.packed()
    target = w.target
    p, q, g = target.numerator, target.denominator, w.G
    a, b = Signal(x), Signal(y)
    W = w.W
    assert a.n == W+w.S-1 and b.n == W and b.sums[-1] == 0
    assert w.Y == W*b.squares[-1]
    assert len(x) <= 6*(w.T+w.r)+3 and len(y) <= 5+(w.L+w.hold-1)//w.hold+w.q*w.P
    baseline = w.profile(0)[0]
    last, top = w.profile(w.r-1)
    h = 1
    while last+w.B*top[1] > 4**(h-1)*baseline:
        h += 1
    want = list(w.intervals())
    assert len(want) == w.m*w.r+1
    assert matches(x, y, target) == want
    dips = [(j*w.P+t,j*w.P+t) for j in range(w.r) for t in range(1,w.A,2)]
    assert matches(x, [(n,-c,-s) for n,c,s in y], -target) == dips
    if dense:
        tx, ty = literal(x), literal(y)
        for j in range(w.r):
            v, values = w.profile(j)
            assert test_guard(v, values, g, target)
            Y, slope, A, c, gain, low, even, late, diff, B = values
            assert v*w.ratio.denominator**(2*j) == baseline*w.ratio.numerator**(2*j)
            for t in range(w.P):
                i = j*w.P+t
                win = tx[i:i+W]
                X = W*sum(z*z for z in win)-sum(win)**2
                C = W*sum(u*z for u,z in zip(win, ty))
                steps = max(t+1-A, 0)
                assert X == v+slope*steps-(steps*diff)**2
                assert baseline <= X <= 4**(h-1)*baseline
                expected = (low if t%2 else c+even) if t<A else c+steps*gain+min(A,steps)%2*late
                assert C == expected
                if t<A and t%2:
                    assert g*p >= q and (C<=0 or (g*q*C)**2 <= (g*p-q)**2*X*Y)
                else:
                    assert C>0 and (g*q*C)**2 >= (g*p+q)**2*X*Y
                totals['literal_windows'] += 1
    totals['instances'] += 1
    totals['intervals_checked'] += len(want)
    totals['constant_norm'] += int(h == 1)
    totals['geometric_growth'] += int(h > 1)
    return dict(threshold=str(target), G=g, H=h, W=W, N=a.n, runs=len(x)+len(y),
                intervals=len(want), largest_sample_bits=max(abs(v).bit_length() for _,v,_ in x+y))


def main():
    counts = Counter()
    examples = []
    tiny = Witness(2,1,4,1,1,2,Fraction(2),Fraction(1),4,Fraction(1,4),0)
    assert tiny.G==9 and tiny.tune==3
    examples.append(trial(tiny, True, counts))
    for r, m, P, L, q, u, n, d, z in [
            (4,2,16,8,2,2,11,10,256), (3,1,8,8,2,2,1,1,160),
            (5,2,16,10,1,3,21,20,512), (2,3,18,10,3,2,1,1,660),
            (6,3,24,12,2,2,9,8,384)]:
        for target in [Fraction(1,8),Fraction(1,4),Fraction(2,5)]:
            for amplitude in (Fraction(1,2), Fraction(1)):
                w = Witness(r,m,P,L,q,u,Fraction(n,d),amplitude,z,target,spare=q%2)
                trial(w, True, counts)
    for args in [
            (8,5,40,16,3,3,Fraction(33,32),Fraction(1),1024,Fraction(2,3)),
            (5,5,100,40,2,3,Fraction(1),Fraction(1),10000,Fraction(4,5)),
            (3,6,150,96,2,3,Fraction(21,20),Fraction(1),200000,Fraction(9,10)),
            (24,12,96,24,3,4,Fraction(17,16),Fraction(2),10**12-72*96,Fraction(1,2))]:
        examples.append(trial(Witness(*args), False, counts))
    print(json.dumps(dict(totals=counts, examples=examples), indent=2))


if __name__ == '__main__':
    main()

"""Integer witness for positive Pearson thresholds. Use only standard Python.

The geometry is specified by r periods, active prefix 2m, total period P,
a tail of L periods and q oscillating periods. No window expansion is
needed to test the guard inequalities.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt


def test_guard(v, data, G, tau):
    p, q = tau.numerator, tau.denominator
    if p*G < q:
        return False
    y, d, a, c, b, minus, plus, late, spike, gap = data
    low, high = (G*p-q)**2*y, (G*p+q)**2*y
    gain = (G*q)**2
    return (v > 0 and gap*spike**2 <= d and c > 0 and b >= 0 and plus >= 0 and late >= 0
            and high*v <= gain*c*c and high*d <= gain*2*c*b
            and (minus <= 0 or gain*minus**2 <= low*v))


def merge(terms):
    out = []
    for n, x in terms:
        if not n:
            continue
        assert n > 0
        if out and x == out[-1][1]:
            n += out.pop()[0]
        out.append((n, x, 0))
    return out


@dataclass
class Witness:
    r: int
    m: int
    P: int
    L: int
    q: int
    U: int
    ratio: Fraction
    amplitude: Fraction
    blank: int
    target: Fraction
    precision: int = 12
    spare: int = 0
    hold: int = 1

    def __post_init__(self):
        assert 1 <= self.q <= self.L and self.r >= 1 and 1 <= self.m <= self.P//4
        assert self.U >= 1 and self.ratio >= 1 and self.amplitude > 0
        assert self.spare >= 0 and self.precision >= 0
        assert 0 < self.target < 1 and self.blank > 0 and self.blank%2 == 0
        self.A, self.B = 2*self.m, self.P-2*self.m
        self.S, self.T = self.r*self.P, self.r+self.L
        self.W = self.S + self.blank + self.T*self.P + self.spare
        n, d = self.ratio.numerator, self.ratio.denominator
        e = self.T + self.r - 1
        self.h = [d**e]
        for _ in range(e):
            self.h.append(self.h[-1]*n//d)
        scale = self.blank << self.precision
        self.v = [self.amplitude.denominator*scale*n**(self.L-1)]
        for _ in range(self.L-1):
            self.v.append(self.v[-1]*d//n)
        assert self.hold >= 1
        if self.hold > 1:
            self.v = [self.v[(j//self.hold)*self.hold] for j in range(self.L)]
        self.z = [self.amplitude.numerator*scale*n**(self.L-1)]*self.q+[0]*(self.L-self.q)
        self.floor = -self.P*sum(self.v)//self.blank
        self.tune = 0
        # Place the requested threshold halfway between the unperturbed
        # plateau and a dip. Rounding is checked by the integer guards.
        V, (Y, _, _, C, _, F, *_) = self.profile(0)
        p, q = self.target.numerator, self.target.denominator
        assert V > 0 and C+F > 0
        want = (q*(C+F))**2//((2*p)**2*V)
        if want <= Y:
            raise ValueError("Increase the carrier length or reduce the ripple and spike energy")
        self.tune = isqrt((want-Y)//(self.W*self.blank))
        self.Y = self.y_mass()
        self.G = self.certify()

    def y_mass(self):
        return self.W*(self.P*sum(v*v for v in self.v)+self.A*sum(z*z for z in self.z)
                       +self.blank*(self.floor**2+self.tune**2))

    def profile(self, j):
        # Reversed lag blocks. a and b are the incoming and preceding amplitudes.
        W, U, A, B = self.W, self.U, self.A, self.B
        a = self.h[j+1:j+self.T+1][::-1]
        b = self.h[j:j+self.T][::-1]
        total = U*sum(a)+B*sum(b)
        diff = a[0]-b[-1]
        raw = U**2*sum(x*x for x in a)+B*sum(x*x for x in b)
        energy = W*raw-total**2
        slope = W*(a[0]**2-b[-1]**2)-2*total*diff
        base, gain, pos, neg, tail = 0, 0, 0, 0, 0
        for x, y, v, z in zip(a, b, self.v, self.z):
            base += (U*x+B*y)*v
            gain += (x-y)*v
            pos += (U*x-y)*z
            neg -= U*x*z
            tail += x*z
        return energy, (self.y_mass(), slope, A, W*base, W*gain, W*(base+neg),
                        W*pos, W*tail, diff, B)

    def certify(self):
        first = self.profile(0)
        def good(g):
            return test_guard(*first, g, self.target)
        hi = 1
        while not good(hi):
            if hi.bit_length() > 256:
                raise ValueError("No margin certificate found for these parameters")
            hi *= 2
        lo = 1
        while lo < hi:
            mid = (lo+hi)//2
            if good(mid):
                hi = mid
            else:
                lo = mid+1
        # A shift of one full period scales the raw moments by ratio and
        # ratio**2. The inequalities are homogeneous of degree two.
        assert good(lo)
        return lo

    def packed(self):
        text = []
        for j, a in enumerate(self.h):
            if j:
                text.append((1, self.U*a))
            if j == self.r:
                text.append((self.S+self.blank+self.spare, 0))
            text.extend([(self.A-1, 0), (self.B, a)])
        pattern = [(self.S, 0), (self.blank//2, self.floor+self.tune),
                   (self.blank//2, self.floor-self.tune), (self.S+self.spare, 0)]
        for v, z in reversed(list(zip(self.v, self.z))):
            if z:
                pattern.append((self.B, v))
                pattern.extend([(1, v-z), (1, v+z)]*self.m)
            else:
                pattern.append((self.P, v))
        x, y = merge(text), merge(pattern)
        assert sum(a for a, _, _ in x) == self.W+self.S-1
        assert sum(a for a, _, _ in y) == self.W
        return x, y

    def intervals(self):
        left = 0
        for j in range(self.r):
            for k in range(self.m):
                fail = j*self.P+2*k+1
                yield left, fail-1
                left = fail+1
        yield left, self.S-1

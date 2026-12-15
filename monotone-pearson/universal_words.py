"""Universal words in binary Pearson traces, using only integer arithmetic.

See UNIVERSAL.md. Bits are stored least significant first. Input b for the
dictionary is a nonnegative integer representing exactly N decisions.
"""
from fractions import Fraction as F
from math import isqrt


class Dictionary:
    """One implicit text for 2**N words, without storing their concatenation."""
    def __init__(self, N, B):
        if N < 1 or B < 1:
            raise ValueError("positive word length and repetition count required")
        self.N, self.B = N, B
        self.p = N << N
        self.W = (B+1)*2*self.p
        self.pieces = 4*B+2
        self.energy = 2*B
        self.rho = F(B, self.pieces)  # exact value at the attained margin, theta=0

    def bit(self, i):
        if not 0 <= i < self.W+self.N-1:
            raise IndexError(i)
        i %= self.W
        if i >= 2*self.B*self.p:
            return int(i >= (2*self.B+1)*self.p)
        lane, j = divmod(i, self.p)
        b, a = divmod(j, self.N)
        return ((b >> a) & 1) ^ (lane & 1)

    def pulses(self, b):
        if not 0 <= b < 1 << self.N:
            raise ValueError("word does not fit")
        return [(j*self.p + b*self.N, (-1)**j) for j in range(2*self.B)]

    def product(self, b, i):
        if not 0 <= i < self.N:
            raise IndexError(i)
        return sum(a*self.bit(q+i) for q, a in self.pulses(b))


def parameters(j, h, L):
    if j < 0 or h < 2 or L < 1:
        raise ValueError("require j >= 0, h >= 2, L >= 1")
    E = 2 << j
    D = 2*(L+h)
    N = E+D
    P = E*(N+D)
    R = isqrt(h*P-1)+1
    T = (192*R**2 + L-1)//L
    return dict(j=j, h=h, L=L, E=E, D=D, N=N, M=N+2*h, P=P, R=R, T=T)


def upper(j, h, L, k=None):
    """At theta=0, one explicit word of length M cannot exceed this ratio.
    None uses the limiting k value. All lengths and text complexities allowed.
    """
    a = parameters(j, h, L)
    if k is not None and k <= 0:
        raise ValueError("positive piece budget required")
    P, E, T = a['P'], a['E'], a['T']
    return F(h*h, 4*(h-1)**2*E*E)*(P+2*T+(F(P,k) if k else 0))


def sample_size(j):
    """An integer choice of the filter parameters, with O(2**(-j/3)) slack."""
    if j < 0:
        raise ValueError("nonnegative j required")
    # Balance 2/h, 4L/E and 384h/L. Use the integer cube root.
    E = 2 << j
    h = 1
    while (2*h)**3 * 384 <= E:
        h *= 2
    step = h
    while step > 0:
        if (h+step)**3 * 384 <= E:
            h += step
        step //= 2
    h = max(2,h)
    L = max(1,isqrt(96*h*E))
    return parameters(j,h,L)


def spaced(j, D):
    a, b = [1], [1]
    for _ in range(j):
        a, b = a+b, a+[-t for t in b]
    return a+[0]*D+b


def hard_filter(j, h, L):
    """O(M) arithmetic and space. For very large M use parameters only."""
    p = parameters(j,h,L)
    w = [0]*h + spaced(j,p['D']) + [0]*h
    def box(seq):
        out, v = [], 0
        for i, y in enumerate(seq):
            v += y
            if i >= h:
                v -= seq[i-h]
            out.append(v)
        return out
    low = box(box(w+[0]*(h-1)))
    return [h*h*y-low[i+h-1] for i,y in enumerate(w)]


def hard_word(j, h, L):
    return ''.join('1' if v >= 0 else '0' for v in hard_filter(j,h,L))

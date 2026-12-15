"""Exact binary construction for a prescribed finite trace. See TRACES.md."""

from collections import deque
from dataclasses import dataclass


def modulus(samples, h):
    """Maximum absolute change at distance at most h, in linear time."""
    lo, hi = deque(), deque()
    best = 0
    for i, x in enumerate(samples):
        while lo and lo[0] < i - h:
            lo.popleft()
        while hi and hi[0] < i - h:
            hi.popleft()
        while lo and samples[lo[-1]] >= x:
            lo.pop()
        while hi and samples[hi[-1]] <= x:
            hi.pop()
        lo.append(i)
        hi.append(i)
        best = max(best, samples[hi[0]] - samples[lo[0]])
    return best


@dataclass(frozen=True)
class Lane:
    h: int
    a: int
    copies: int
    bits: bytes


@dataclass(frozen=True)
class Trace:
    n: int                    # last start
    offset: int               # removed constant
    scale: int                # raw dot = scale * (requested sample - offset)
    variation: tuple
    budget: int               # R in the proof
    channels: tuple

    @property
    def width(self):
        return 2 * sum(row.copies * (row.h + self.n) for row in self.channels)

    @property
    def pieces(self):
        return 4 * sum(row.copies for row in self.channels)

    @property
    def energy(self):
        return 2 * sum(row.copies * row.h * row.a**2 for row in self.channels)

    def materialize(self):
        """Return text as 0/1 bytes and template as (length, value) pairs."""
        text = bytearray()
        runs = []
        for row in self.channels:
            pair = row.bits + bytes(1 - v for v in row.bits)
            text.extend(pair * row.copies)
            runs.extend([(row.h, row.a), (self.n, 0),
                         (row.h, -row.a), (self.n, 0)] * row.copies)
        text.extend(text[:self.n])
        return bytes(text), runs


def _columns(values, bound, digits):
    # The same fixed weights span every integer in [-bound,bound].
    rem = [v + bound for v in values]
    s = 2 * bound
    for _ in range(digits):
        t = s - s // 2
        if not t:
            break
        bits = bytes(v >= t for v in rem)
        rem = [v - b * t for v, b in zip(rem, bits)]
        yield t, bits
        s //= 2
    assert not s and not any(rem)


def synthesize(samples):
    """Construct integer inputs for any nonconstant finite integer list.

    The correlation at i is 2*scale*(samples[i]-offset)/sqrt(width*energy).
    No square roots or approximations enter the construction.
    """
    samples = tuple(samples)
    if any(type(v) is not int for v in samples):
        raise TypeError("Expected integer samples")
    if not samples or min(samples) == max(samples):
        raise ValueError("Expected a nonconstant finite trace")
    n = len(samples) - 1
    J = ((n - 1).bit_length() + 1) // 2
    H = 4**J
    spread = max(samples) - min(samples)
    D = (8 * spread).bit_length()
    R = 1 << (((J + 1) * D - 1).bit_length())
    base = samples[0]

    def f(i):
        return samples[min(n, max(0, i))] - base

    variation = tuple(modulus(samples, 4**j) for j in range(J + 1))
    parts = []
    for j, omega in enumerate(variation):
        h = 4**j
        t = (h - 1) // 3
        field = range(-t, n + h - t)
        if j < J:
            values = [3*f(i) - f(i-h) - f(i+h) - f(i+2*h) for i in field]
            gain, bound = H // (4*h), 4*omega
        else:
            values = [f(i) for i in field]
            gain, bound = 1, omega
        assert all(-bound <= v <= bound for v in values)
        for a, bits in _columns(values, bound, D):
            parts.append((1 << j, gain*a, bits))

    U = sum(r*a for r, a, _ in parts)
    rows = []
    for r, a, bits in parts:
        m = 1
        while m*U < R*r*a:
            m *= 2
        rows.append(Lane(r*r, a*(R//m), m, bits))
    return Trace(n, base, 2*R*H, variation, R, tuple(rows))

def _short_columns(values):
    bound = max(map(abs, values))
    if not bound:
        return
    digits = (2*bound).bit_length()
    levels = sorted(set(values))
    if len(levels)+1 >= digits:
        yield from _columns(values, bound, digits)
    else:
        last = -bound
        for level in levels:
            if level > last:
                yield level - last, bytes(v >= level for v in values)
                last = level
        if last < bound:
            yield bound - last, bytes(len(values))


def compact_trace(samples):
    """Bound the number of template pieces independently of the trace length.

    A coarse rounding residual is disaggregated into four adjacent shorter
    boxes. The final, unit-width layer has no rounding error.
    """
    p = tuple(samples)
    if any(type(v) is not int for v in p):
        raise TypeError("Expected integer samples")
    if not p or min(p) == max(p):
        raise ValueError("Expected a nonconstant finite trace")
    n, spread = len(p)-1, max(p)-min(p)
    variation = tuple(modulus(p, 4**j) for j in range(((n-1).bit_length()+1)//2+1))
    J = 0
    while 4**J < n and (1 << J)*variation[0] < 4*spread:
        J += 1
    H = 4**J
    parts = []

    def f(i):
        return p[min(n, max(0, i))]-p[0]

    error = None
    for j in range(J, -1, -1):
        h, t = 4**j, (4**j-1)//3
        if j == J:
            vals = [f(i-t) for i in range(n+h)]
            gain = 2
            error = [0]*(n+h)
        else:
            u = H//(4*h)
            delta = u*variation[j]
            vals, rem = [], []
            for i in range(n+h):
                z = i-t
                raw = 2*u*(3*f(z)-f(z-h)-f(z+h)-f(z+2*h))
                raw += error[i]+error[i+h]+error[i+2*h]+error[i+3*h]
                assert abs(raw) <= 10*delta
                if j:
                    val = (2*raw+delta)//(2*delta)
                    rem.append(raw-delta*val)
                    assert abs(val) <= 10 and 2*abs(rem[-1]) <= delta
                else:
                    val = raw
                vals.append(val)
            error, gain = rem, (delta if j else 1)
        for a, bits in _short_columns(vals):
            parts.append((1 << j, gain*a, bits))

    R = 1 << (len(parts)-1).bit_length()
    U = sum(r*a for r, a, _ in parts)
    rows = []
    for r, a, bits in parts:
        m = 1
        while m*U < R*r*a:
            m *= 2
        rows.append(Lane(r*r, a*(R//m), m, bits))
    return Trace(n, p[0], 4*H*R, variation, R, tuple(rows))

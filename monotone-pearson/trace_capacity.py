"""Sharp constant-piece construction for equal-count binary windows."""

def encode_steps(p):
    """Return binary text and constant template runs. The score is affine in p."""
    p = tuple(p)
    if not p or any(type(v) is not int for v in p) or min(p) == max(p):
        raise ValueError("Expected a nonconstant integer sequence")
    A, n = max(p)-min(p), len(p)-1
    # Start with unsigned weights of total 2A. Flipping the digits
    # of one representation of A produces signed weights of total zero.
    q = [A] + [p[i+1]-p[i]+A for i in range(n)]
    s, cols, jumps = 2*A, [], []
    while s:
        t = s-s//2
        bits = [a >= t for a in q]
        q = [a-t*b for a, b in zip(q, bits)]
        cols.append(bytes(b ^ bits[0] for b in bits[1:]))
        jumps.append(-t if bits[0] else t)
        s //= 2
    assert not any(q) and sum(jumps) == 0
    y, runs = 0, []
    for d in jumps:
        y -= d
        runs.append((n, y))
    return b''.join(cols + [cols[0]]), runs


def impulse(p):
    """One one per window, AP template pieces of length at most two."""
    if not p or min(p) == max(p):
        raise ValueError("Expected a nonconstant trace")
    return bytes(len(p)-1) + bytes([1]) + bytes(len(p)-1), list(reversed(p))

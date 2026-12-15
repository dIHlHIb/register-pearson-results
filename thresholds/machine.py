"""Optimal deterministic one-pass programs for one unconstrained weight.
Python 3.9+. A gate maps (current state, bit) to a state at the next layer.
Only reachable rows are emitted. The initial state is 0.
"""
import argparse
import json
from math import isqrt


def min_width(i, j):
    if min(i, j) < 0:
        raise ValueError("Both thresholds must be nonnegative")
    A, B = sorted((i+2, j+2))
    d = B-A
    r = (isqrt(d*d+4*B)-d)//2
    return A+1-r


def measure(i, j, gates, decoder):
    """Propagate the minimum and maximum actual weights on all input paths."""
    if len(gates) != i+j+2:
        raise ValueError("Bad length")
    states = {0: (0, 0)}
    profile = [1]
    for t, gate in enumerate(gates, 1):
        if set(states) != set(range(len(gate))):
            raise ValueError("Unused or missing gate rows")
        new = {}
        for q, (lo, hi) in states.items():
            for bit in (0, 1):
                r = gate[q][bit]
                x, y = new.get(r, (t, 0))
                new[r] = min(x, lo+bit), max(y, hi+bit)
        states = new
        profile.append(len(states))
    if set(states) != set(range(len(decoder))):
        raise ValueError("Bad output alphabet")
    for q, (lo, hi) in states.items():
        if (lo <= i and decoder[q] != 0) or (hi >= i+2 and decoder[q] != 1):
            raise ValueError("Incorrect decoder")
    return profile


def synthesize(i, j, cap=None):
    minimum = min_width(i, j)
    if cap is None:
        cap = minimum
    if cap < minimum:
        raise ValueError("Infeasible width cap")
    reverse = i > j
    A, B = sorted((i+2, j+2))
    w = min(A, cap)
    a, b = A-w, B-w
    seed = a*b+a+1

    def layer(t):
        L, H = max(0, t-B), min(t, A)
        # Union of integer intervals of edges. Intersect with [L,H).
        edges = set()
        if t >= seed:
            edges.update(range(L, min(H, t-seed+1)))
        for k in range(1, min(a, t-w)+1):
            start = w-seed+k*(b+2)
            stop = k*(b+1)+t-seed+1
            edges.update(range(max(L, start), min(H, stop)))
        # Keep every vertex except a right endpoint of a maximal run.
        vertices = [x for x in range(L, H+1) if x-1 not in edges or x in edges]
        ids = {x: q for q, x in enumerate(vertices)}

        def route(x):
            x = min(H, max(L, x))
            return ids[x if x in ids else x-1]
        return vertices, route

    gates = []
    prev = [0]
    for t in range(1, i+j+3):
        vertices, route = layer(t)
        gates.append([[route(x+int(reverse)), route(x+int(not reverse))] for x in prev])
        prev = vertices
    decoder = [int((x > A-2) != reverse) for x in prev]
    profile = measure(i, j, gates, decoder)
    if max(profile) > cap or sum(profile) != A*B+a:
        raise AssertionError("Wrong cost")
    return dict(i=i, j=j, length=i+j+2, cap=cap, minimum_width=minimum,
                width=max(profile), size=sum(profile), layer_sizes=profile,
                gates=gates, decoder=decoder)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('i', type=int)
    parser.add_argument('j', type=int)
    parser.add_argument('--cap', type=int)
    args = parser.parse_args()
    print(json.dumps(synthesize(args.i, args.j, args.cap), indent=2))

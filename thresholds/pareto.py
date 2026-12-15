"""Exact total-size minimization under a width cap for delayed threshold queries.

The search goes from the final layer to the start. Its edge weights measure
excess over the unconstrained area formula. Only standard Python is needed.
"""
import argparse
import heapq
import json
from itertools import combinations

from family import verify


def height(n, queries):
    h = [0]*(n+1)
    for i, j in queries:
        if min(i, j) < 0 or i+j >= n:
            raise ValueError("Require 0 <= i,j and i+j < n")
        h[i] = max(h[i], j+1)
    for k in range(n, 0, -1):
        h[k-1] = max(h[k-1], h[k])
    return tuple(h)


def merges(h, width):
    """Yield coarsenings by choosing the starts of surviving runs."""
    t = len(h)-1
    rest = [k for k in range(1, t+1) if h[k-1] != h[k]]
    for keep in range(min(width-1, len(rest)), -1, -1):
        for cuts in combinations(rest, keep):
            starts = (0,)+cuts
            ends = cuts+(t+1,)
            if any(h[a]+b-1 > t for a, b in zip(starts, ends)):
                continue
            f = tuple(h[a] for a, b in zip(starts, ends) for _ in range(a, b))
            yield f, starts


def solve(n, queries, width):
    if n < 0 or width < 1:
        raise ValueError("Length must be nonnegative and width must be positive")
    queries = list(queries)
    target = height(n, queries)
    dist = {target: 0}
    parent = {}
    queue = [(0, target)]
    while queue:
        excess, h = heapq.heappop(queue)
        if dist[h] != excess:
            continue
        if h == (0,):
            break
        base = sum(h)
        for f, starts in merges(h, width):
            prev = tuple(max(x-1, y) for x, y in zip(f, f[1:]))
            weight = excess+sum(f)-base
            if prev in dist and dist[prev] <= weight:
                continue
            dist[prev] = weight
            parent[prev] = h, starts
            heapq.heappush(queue, (weight, prev))
    else:
        return None

    h = (0,)
    gates, old, profile = [], (0,), [1]
    while h != target:
        h, starts = parent[h]
        ranks = []
        for q, k in enumerate(starts):
            end = starts[q+1] if q+1 < len(starts) else len(h)
            ranks.extend([q]*(end-k))
        gates.append([[ranks[k], ranks[k+1]] for k in old])
        old = starts
        profile.append(len(old))
    decoders = [[int(k > i) for k in old] for i, _ in queries]
    result = dict(n=n, queries=queries, cap=width, size=sum(profile),
                  profile=profile, gates=gates, decoders=decoders, excess=excess)
    if max(profile) > width or sum(profile) != n+1+sum(target)+excess:
        raise AssertionError("Path cost mismatch")
    verify(result)
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('width', type=int)
    parser.add_argument('queries', nargs='*', help='i,j pairs')
    args = parser.parse_args()
    m = solve(args.n, [tuple(map(int, pair.split(','))) for pair in args.queries],
              args.width)
    print(json.dumps(m if m is not None else {"feasible": False}, indent=2))

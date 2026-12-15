"""Minimum total size for any delayed family of two-tail queries."""
import argparse
import json


def synthesize(n, queries):
    if n < 0 or any(min(i, j) < 0 or i+j >= n for i, j in queries):
        raise ValueError("Each query needs i,j >= 0 and i+j < n")
    h = [0]*(n+1)
    for i, j in queries:
        h[i] = max(h[i], j+1)
    for k in range(n, 0, -1):
        h[k-1] = max(h[k-1], h[k])
    area = sum(h)
    levels = [h]
    while len(h) > 1:
        h = [max(x-1, y) for x, y in zip(h, h[1:])]
        levels.append(h)
    gates = []
    labels = [0]
    profile = [1]
    for h in levels[-2::-1]:
        states, ids = [], []
        for k, v in enumerate(h):
            if not k or v < h[k-1]:
                states.append(k)
            ids.append(len(states)-1)
        gates.append([[ids[k], ids[k+1]] for k in labels])
        labels = states
        profile.append(len(labels))
    # The label bounds the number of ones from below.
    decode = [[int(k > i) for k in labels] for i, j in queries]
    if sum(profile) != n+1+area:
        raise AssertionError("Unexpected size")
    return dict(n=n, queries=queries, gates=gates, decoders=decode, area=area,
                profile=profile, size=sum(profile), peak_at_min_size=max(profile))


def verify(m):
    states = {0: (0, 0)}
    sizes = [1]
    for gate in m['gates']:
        nxt = {}
        if set(states) != set(range(len(gate))):
            raise AssertionError("State mismatch")
        for q, (x, y) in states.items():
            for bit in (0, 1):
                r = gate[q][bit]
                a, b = nxt.get(r, (m['n'], m['n']))
                nxt[r] = min(a, x+bit), min(b, y+1-bit)
        states = nxt
        sizes.append(len(states))
    if sizes != m['profile'] or sum(sizes) != m['size']:
        raise AssertionError("Wrong profile")
    for (i, j), out in zip(m['queries'], m['decoders']):
        for q, (x, y) in states.items():
            if (x <= i and out[q] != 0) or (y <= j and out[q] != 1):
                raise AssertionError("Invalid decoder")


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('n', type=int)
    p.add_argument('queries', nargs='*', help='i,j pairs')
    args = p.parse_args()
    m = synthesize(args.n, [tuple(map(int, pair.split(','))) for pair in args.queries])
    verify(m)
    print(json.dumps(m, indent=2))

"""Independent interval dynamic program and construction tests."""
from itertools import product
import json
from machine import min_width, synthesize


def successors(current, i, n, t, cap):
    # Generate intervals on BOTH outgoing edges. Remove contained intervals.
    child = sorted({(x+bit, y+bit) for x, y in current for bit in (0, 1)},
                   key=lambda p: (p[0], -p[1]))
    frontier = []
    for x, y in child:
        if not frontier or frontier[-1][1] < y:
            frontier.append((x, y))

    def partitions(k, out):
        if k == len(frontier):
            yield out
            return
        if len(out) == cap:
            return
        x = frontier[k][0]
        for end in range(k, len(frontier)):
            y = frontier[end][1]
            # Is there a common suffix forcing opposite answers?
            if max(0, i+2-y) <= min(n-t, i-x):
                break
            yield from partitions(end+1, out+((x, y),))
    yield from partitions(0, ())


def optimum(i, j, cap):
    # No use of the width formula, the area bound or the stripe construction.
    n = i+j+2
    bank = {((0, 0),): 1}
    for t in range(1, n+1):
        nxt = {}
        for current, cost in bank.items():
            for out in successors(current, i, n, t, cap):
                val = cost+len(out)
                if out not in nxt or val < nxt[out]:
                    nxt[out] = val
        bank = nxt
        if not bank:
            return None
    return min(bank.values())


def all_words(m):
    i, n = m["i"], m["length"]
    ties = [0, 0]
    for bits in product((0, 1), repeat=n):
        q = 0
        for gate, bit in zip(m["gates"], bits):
            q = gate[q][bit]
        out = m["decoder"][q]
        if sum(bits) == i+1:
            ties[out] += 1
        elif out != int(sum(bits) > i+1):
            raise AssertionError((i, n, bits))
    return ties


def checks():
    dp = inputs = programs = 0
    for n in range(2, 12):
        for i in range(n-1):
            j = n-2-i
            for cap in range(1, min(i, j)+4):
                actual = optimum(i, j, cap)
                want = None if cap < min_width(i, j) else (i+2)*(j+2)+max(0, min(i, j)+2-cap)
                if actual != want:
                    raise AssertionError((i, j, cap, actual, want))
                dp += 1
                if actual is not None:
                    m = synthesize(i, j, cap)
                    all_words(m)
                    inputs += 2**n
    sample = {}
    for cap in (6, 7, 8):
        best = optimum(6, 6, cap)
        dp += 1
        if best != {6: None, 7: 65, 8: 64}[cap]:
            raise AssertionError((cap, best))
        item = {"best": best}
        if best is not None:
            m = synthesize(6, 6, cap)
            item.update(profile=m["layer_sizes"], ties=all_words(m))
            inputs += 2**14
        sample[str(cap)] = item
    for i in range(25):
        for j in range(25):
            for w in range(min_width(i, j), min(i, j)+4):
                synthesize(i, j, w)
                programs += 1
    return dict(independent_dp=dp, exhaustive_inputs=inputs, grid_programs=programs, n14=sample)


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True, indent=2))

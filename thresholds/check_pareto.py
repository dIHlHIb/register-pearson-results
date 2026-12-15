"""Compare the backward optimizer with forward interval partitions."""
import json
from families_check import hulls, successors, optimum
from pareto import solve


def compare_all(limit=6):
    total = ok = 0
    for cap in range(1, limit+2):
        bank = {((0, 0),): 1}
        for t in range(limit+1):
            if t:
                nxt = {}
                for state, v in bank.items():
                    for out in successors(state, -1, t, t, cap, 0):
                        z = v+len(out)
                        if out not in nxt or z < nxt[out]:
                            nxt[out] = z
                bank = nxt
            if cap > t+1:
                continue
            for h in hulls(t):
                queries = [(k, y-1) for k, y in enumerate(h) if y]
                want = min((v for s, v in bank.items()
                            if all(t-hi >= h[lo] for lo, hi in s)), default=None)
                m = solve(t, queries, cap)
                if (m and m["size"]) != want:
                    raise AssertionError((h, cap, m, want))
                total += 1
                ok += m is not None
    return total, ok


def compare_rectangles(limit=11):
    count = 0
    for n in range(1, limit+1):
        for i in range((n-1)//2+1):
            for j in range(i, n-i):
                for w in range(1, i+3):
                    want = optimum(i, j, w, n-i-j-1)
                    m = solve(n, [(i, j)], w)
                    if (m and m["size"]) != want:
                        raise AssertionError((n, i, j, w, m, want))
                    count += 1
    return count


def example_costs(n, pairs, top=8):
    # Forward search for the two multi-query examples in the paper.
    # At each step prune only if some common suffix forces distinct outputs.
    bank = {((0, 0),): {1: 1}}
    for t in range(1, n+1):
        nxt = {}
        for prev, scores in bank.items():
            for out in successors(prev, -1, n, t, top, 0):
                if any(max(0, n-j-hi) <= min(n-t, i-lo)
                       for lo, hi in out for i, j in pairs):
                    continue
                d = nxt.setdefault(out, {})
                for peak, cost in scores.items():
                    p = max(peak, len(out))
                    z = cost+len(out)
                    if p not in d or z < d[p]:
                        d[p] = z
        bank = nxt
    return [min((c for costs in bank.values() for p, c in costs.items()
                 if p <= cap), default=None) for cap in range(1, top+1)]


if __name__ == '__main__':
    cases, ok = compare_all()
    rectangles = compare_rectangles()
    results = dict(caps_by_hull=cases, feasible=ok, infeasible=cases-ok,
                   rectangle_cases=rectangles)
    examples = []
    for length, pairs in [(8, [(1, 4), (4, 1)]), (14, [(6, 6)]),
                          (10, [(2, 6), (4, 3), (7, 1)])]:
        costs = []
        for w in range(1, 9):
            model = solve(length, pairs, w)
            costs.append(model and model["size"])
        if len(pairs) > 1 and example_costs(length, pairs) != costs:
            raise AssertionError((length, pairs, costs))
        examples.append(dict(length=length, queries=pairs, sizes=costs))
    results["examples"] = examples
    print(json.dumps(results, sort_keys=True, indent=2))

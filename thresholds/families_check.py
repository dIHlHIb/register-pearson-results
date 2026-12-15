"""Checks for arbitrary families, arbitrary gaps and the narrow tradeoff."""
import json
from family import synthesize, verify
import json



def successors(current, i, n, t, cap, g):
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
            if max(0, i+g+1-y) <= min(n-t, i-x):
                break
            yield from partitions(end+1, out+((x, y),))
    yield from partitions(0, ())


def optimum(i, j, cap, g):
    # No use of the width formula, the area bound or the stripe construction.
    n = i+j+1+g
    bank = {((0, 0),): 1}
    for t in range(1, n+1):
        nxt = {}
        for current, cost in bank.items():
            for out in successors(current, i, n, t, cap, g):
                val = cost+len(out)
                if out not in nxt or val < nxt[out]:
                    nxt[out] = val
        bank = nxt
        if not bank:
            return None
    return min(bank.values())




def hulls(n, k=0, ceiling=None):
    if k == n:
        yield (0,)
        return
    for h in range(min(n-k, n if ceiling is None else ceiling)+1):
        for tail in hulls(n, k+1, h):
            yield (h,)+tail


def check_families(limit):
    # Enumerate final interval frontiers for ALL programs. No promise pruning.
    # Keep the minimum size and all layer profiles attaining it per frontier.
    bank = {((0, 0),): (1, {(1,)})}
    checked = 0
    for n in range(limit+1):
        if n:
            new = {}
            for current, (cost, profiles) in bank.items():
                for out in successors(current, -1, n, n, n+1, 0):
                    c = cost+len(out)
                    if out not in new or c < new[out][0]:
                        new[out] = c, set()
                    if c == new[out][0]:
                        new[out][1].update(z+(len(out),) for z in profiles)
            bank = new
        for H in hulls(n):
            queries = [(k, h-1) for k, h in enumerate(H) if h]
            m = synthesize(n, queries)
            verify(m)
            eligible = [(c, ps) for out, (c, ps) in bank.items()
                        if all(n-hi >= H[lo] for lo, hi in out)]
            best = min(c for c, _ in eligible)
            profiles = {v for c, ps in eligible if c == best for v in ps}
            if best != m['size'] or profiles != {tuple(m['profile'])}:
                raise AssertionError((n, H, best, profiles))
            checked += 1
    return checked


def compare(nmax):
    cases = feasible = narrow = 0
    for n in range(2, nmax+1):
        for g in range(1, n):
            for i in range((n-g-1)//2+1):
                j = n-g-1-i
                for w in range(2, i+3):
                    r = optimum(i, j, w, g)
                    cases += 1
                    opt = n+1+(i+1)*(j+1)
                    if (r == opt) != (w >= i+2):
                        raise AssertionError((i, j, w, g, r))
                    if w == 3 and i > 0:
                        narrow += 1
                        want = n+3+2*i*j if n >= i*j+2 else None
                        if r != want:
                            raise AssertionError((i, j, g, r))
                    if r is not None:
                        feasible += 1
                        if r < opt:
                            raise AssertionError((i, j, w, g, r))
    return dict(cap_cases=cases, feasible=feasible, width_three=narrow)


if __name__ == '__main__':
    counts = compare(11)
    counts['family_hulls'] = check_families(6)
    print(json.dumps(counts, sort_keys=True, indent=2))

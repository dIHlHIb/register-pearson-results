"""Exact minimax lookup error and an input collision for fixed 10+1 encoders."""
from argparse import ArgumentParser
from itertools import product
import json
from pathlib import Path

FOUR = (0, 50, 204, 255)
TEN = FOUR + (51, 101, 102, 152, 153, 203)


def baseline():
    flag = [[(i//51) % 3, int(i >= 153)] for i in range(256)]
    full = [[i//51, 0] for i in range(256)]
    return [flag, full] + [[[min(i//51, 4), 0] for i in range(256)] for _ in range(254)]


def validate(rows):
    if type(rows) is not list or len(rows) != 256:
        raise ValueError("Expected 256 rows")
    for row in rows:
        if type(row) is not list or len(row) != 256:
            raise ValueError("Expected 256 cells per row")
        for cell in row:
            if (type(cell) is not list or len(cell) != 2 or
                    type(cell[0]) is not int or type(cell[1]) is not int or cell[1] not in (0, 1)):
                raise ValueError("Expected a pair [integer, 0 or 1]")


def cell_test(rows):
    """A sufficient test. Failure leaves the precise optimum undecided."""
    validate(rows)

    def matches(row, positions):
        z, b = row[0]
        return all((row[i][0]-z) % 1024 == min(i//51, 4) and row[i][1] == b
                   for i in positions)
    four = sum(matches(r, FOUR) for r in rows)
    ten = sum(matches(r, TEN) for r in rows)
    return dict(four=four, ten=ten, forces_at_least_6527=four >= 128 and ten >= 1)


def residue_test(rows):
    """A low-bit lower bound valid for every decoder and every table."""
    validate(rows)

    def spans(row, flag):
        start = {}
        longest = 0
        for i, (z,b) in enumerate(row):
            label = (z % 8, b if flag else 0)
            longest = max(longest, i-start.setdefault(label, i))
        return longest

    def price(gap):
        if gap < 52:
            return 0
        if gap == 52:
            return 1
        if gap < 64:
            return 2
        return min(10, gap-61)

    limits = {}
    for w, cap in ((3,10), (5,1), (6,5), (7,10)):
        gaps = [spans(row,w == 3) for row in rows]
        credit = sum(min(cap,price(g)) for g in gaps)
        limits[str(w)] = dict(credit=credit, at_least_52=sum(g>=52 for g in gaps),
                              at_least_71=sum(g>=71 for g in gaps),
                              lower=(13066+credit-10*w+1)//2)
    return dict(residue_lower=max(v["lower"] for v in limits.values()), weights=limits)


def read(rows, xs):
    z = b = 0
    for row, x in zip(rows, xs, strict=True):
        w, c = row[x]
        z = (z+w) % 1024
        b ^= c
    return b*1024+z


def evaluate(rows, table=False):
    # Packed state b*1024+z. The flag must be XORed separately.
    lo, hi = [65536]*2048, [-1]*2048
    lo[0] = hi[0] = 0
    stages = []
    for row in rows:
        edges = {}
        for x, (z, b) in enumerate(row):
            key = z % 1024, b*1024
            edges[key] = edges.get(key, (x, x))[0], x
        low, high = [65536]*2048, [-1]*2048
        a, c = bytearray(2048), bytearray(2048)
        for old, right in enumerate(hi):
            if right < 0:
                continue
            left, tag = lo[old], old & 1024
            for (offset, bit), (i, j) in edges.items():
                new = ((old+offset) & 1023) | (tag ^ bit)
                if left+i < low[new]:
                    low[new], a[new] = left+i, i
                if right+j > high[new]:
                    high[new], c[new] = right+j, j
        stages.append((a, c))
        lo, hi = low, high
    state = max(range(2048), key=lambda j: hi[j]-lo[j])

    def trace(side):
        out = []
        u = state
        for row, stage in zip(reversed(rows), reversed(stages), strict=True):
            x = stage[side][u]
            out.append(x)
            z, b = row[x]
            u = ((u-z) & 1023) | ((u & 1024) ^ (b*1024))
        out.reverse()
        if u != 0 or read(rows, out) != state:
            raise ArithmeticError("Collision reconstruction failed")
        return out
    x, y = trace(0), trace(1)
    if sum(x) != lo[state] or sum(y) != hi[state]:
        raise ArithmeticError("Endpoint sums disagree")
    gap = sum(y)-sum(x)
    result = dict(error=(gap+1)//2, reachable=sum(v >= 0 for v in hi),
                  gap=gap, message=[state % 1024, state//1024],
                  totals=[sum(x), sum(y)], low_input=x, high_input=y)
    if table:
        result["decoder"] = [(a+b)//2 if b >= 0 else None for a,b in zip(lo, hi)]
    return result


def check():
    tiny = [[[i*i-5*k, (k+i//2) % 2] for i in range(5)] for k in range(5)]
    observed = {}
    for xs in product(range(5), repeat=5):
        observed.setdefault(read(tiny, xs), []).append(sum(xs))
    test = evaluate(tiny, True)
    assert test["reachable"] == len(observed)
    assert test["gap"] == max(max(v)-min(v) for v in observed.values())
    assert max(abs(test["decoder"][k]-v) for k, vs in observed.items()
               for v in vs) == test["error"]
    rows = baseline()
    evidence = cell_test(rows)
    out = evaluate(rows)
    assert evidence["four"] == evidence["ten"] == 254
    assert out["error"] == 6527 and out["gap"] == 13054
    trials = {"reference": (evidence, out)}
    # Leave exactly 518 canonical positions. Add a different translation
    # to every row and change every other relative entry.
    for k, row in enumerate(rows):
        keep = TEN if k == 255 else FOUR if k >= 128 else ()
        for i, (z, b) in enumerate(row):
            row[i] = [z-2049*k, b ^ (k % 2) ^ int(i not in keep)]
        if k < 128:
            row[50][0] += 1
    evidence = cell_test(rows)
    assert evidence == dict(four=128, ten=1, forces_at_least_6527=True)
    out = evaluate(rows)
    assert out["error"] >= 6527
    trials["sparse"] = evidence, out
    for name, (test, result) in trials.items():
        cert = residue_test(baseline() if name == "reference" else rows)
        assert cert["residue_lower"] <= result["error"]
        test.update(cert)
    rows[-1][51][1] ^= 1
    assert not cell_test(rows)["forces_at_least_6527"]
    # Prescribe exact cell diameters on the low-bit projection.
    for span, price in ((51,0),(52,1),(53,2),(63,2),(64,3),(66,5),(70,9),(71,10)):
        sample = [[0 if i <= span else 1+(i-span-1)//51, 0] for i in range(256)]
        test = residue_test([sample]*256)
        assert test["weights"]["3"]["credit"] == price*256
        assert test["weights"]["6"]["credit"] == min(price,5)*256
    return {k: {**e, **{p:v for p,v in t.items() if not p.endswith("_input")}}
            for k,(e,t) in trials.items()}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path, help="JSON array of 256 byte tables")
    parser.add_argument("--cells", action="store_true", help="Only run the sparse test")
    parser.add_argument("--table", action="store_true", help="Include the midpoint decoder")
    parser.add_argument("--example", action="store_true", help="Print the reference tables")
    parser.add_argument("--check", action="store_true", help="Run self-tests")
    args = parser.parse_args()
    if args.check:
        print(json.dumps(check(), indent=2))
    elif args.example:
        print(json.dumps(baseline()))
    else:
        rows = json.loads(args.file.read_text(encoding="utf-8")) if args.file else baseline()
        evidence = cell_test(rows)
        evidence.update(residue_test(rows))
        if not args.cells:
            evidence.update(evaluate(rows, args.table))
        print(json.dumps(evidence))

"""Independent finite tests for the exponent law, using integer arithmetic."""
from fractions import Fraction
from itertools import product, combinations_with_replacement
from math import prod, lcm
import json
from exponent import optimum, estimate


def check_slopes():
    scores = 0
    slopes = 0
    for n in range(1, 7):
        fractions = sorted({Fraction(a, b) for a in range(1, 2*n + 1)
                            for b in range(1, a + 1)})
        slopes += len(fractions)
        for a in fractions:
            # An optimal residual interval starts at an attained residual.
            # For each possible left edge independently find the least feasible
            # right edge. No monotonicity, endpoint condition or floor template.
            den, num = a.denominator, a.numerator
            costs = []
            for c in range(n+1):
                rows = [[x*den-j*num for j in range(c+1)] for x in range(n+1)]
                cuts = {v for row in rows for v in row if v <= 0}
                costs.append(min(max(min(v for v in row if v >= cut)
                                     for row in rows)-cut for cut in cuts))
            # Dynamic programming over all allocations, without convexity.
            dp = [0]
            for t in range(1, 8):
                dp = [min(dp[b-c] + costs[c]
                          for c in range(max(0,b-len(dp)+1), min(n,b)+1))
                      for b in range(t*n+1)]
                for b, val in enumerate(dp):
                    assert optimum(n,t,b).cost*den <= val
                    scores += 1
    return {"rational_slopes": slopes, "dp_comparisons": scores}


def check_families():
    count = 0
    for t in (96,97,128,256,512,1000):
        for k in range(t+1):
            assert optimum(255,t,8*t-k).cost == min(31*t,28*t+24*k)
            count += 1
    for s in range(4, 101):
        t = 3*s+1
        for k in range(t+1):
            assert optimum(s*(s+1)-1,t,s*t-k).cost == min(s*t,(s-1)*t+s*k)
            count += 1
    return count


def check_codes():
    count = 0
    for n in range(0, 10):
        for t in range(1,5):
            for e in range(1, t*n+3):
                q = optimum(n,t,e-1)
                worst = 0
                for row in product(range(n+1), repeat=t):
                    z = sum(q.encode(i,x) for i,x in enumerate(row))
                    assert z < e
                    worst = max(worst,abs(sum(row)-q.decode(z)))
                    count += 1
                assert worst == (q.cost+1)//2
    return count


def group_spread(n,t,factors):
    # All row tables after translating the symbol 0 to zero.
    points = list(product(*(range(m) for m in factors)))
    size = len(points)
    add = [[points.index(tuple((u+v)%m for u,v,m in zip(x,y,factors)))
            for y in points] for x in points]
    rows = [(0,)+p for p in product(range(size),repeat=n)]
    best = t*n
    tests = 0
    for enc in combinations_with_replacement(rows,t):
        tests += 1
        intervals = {0:(0,0)}
        for table in enc:
            nxt = {}
            for a,(lo,hi) in intervals.items():
                for x,b in enumerate(table):
                    y = add[a][b]
                    l,r = nxt.get(y,(1+t*n,-1))
                    nxt[y] = (min(l,lo+x),max(r,hi+x))
            intervals = nxt
        best = min(best,max(r-l for l,r in intervals.values()))
    e = lcm(*factors)
    scalar = optimum(n,t,e-1).cost
    assert best <= scalar
    return {"factors": factors, "exponent": e, "order": prod(factors), "n":n,
            "t":t, "actual":best, "scalar":scalar, "tables_up_to_row_order":tests}


def check_groups():
    tests = []
    for n,t in [(1,6),(2,3),(3,2)]:
        for factors in [(2,), (3,), (4,), (2,2), (5,), (6,)]:
            tests.append(group_spread(n,t,factors))
    for factors in [(2,2,2),(2,4),(3,3)]:
        tests.append(group_spread(1,6,factors))
    return tests


def check_lanes(groups):
    from lanes import evaluate, layout, fixed_width
    from math import isqrt
    tested = raw = allocations = exact = 0
    for r in groups:
        fs = r["factors"]
        n,t = r["n"],r["t"]
        opt = (r["actual"]+1)//2
        pair = estimate(n,t,r["order"],r["exponent"])
        assert pair["lower"] <= opt <= pair["upper"]
        if any(v & (v-1) for v in fs):
            continue
        model = layout(n,t,[v.bit_length()-1 for v in fs])
        assert model["lower"] <= opt <= model["upper"]
        if model["exact"]:
            exact += 1
            assert opt == model["upper"]
        tested += r["tables_up_to_row_order"]
    for w in ([], [0], [1], [2], [3], [1,1], [2,1], [1,0,2], [1,1,1]):
        for n in range(5):
            for t in range(4):
                plan = layout(n,t,w)
                for mode,upper in plan["all_upper_bounds"].items():
                    peak = 0
                    for xs in product(range(n+1), repeat=t):
                        lanes, val = evaluate(n,xs,w,mode)
                        assert len(lanes) == len(w)
                        assert all(0 <= a < (1 << b) for a,b in zip(lanes,w))
                        peak = max(peak, abs(sum(xs)-val))
                        raw += 1
                    assert peak == upper
                if n <= 2 or plan["slots"] <= t:
                    assert plan["exact"]
    for width in range(1,15):
        # All unordered partitions of the total width.
        def parts(n, cap):
            if not n:
                yield []
            for a in range(1, min(n,cap)+1):
                for tail in parts(n-a,a):
                    yield [a]+tail
        for w in parts(width,width):
            k = sum(2**b-1 for b in w)
            for n,t in ((1,17),(2,8),(3,k),(255,256),(255,k+1)):
                r = layout(n,t,w)
                assert r["order"]==2**width and r["exponent"]==2**w[0]
                ex = fixed_width(n,t,width,w[0])
                lo, hi = ex["packed"], ex["split"]
                assert hi["slots"] <= k <= lo["slots"]
                if ex["extrema_certified"]:
                    assert r["exact"] and lo["lower"] <= r["lower"] <= hi["lower"]
                if k<=t or n<=2:
                    assert r["exact"] and r["lower"]==max(0,(n*t-((n+1)//2)*k+1)//2)
                allocations += 1
    for a in range(1,49):
        for b in range(1,a+1):
            e,k = 1<<a,1<<b
            t=e+k-2
            left,right = (layout(255,t,w) for w in ([a,b],[a]+[1]*b))
            assert left["order"]==right["order"]==e*k
            assert left["exponent"]==right["exponent"]==e
            assert right["lower"]-left["upper"]==64*(k-1-b)
    assert layout(255,256,[10,1])["upper"] == 6527
    assert layout(255,256,[10,1])["lower"] == 6527
    split = estimate(255,256,2048,1024)
    assert split["upper"] == split["lower"] == 6527
    assert split["one_lane_upper"] == layout(255,256,[10,1])["all_upper_bounds"]["one_lane"] == 6552
    assert layout(255,256,[11])["lower"] == 3596
    for m in range(1793,2050):
        ref = (min(31*256,28*256+24*(2049-m))+1)//2
        val = estimate(255,256,m,m)
        assert val["lower"] == val["upper"] == ref
    for bad in [(6,2),(10,5),(12,3),(3,2),(0,0)]:
        try:
            estimate(255,10,*bad)
        except ValueError:
            continue
        raise AssertionError("invalid group parameters")
    m=10**26
    assert 12800000 < isqrt(1600*m)
    assert estimate(255,m,m,m)["lower"] == (127*m+128+1)//2
    assert estimate(254,m//8,m,m)["lower"] == 14*(m//8)-254*12800000*8
    assert estimate(255,m//8,m,m)["lower"] == 14*(m//8)+12
    return {"exhaustive_tables":tested, "exact_small_cases":exact,
            "raw_design_inputs":raw,"layout_cases":allocations,"paired_families":1176,
            "byte_examples":[layout(255,256,w) for w in
                ([8],[7,1],[4,4],[4,1,1,1,1],[1]*8,[6,5],[6,1,1,1,1,1],[10,1],[11])]}


def check_weighted():
    from lanes import row_price,weight_bound,layout,evaluate
    # Compare to the defining minimum and exhaust all multipliers for small N.
    cases = 0
    for n in range(1,58):
        for p in range(1,n+1):
            assert row_price(n,p)==min(n//(i+1)+p*i for i in range(n+1))
            cases += 1
    weights = 0
    for n in (1,3,7,15,22,31):
        for t,e in [(3,8),(11,32),(5,16),(23,32)]:
            for aux in (0,1,2,3):
                best = 0
                for w in range(1,13):
                    for p in range(1,n+1):
                        c = min([n//(i+1)+p*i for i in range(2*w)]+[2*w*p])
                        if aux==1:
                            c = max(c,min(n//max(i+1,2*(i+1-w))+p*i for i in range(n+1)))
                        best = max(best,(c*t-p*(e-1+w*aux)+1)//2)
                        weights += 1
                assert weight_bound(n,t,e,aux)[0]==best
    # Exhaustive small protocols (modulo origins, row order).
    extra = []
    for n,t,w in [(2,2,[2,1]),(2,3,[1,1]),(3,2,[1,1]),(2,2,[1,1,1])]:
        actual = group_spread(n,t,[1<<a for a in w])
        best = (actual["actual"]+1)//2
        q = layout(n,t,w)
        assert q["lower"]<=best<=q["upper"]
        extra.append(actual)
    pairs = thirds = 0
    for a in range(1,12):
        for b in range(1,a+1):
            p,q = (1<<a)-1,(1<<b)-1
            for n in (1,2,3,5,8,9,14,31,63,127,255,4095):
                val = layout(n,p,[b,a])
                assert val["lower"]==val["upper"]==(q*(n//4)+(p-q)*(n//2)+1)//2
                pairs += 1
    for a in range(1,18,2):
        t = ((1<<a)+1)//3
        for n in list(range(90))+[127,255,65535]:
            if n%12 not in (4,5,8):
                val = layout(n,t,[a,1])
                assert val["lower"]==val["upper"]==(t*(n//4)+1)//2
                thirds += 1
    def parts(n,cap):
        if not n:
            yield []
        for a in range(1,min(n,cap)+1):
            for tail in parts(n-a,a):
                yield [a]+tail
    exact,opened = [],[]
    for widths in parts(11,11):
        val = layout(255,256,widths)
        result = (widths,val["lower"],val["upper"])
        if val["exact"]:
            exact.append(result)
        else:
            opened.append(result)
        if widths[0] <= 9:
            assert val["lower"] >= 10792
    assert len(exact)==51 and len(opened)==5
    assert sorted(opened)==[([8,1,1,1],16171,16192),([8,2,1],16142,16160),
        ([8,3],16064,16096),([9,1,1],10825,10859),([9,2],10792,10858)]
    probes = 0
    for widths,lo,hi in opened+[([10,1],6527,6527)]:
        for ws in (widths,widths[::-1]):
            for m in range(256):
                xs = [(m+29*i+i*i)%256 for i in range(256)]
                lane,z = evaluate(255,xs,ws)
                assert all(0<=x<1<<b for x,b in zip(lane,ws)) and abs(z-sum(xs))<=hi
                probes += 1
    # Numerical witness for the two affine readout biases, all 256 inputs per row.
    residuals = []
    maxima = []
    for i in range(256):
        def table(x):
            if i==0:
                return (x//51)%3,int(x>=153)
            return min(x//51,5 if i==1 else 4),0
        residuals.append([x-51*table(x)[0]-153*table(x)[1] for x in range(256)])
        maxima.append(max(table(x)[0] for x in range(256)))
    assert sum(maxima)==1023
    assert sum(map(max,residuals))==13054 and sum(map(min,residuals))==0
    for xs in ([0]*256,[r.index(max(r)) for r in residuals]):
        assert abs(evaluate(255,xs,[10,1])[1]-sum(xs))==6527
    dyadic = 0
    for k in range(8,65):
        t = 1<<k
        for widths in ([k+2,1], [1,0,k+2], [0,k+2,0,1]):
            plan = layout(255,t,widths)
            d = 51*t//2-1
            assert plan["lower"] == plan["upper"] == d
            assert plan["dyadic"]["diameter"] == 2*d
            assert plan["all_upper_bounds"]["economical"] == d
            assert plan["all_upper_bounds"]["mixed"] == d
            if t<=4096:
                for x in ([0]*t,[49]+[51]*(t-1),[255]*t,[(i*47+50)%256 for i in range(t)]):
                    lane,z = evaluate(255,x,widths,"economical")
                    assert all(0<=a<1<<w for a,w in zip(lane,widths))
                    assert abs(z-sum(x))<=d
            dyadic += 1
        for n,u in ((254,t),(255,t-1),(255,t+1)):
            assert "dyadic" not in layout(n,u,[k+2,1])
    return {"dyadic_layouts":dyadic, "direct_minima":cases,"price_comparisons":weights,"pair_cases":pairs,
            "third_cases":thirds,"exact_layouts":exact,"open_layouts":opened,
            "test_vectors":probes,"exhaustive_groups":extra,"affine_entries":65536}


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    results = {"small_groups":check_groups(), "integer_codes":check_codes(),
               "closed_forms":check_families(), "independent":check_slopes(),
               "examples":[estimate(255,t,8*t,c*t)
                           for t in (256,10**8,10**12,10**20) for c in (8,4,1)]}
    results["lane_checks"] = check_lanes(results["small_groups"])
    results["weighted"] = check_weighted()
    print(json.dumps(results,indent=2,sort_keys=True))


if __name__ == "__main__":
    main()

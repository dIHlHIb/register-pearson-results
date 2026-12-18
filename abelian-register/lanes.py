"""Bounds and an exact-regime evaluator for sums in independent binary lanes."""
import argparse
from bisect import bisect_right
from itertools import accumulate
import json
from math import isqrt
from exponent import dyadic_byte, estimate, optimum


def row_price(n, p):
    """min_i floor(n/(i+1))+p*i. Discrete convexity before rounding."""
    q = max(1, isqrt(n//p))
    return min(n//q+p*(q-1), n//(q+1)+p*q)


def weight_bound(n,t,e,aux):
    """Certified integer prices only. No optimality claim for the chosen weights."""
    if not n or not t:
        return (0,0,0,0,"panel")
    best = (0,0,0,0,"panel")
    # Each function is a minimum of affine functions, hence concave.
    for form in (("panel","bit") if aux==1 else ("panel",)):
        for w in range(1,13):
            budget = e-1+w*aux
            def quote(p):
                cut = 2*w*p if form=="panel" else row_price(n//2,p)+w*p
                c = min(row_price(n,p),cut)
                return c*t-p*budget,c
            lo,hi = 1,n
            while lo < hi:
                p = (lo+hi)//2
                if quote(p+1)[0] > quote(p)[0]:
                    lo = p+1
                else:
                    hi = p
            gain,c = quote(lo)
            best = max(best,((gain+1)//2, c,lo,w,form))
    return best


def mixed_plan(n,t,e,c,r):
    """r designated long rows send one auxiliary bit apiece."""
    u = (c+1)//2+1
    long = min(t,e-1-c*t + (c+2-u)*r)
    if not r or long<r or c>=n:
        return None
    plan = optimum(n,t,c*t+long)
    assert plan.short_cap==c and plan.long_rows==long
    assert (u-1)*r+(c+1)*(long-r)+c*(t-long)<e
    return {"gain":plan.gain,"cap":c,"long":long,"active":r,
            "radix":u,"cost":plan.cost}


def layers(n,t,widths):
    """Search a family of two-scale plans. The two pools are disjoint."""
    ids = [i for i,b in enumerate(widths) if b]
    if len(ids)<2 or n==0 or t==0:
        return None
    main = max(ids,key=widths.__getitem__)
    total = sum((1<<b)-1 for b in widths)
    best = None
    tried = set()
    for i in [main]+ids:
        hi = sorted({main,i})
        size = sum((1<<widths[j])-1 for j in hi)
        small = total-size
        if not small or size in tried:
            continue
        tried.add(size)
        c = (size+t-1)//t
        d = c*t-size
        r = min(t-d,small-2*d)
        if r<0:
            continue
        buckets = [[d,c-1,2],[r,c,1],[t-d-r,c,0]]
        for u in sorted({max(1,n//(c+1)),n//(c+1)+1}):
            for v in sorted({max(1,u//2),(u+1)//2}):
                err = sum(z*max(n-u*a-v*b,u-v*b-1,v-1) for z,a,b in buckets)
                if best is None or err<best["cost"]:
                    best = {"coarse_lanes":hi,"coarse_step":u,"fine_step":v,
                            "cost":err,"blocks":buckets}
    return best


def layer_eval(xs,widths,choices):
    ids = choices["coarse_lanes"]
    u,v = choices["coarse_step"],choices["fine_step"]
    spent = [0,0]
    reading = [0]*len(widths)
    levels = [[i for i in range(len(widths)) if (i in ids)==is_hi] for is_hi in (True,False)]
    edges = [list(accumulate((1<<widths[j])-1 for j in level)) for level in levels]
    def send(level, cap, val):
        # The reserved slots start at a fixed position independent of x.
        k = spent[level]
        spent[level] += cap
        assert spent[level] <= edges[level][-1]
        while val:
            j = bisect_right(edges[level],k)
            step = min(val,edges[level][j]-k)
            reading[levels[level][j]] += step
            k += step
            val -= step
    stream = iter(xs)
    for count,a,b in choices["blocks"]:
        for _ in range(count):
            x = next(stream)
            left = min(a,x//u)
            send(0,a,left)
            send(1,b,min(b,(x-u*left)//v))
    coarse = sum(reading[j] for j in ids)
    return reading, u*coarse+v*(sum(reading)-coarse)+choices["cost"]//2


def layout(n, t, widths):
    widths = list(widths)
    if min(n, t) < 0 or any(w < 0 for w in widths):
        raise ValueError("Nonnegative inputs, row count and widths required")
    order = 1 << sum(widths)
    exponent = 1 << max(widths, default=0)
    slots = sum((1 << w)-1 for w in widths)
    h = (n+1)//2
    scalar = estimate(n, t, order, exponent)
    floor = max(0, (n*t-h*slots+1)//2, scalar["lower"])
    # Each bound here corresponds to an actual construction on these lanes.
    binary = (n*t-h*min(t, slots)+1)//2
    unary = (max(0, n*t-slots)+1)//2
    candidates = {"threshold":binary, "unary":unary, "one_lane":scalar.get("one_lane_upper",scalar["upper"])}
    flags = mixed = cert = None
    if len(widths)>=2:
        penalty = n//2-n//(len(widths)+2)
        floor = max(floor, (t*(n//2+penalty)-penalty*slots+1)//2)
    layered = layers(n,t,widths)
    if layered:
        candidates["layers"] = (layered["cost"]+1)//2
    if t < slots and n>2 and n*t>slots:
        cert = weight_bound(n,t,exponent,slots-exponent+1)
        floor = max(floor,cert[0])
    if widths:
        r = min(t, slots - exponent + 1)
        lo, hi = 0, n+1
        while hi-lo > 1:
            mid = (lo+hi)//2
            if (mid//2)*r + mid*(t-r) < exponent:
                lo = mid
            else:
                hi = mid
        h = n//(lo+1)+1
        flags = {"main":widths.index(max(widths)), "active":r,
                 "cap":lo, "radix":lo//2+1, "gain":h}
        candidates["flags"] = ((h-1)*t+1)//2
        mixed = mixed_plan(n,t,exponent,lo,r)
        if mixed:
            candidates["mixed"] = (mixed["cost"]+1)//2
    detail = {}
    if dyadic_byte(n, t, order) and exponent == 4*t:
        # Binary.supportBand and Binary.laneDiameterExact. The special
        # row uses one more input bit than any of the ordinary rows.
        candidates["economical"] = 51*t//2-1
        detail["dyadic"] = {"diameter":51*t-2, "support_min_lower":6*t-32,
                            "support_min_upper":6*t+1, "main_gain":52,
                            "flag_offset":50, "bias":51*t//2-1}
    design = min(candidates, key=candidates.get)
    high = candidates[design]
    if floor > high:
        raise ArithmeticError("contradictory bounds")
    return {"max_input":n, "rows":t, "widths":widths, "order":order,
            "exponent":exponent, "slots":slots, "lower":floor, "upper":high,
            "exact":floor == high, "design":design, "all_upper_bounds":candidates, "flags":flags,
            "mixed":mixed, "layers":layered, "weight_certificate":cert, **detail}


def fixed_width(n, t, total, widest):
    """Extremes over layouts having exactly this largest lane."""
    if not 1 <= widest <= total:
        raise ValueError("need 1 <= widest <= total")
    q, r = divmod(total, widest)
    packed = layout(n, t, [widest]*q + ([r] if r else []))
    split = layout(n, t, [widest]+[1]*(total-widest))
    sharp = t >= packed["slots"] or n <= 2
    return {"packed":packed, "split":split, "extrema_certified":sharp}


def evaluate(n, xs, widths, mode=None):
    """Return the lane readings and estimate, with the row tables implicit."""
    xs = list(xs)
    widths = list(widths)
    plan = layout(n, len(xs), widths)
    if any(x < 0 or x > n for x in xs):
        raise ValueError("input outside the alphabet")
    mode = plan["design"] if mode is None else mode
    caps = [(1 << w)-1 for w in widths]
    ends = list(accumulate(caps))
    readings = [0]*len(widths)
    if mode=="layers" and plan[mode]:
        return layer_eval(xs,widths,plan[mode])
    if mode == "economical" and "dyadic" in plan:
        main = widths.index(max(widths))
        side = widths.index(1)
        coarse = min(xs[0]//52,3)
        readings[main] = coarse + sum(x//52 for x in xs[1:])
        readings[side] = int(xs[0] >= 52*coarse+50)
        return readings, 52*readings[main]+50*readings[side]+plan["dyadic"]["bias"]
    if mode == "one_lane":
        scalar = estimate(n, len(xs), plan["order"], plan["exponent"])
        q = scalar["design"]
        z = sum(min(x//q["gain"], q["short_cap"]+(i<q["long_rows"]))
                for i,x in enumerate(xs))
        if widths:
            readings[widths.index(max(widths))] = z
        return readings, z*q["gain"]+q["cost"]//2
    if mode in ("flags","mixed") and plan[mode]:
        cfg = plan[mode]
        main, h, u = plan["flags"]["main"], cfg["gain"], cfg["radix"]
        bins = list(accumulate(0 if i==main else c for i,c in enumerate(caps)))
        for i,x in enumerate(xs):
            q = min(x//h, cfg["cap"]+(i<cfg.get("long",0)))
            if i < cfg["active"] and q >= u:
                readings[bisect_right(bins, i)] += 1
                q -= u
            readings[main] += q
        z = readings[main]+u*(sum(readings)-readings[main])
        return readings, h*z+cfg.get("cost",(h-1)*len(xs))//2
    if mode not in ("unary", "threshold"):
        raise ValueError("unknown design")
    h = (n+1)//2 if mode == "threshold" else 1
    size = 1 if mode == "threshold" else n
    for i,x in enumerate(xs):
        # Row i owns slots [i*size, (i+1)*size). The unary prefix
        # can cross a lane boundary, without reading any other input.
        start = i*size
        end = min(plan["slots"], start+(int(x >= h) if mode == "threshold" else x))
        while start < end:
            j = bisect_right(ends, start)
            stop = min(end, ends[j])
            readings[j] += stop-start
            start = stop
    residual = n*len(xs)-h*min(plan["slots"], size*len(xs))
    return readings, h*sum(readings)+residual//2


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("max_input", type=int)
    parser.add_argument("rows", type=int)
    parser.add_argument("widths", type=int, nargs="+")
    args = parser.parse_args()
    print(json.dumps(layout(args.max_input, args.rows, args.widths), indent=2))

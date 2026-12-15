"""First-difference sweep for two integer step signals.

Events encode changes of the lag derivative, not individual windows.
The local squared threshold polynomial is convex. All arithmetic is integral.
"""
from bisect import bisect_left, bisect_right
from heapq import merge
from math import isqrt

from pwl_variance import append_interval
from edge_period import profile, shifted_dot, tile
from drift_match import switches, rebuild


def impulses(signal, borders=False):
    out = []
    old = 0
    for pos, (_, level, _) in zip(signal.knots, signal.ramps):
        if old != level and (pos or borders):
            out.append((pos, level-old))
        old = level
    if borders and old:
        out.append((signal.n, -old))
    return out


def events(text, pattern, span):
    # At start i, slope(i)-slope(i-1) = -sum_{p-q=i} dx[p] dy[q].
    a, b = text, [(-q,-v) for q,v in reversed(pattern)]
    if len(a)>len(b):
        a,b = b,a
    coords = [j for j,_ in b]
    def row(p,x,first,end):
        for k in range(first,end):
            j,y = b[k]
            yield p+j,x*y
    streams = []
    for p,x in a:
        start = bisect_right(coords, -p)
        end = bisect_left(coords, span-p, start)
        if start < end:
            streams.append(row(p,x,start,end))
    return merge(*streams)


def report(out, left, n, c, slope, v, rate, diff, q2, scale, reject=False):
    """For negative thresholds report rejections including ties and zero variance."""
    sign,delta=(1-c,-slope) if reject else (c,slope)
    if n==1:
        if sign>0 and q2*c*c+reject>scale*v:
            append_interval(out,left,left)
        return
    lo,hi = 0,n-1
    if delta>0:
        lo = max(lo, (-sign)//delta+1)
    elif delta<0:
        hi = min(hi, (sign-1)//(-delta))
    elif sign<=0:
        return
    if lo>hi:
        return
    a = q2*slope*slope+scale*diff*diff
    b = 2*q2*c*slope-scale*rate
    e = q2*c*c-scale*v+reject
    if a==0:
        if b>0:
            lo = max(lo, (-e)//b+1)
        elif b<0:
            hi = min(hi, (e-1)//(-b))
        elif e<=0:
            return
    else:
        disc = b*b-4*a*e
        if disc>=0:
            # On the rejected interval, (2ai+b)^2 <= disc. Include both roots.
            root = isqrt(disc)
            before = (-b-root-1)//(2*a)
            after = (-b+root)//(2*a)+1
            append_interval(out,left+lo,left+min(hi,before))
            lo = max(lo, after)
    append_interval(out,left+lo,left+hi)


def level(signal, i):
    return signal.ramps[bisect_right(signal.knots,i)-1][1]


def match_steps(text, pat, q2, p2, y, Y, reject=False, fold=True):
    W = pat.n
    span = text.n-W+1
    s,f = text.prefix(W)
    dot = shifted_dot(text,pat,0)
    out = []
    scale = p2*Y
    x = impulses(text)
    y_edges = impulses(pat, True)
    count = span
    period,delta = profile(text,pat,x,y_edges,dot,s,f) if fold else (0,(0,0,0))
    drifting=any(delta)
    if drifting:
        dot_j,sum_j,sq_j=delta
        report(out,0,1,W*dot-s*y,0,W*f-s*s,0,0,q2,scale,reject)
        initial=bool(out)
        out=[]
    if period:
        span = period
    change = sum(d*level(pat,p-1) for p,d in x if p<=W)
    breaks = {0, span}
    for p,_ in x:
        if p<span:
            breaks.add(p)
        if 0<p-W<span:
            breaks.add(p-W)
    boundaries = ((i,0) for i in sorted(breaks))
    stream = events(x, y_edges,span)
    left = 0
    old = new = 0
    for right, inc in merge(boundaries, stream):
        if left<right:
            n = right-left
            diff = new-old
            sq = diff*(new+old)
            if drifting:
                switches(out,left,n,count-1,period,(W*dot-s*y,W*dot_j-sum_j*y,W*change-diff*y),
                         (s,sum_j,diff),(W*f,W*sq_j,W*sq),q2,scale,reject,report)
            else:
                report(out,left,n,W*dot-s*y,W*change-diff*y,W*f-s*s,W*sq-2*s*diff,diff,q2,scale,reject)
            dot += n*change
            s += n*diff
            f += n*sq
            left = right
            if left==span:
                break
        change += inc
        if right in breaks and right+W<text.n:
            old = level(text,right)
            new = level(text,right+W)
    if drifting:
        return rebuild(out,count,initial)
    return tile(out,period,count) if period else out

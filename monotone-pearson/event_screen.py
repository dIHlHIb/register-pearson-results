"""Compress Pearson spline pieces under a prescribed score tolerance.
The event stream is still enumerated. Only expensive polynomial queries shrink.
All mathematical decisions, even at equality, use integer arithmetic.
"""
from fractions import Fraction
from heapq import merge
from itertools import groupby
from math import isqrt
from certified_match import validate
from ramp_match import Signal, pairs, dot_at, intersect, append_interval, matches
from pwl_variance import newton_coefficients, positive_intervals


def condensed(text,pat,gamma):
    W=pat.n
    T=text.n-W+1
    # The integer fourth root via two integer square roots.
    ratio=16*len(text.ramps)*len(pat.ramps)*gamma.denominator//gamma.numerator
    bins=1+isqrt(isqrt(ratio))
    h=(T+bins-1)//bins
    kernel=(h**3-h)//6
    budget=gamma.numerator*W**3//(8*gamma.denominator)
    events=((p-W+1,v,False) for p,v in pairs(text.impulses(),pat.reverse().impulses()))
    cuts={0,T}
    for i in text.knots[1:-1]:
        for k in (i,i-W):
            if 0<k<T:
                cuts.add(k)
    # A cut at each size limit is made lazily. There is never a need
    # to subdivide a long stretch containing no omitted events.
    stream=merge(events,((i,0,True) for i in sorted(cuts)))
    full=[0,0,0,0]
    base=None
    lo=0
    charge=0
    for k,items in groupby(stream,key=lambda e:e[0]):
        forced=False
        weight=0
        for _,v,flag in items:
            weight+=v
            forced |= flag
        if k>=T:
            k=T
            forced=True
        if base is not None and lo+h<k and charge:
            yield lo,lo+h,base,charge*kernel
            lo+=h
            base=tuple(full)
            charge=0
        split=k>=0 and (forced or k>=lo+h or (charge+abs(weight))*kernel>budget)
        if base is not None and split and k>lo:
            yield lo,k,base,charge*kernel
        if k==T:
            return
        p=k+W-1
        v=weight
        for j in range(4):
            full[j]+=v
            v*=p
        if split:
            lo=k
            base=tuple(full)
            charge=0
        elif k>0:
            charge+=abs(weight)


def sandwich(text_runs,pattern_runs,limit=Fraction(9999,10000),gamma=Fraction(1,10000)):
    """Return certain and possible intervals plus the number of retained pieces."""
    text,pat=Signal(text_runs),Signal(pattern_runs)
    validate(text)
    validate(pat)
    W=pat.n
    limit,gamma=Fraction(limit),Fraction(gamma)
    if not 0<=limit<=1 or not 0<gamma<=1 or W>text.n:
        raise ValueError('bad threshold, tolerance or length')
    if W==1 or limit==1:
        return [],[],0
    Y=W*pat.squares[-1]-pat.sums[-1]**2
    good,maybe=[],[]
    count=0
    for lo,hi,c,err in condensed(text,pat,gamma):
        count+=1
        C=[]; X=[]
        for k in range(lo,min(lo+7,hi)):
            a,b=text.prefix(k)
            u,v=text.prefix(k+W)
            C.append(W*dot_at(c,k+W-1)-(u-a)*pat.sums[-1])
            X.append(W*(v-b)-(u-a)**2)
        end=hi-lo-1
        def passing(offset):
            vals=[z+offset for z in C]
            quad=[(limit.denominator*z)**2-limit.numerator**2*x*Y for z,x in zip(vals,X)]
            pos=positive_intervals(newton_coefficients(vals[:4]),end)
            high=positive_intervals(newton_coefficients(quad),end)
            return list(intersect(pos,high))
        left=passing(-W*err)
        right=passing(W*err) if err else left
        for result,intervals in [(good,left),(maybe,right)]:
            for a,b in intervals:
                append_interval(result,a+lo,b+lo)
    return good,maybe,count


def exact(text,pattern,limit=Fraction(9999,10000),gamma=Fraction(1,10000)):
    x,y=list(text),list(pattern)
    yes,maybe,_=sandwich(x,y,limit,gamma)
    return yes if yes==maybe else matches(x,y,limit)


"""Gap-free interface to the dyadic algorithm for arbitrary integer runs.

Coordinates are zero based. Constant windows and templates never match.
Each slab is solved with progressively finer absolute budgets until every
certificate agrees or the exact solver becomes cheaper.
"""
from bisect import bisect_right
from fractions import Fraction
from random import SystemRandom

from coarse_grid import classify
from dyadic_grid import dyadic, pow2
from ramp_match import Signal, append_interval, matches
from bucket_grid import localize


def extract(x,lo,hi):
    pos=bisect_right(x.knots,lo)-1
    while lo<hi:
        end=min(hi,x.knots[pos+1])
        _,a,d=x.ramps[pos]
        yield end-lo,a+d*(lo-x.knots[pos]),d
        lo=end
        pos+=1


def translated(ramps):
    it=iter(ramps)
    n,zero,d=next(it)
    yield n,0,d
    for n,v,d in it:
        yield n,v-zero,d


def slab(x,y,limit,rng,stats,local_cap):
    r,s=len(x.ramps),len(y.ramps)
    B=min(y.n,pow2(r+s))
    while B<=r*s:
        record={}
        stream=dyadic(x,y,Fraction(1),record,bins=B,adaptive=True,rng=rng)
        yes,maybe,count=classify(x,y,limit,stream,mask=True)
        stats['rounds']+=1
        stats['pieces']+=count
        stats['max_bins']=max(stats['max_bins'],B)
        stats['retries']+=record['retries']
        if yes==maybe:
            return yes,True
        if local_cap:
            # Fixed query cap keeps this shortcut within the round budget.
            result=localize(x,y,limit,yes,maybe,cap=local_cap)
            if result is not None:
                stats['local']+=1
                return result,True
        assert B<y.n
        B=min(y.n,2*B)
    stats['direct']+=1
    return matches(x.ramps,y.ramps,limit),False


def auto(text_runs,pattern_runs,limit=Fraction(9999,10000),*,rng=None,stats=None,local_cap=32):
    text,pat=Signal(text_runs),Signal(pattern_runs)
    limit=Fraction(limit)
    if not 0<=limit<=1 or text.n<pat.n:
        raise ValueError('require 0 <= threshold <= 1 and N >= W')
    if stats is None:
        stats={}
    stats.update(slabs=0,rounds=0,pieces=0,max_bins=0,retries=0,local=0,direct=0)
    W=pat.n
    if W==1 or limit==1 or W*pat.squares[-1]==pat.sums[-1]**2:
        return [],True
    if (text.n-W)//(W+1)+1>len(text.ramps):
        # Even rereading the pattern across slabs would exceed the
        # unabridged pair budget. Avoid expanding long single ramps.
        stats['direct']=1
        return matches(text.ramps,pat.ramps,limit),False
    y=Signal(translated(pat.ramps))
    if rng is None:
        rng=SystemRandom()
    result=[]
    certified=True
    for lo in range(0,text.n-W+1,W+1):
        stats['slabs']+=1
        x=Signal(translated(extract(text,lo,min(text.n,lo+2*W))))
        part,flag=slab(x,y,limit,rng,stats,local_cap)
        certified=certified and flag
        for a,b in part:
            append_interval(result,lo+a,lo+b)
    return result,certified

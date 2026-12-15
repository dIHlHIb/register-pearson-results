"""Certified bounds on the deterministic register width. Inputs t,n,D."""
from dataclasses import dataclass,asdict
from functools import lru_cache
import json
from pathlib import Path
from math import isqrt
from band_prices import eligible,verify


def ceil(a,b):
    return (a+b-1)//b


@dataclass(frozen=True)
class Grid:
    active: int
    step: int
    bias: int
    states: int

    def encode(self,i,x):
        return x//self.step if i<self.active else 0

    def decode(self,y):
        return y*self.step+self.bias



@dataclass(frozen=True)
class Clipped:
    step: int
    cap: int
    larger: int
    bias: int
    states: int

    def encode(self,i,x):
        return min(x//self.step,self.cap+(i<self.larger))

    def decode(self,y):
        return self.step*y+self.bias


def allocation(t,n,M):
    """Best balanced clipping for a budget of M states, including unused states."""
    if min(t,M)<1 or n<0:
        raise ValueError('Require t,M>=1 and n>=0')
    k,r=divmod(M-1,t)
    def score(g):
        def cost(j):
            return max(g-1,n-g*j)
        return (t-r)*cost(k)+r*cost(k+1),g
    # Piecewise linear in g. A minimum occurs next to a breakpoint or at 1.
    candidates={1}
    for den in [k+1,k+2]:
        candidates.update([max(1,(n+1)//den),ceil(n+1,den)])
    total,g=min(map(score,candidates))
    return Clipped(g,k,r,ceil(total,2),M)


def min_clipped(t,n,D,low,high):
    while low<high:
        mid=(low+high)//2
        if allocation(t,n,mid).bias<=D:
            high=mid
        else:
            low=mid+1
    p=allocation(t,n,low)
    assert p.bias<=D
    return p


@lru_cache(maxsize=32)
def frontier(n):
    """First point at each distinct quotient and the lower convex hull."""
    points=[]
    hull=[]
    j=0
    while j<=n:
        k=n//(j+1)
        points.append((j,k))
        while len(hull)>=2:
            a,b=hull[-2]
            c,d=hull[-1]
            if (c-a)*(k-d)>(j-c)*(d-b):
                break
            hull.pop()
        hull.append((j,k))
        j=n//k if k else n+1
    return points,hull


def price_cert(n,t,D):
    if not n or 2*D>=t*n or n>100_000_000:
        return None
    points,hull=frontier(n)
    for (x,y),(u,v) in zip(hull,hull[1:]):
        if t*x<=2*D<=t*u:
            a,b=u-x,y-v
            p=a*y+b*x
            assert a>0 and b>=0 and all(p<=a*q+b*j for j,q in points)
            return dict(a=a,b=b,p=p,lower=1+ceil(t*p-2*D*b,a))
    raise AssertionError('missing supporting line')


@lru_cache(maxsize=1)
def byte_rows():
    rows=json.loads(Path(__file__).with_name('byte_prices.json').read_text())
    for row in rows:
        verify(255,row)
    return rows


def band_bound(t,n,D):
    """Return a certified lower bound on M-1 with the strongest local witness."""
    best=0
    source=None
    if n==255:
        for row in byte_rows():
            c,r,jump=row[:3]
            k=max(0,(2*D-r*t)//jump+1)
            if eligible(row,t,k) and c*t+1-k>best:
                best=c*t+1-k
                source=dict(rule="Entry.necessary",c=c,k=k)
        if t>=2 and 2*D<31*t:
            m=(406*t+70)//57
            if m>best:
                best,source=m,dict(rule="bytePlateau",max_excluded=m)
            # Reserve.necessary. Both tests are monotone in the candidate M.
            low,high=0,max(0,(45*t+182-2*D)//2)
            def need(M):
                return max(0,(5*M+2*D+66-66*t)//5-1)
            while low<high:
                trial=(low+high+1)//2
                if 21*(2*D)+112*trial+8*(t+need(trial)+84)<=1484*t+112:
                    low=trial
                else:
                    high=trial-1
            if low>best:
                best,source=low,dict(rule="Reserve.necessary",max_excluded=low,J=need(low))
            if t==256 and D<=3967 and best<1880:
                best,source=1880,dict(rule="Reserve.next",max_excluded=1880,J=99)
        if t>=96 and 2*D<31*t:
            m=ceil(220*t-2*D,24)
            if m>best:
                best,source=m,dict(rule="Grid.converse",max_excluded=m)
    s=isqrt(n+1)
    if s>=4 and s*(s+1)==n+1 and t>=3*s+1 and 2*D<s*t:
        m=ceil(n*t-2*D,s)
        if m>best:
            best,source=m,dict(rule="Rectangle.converse",max_excluded=m,s=s)
    if 0<n<=100_000_000 and t>=2:
        for r,c in frontier(n)[0]:
            if c<2 or (r+1)*(c+1)!=n+1:
                continue
            if 2*D<r*t:
                extra=(t-2)//(7*(r+1))
                m=c*t+1+extra
                if m>best:
                    best,source=m,dict(rule="plateau",c=c,g=r+1,extra=extra)
            else:
                k=(2*D-r*t)//(r+1)+1
                if 4*(r+1)*c*k+2<=t and c*t+1-k>best:
                    best,source=c*t+1-k,dict(rule="belowUniform",c=c,g=r+1,k=k)
    return best,source


def bounds(t,n,D):
    if not all(type(x) is int for x in (t,n,D)) or not (t>=1 and n>=0 and D>=0):
        raise ValueError('Require integers t>=1, n>=0, D>=0')
    R=max(0,t*n-2*D)
    b=t+2*D
    # ProductBound, ExactCoarse.capacity, RegisterSharp, Sharp.price.
    floors=dict(product=ceil(t*t*(n+1),b)-t,
                endpoint=ceil(R,max(1,n-n//2)),smooth=ceil(4*t*R-t*t*n,4*b),
                narrow=ceil(t*n-4*D,n//4+1))
    cert=price_cert(n,t,D)
    if cert is not None:
        floors['support']=cert['lower']-1
    floors['band'],band=band_bound(t,n,D)
    lower=1+max(floors.values())
    def make(g):
        a=ceil(R,n-g+1) if R else 0
        diff=(t-a)*n+a*(g-1)
        assert 0<=a<=t and 0<=diff<=2*D
        return Grid(a,g,diff//2,1+a*(n//g))
    # For a fixed quotient the first step minimizes the required active count.
    # The fast path for enormous n includes the proved one- and two-bit grids.
    g=1+2*D//t if R else 1
    shifts=[1<<j for j in range(g.bit_length())]
    full=n<=100_000_000 or not R
    candidates=set(shifts)|{g,n//(n//g+1)+1,min(g,n//2+1)}
    if full and R:
        candidates.update(j+1 for j,_ in frontier(n)[0] if j<g)
    p=min((make(s) for s in candidates),key=lambda p:(p.states,p.step))
    shift=min((make(s) for s in shifts),key=lambda p:(p.states,p.step))
    assert shift.step & (shift.step-1)==0
    # The upper-bound constructions in OneBit and ShiftTwo are present
    # or improved by activating fewer slots with unchanged step.
    lower=max(lower,ceil(p.states,2),ceil(shift.states,4))
    assert lower<=p.states<=2*lower and shift.states<=4*lower
    clipped=min_clipped(t,n,D,lower,p.states)
    return dict(t=t,n=n,D=D,required_states_at_least=lower,
                clipped=asdict(clipped),clipped_bits=(clipped.states-1).bit_length(),
                affine_states_proven_optimal=(6*D<t*n or lower==clipped.states),
                bits_low=(lower-1).bit_length(),grid_bits=(p.states-1).bit_length(),bits_high=(clipped.states-1).bit_length(),
                shift_bits=(shift.states-1).bit_length(),grid=asdict(p),shift=asdict(shift),
                searched_all_grid_sizes=full,supporting_line=cert,band_certificate=band)


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ('t','n','D'):
        parser.add_argument(k,type=int)
    print(json.dumps(bounds(**vars(parser.parse_args())),indent=2))

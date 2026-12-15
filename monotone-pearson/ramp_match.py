"""All strict Pearson matches from integer affine runs.
Intervals are inclusive, zero-based starts. Constant windows never match.
"""
from bisect import bisect_right
from fractions import Fraction
from step_sweep import match_steps
from heapq import merge
from itertools import groupby
from pwl_variance import moments, newton_coefficients, positive_intervals, append_interval


class Signal:
    def __init__(self, ramps):
        self.ramps = list(ramps)
        self.knots, self.sums, self.squares = [0],[0],[0]
        for length,first,step in self.ramps:
            if not all(type(k) is int for k in (length,first,step)) or length<=0:
                raise ValueError('require (positive length, initial value, step) in integers')
            s,q = moments(length,first,step)
            self.knots.append(self.knots[-1]+length)
            self.sums.append(self.sums[-1]+s)
            self.squares.append(self.squares[-1]+q)
        self.n = self.knots[-1]
        if not self.n:
            raise ValueError('empty signal')

    def prefix(self,k):
        if k==self.n:
            return self.sums[-1],self.squares[-1]
        j=bisect_right(self.knots,k)-1
        length,a,b=self.ramps[j]
        s,q=moments(k-self.knots[j],a,b)
        return self.sums[j]+s,self.squares[j]+q

    def reverse(self):
        return Signal((l,a+(l-1)*b,-b) for l,a,b in reversed(self.ramps))

    def impulses(self):
        # Second backward differences of the zero extension, including both tails.
        vals={}
        for s,(l,a,b) in zip(self.knots,self.ramps):
            for pos,v in ((s,a),(s+1,b-a),(s+l,-a-l*b),(s+l+1,a+(l-1)*b)):
                vals[pos]=vals.get(pos,0)+v
        return sorted((pos,v) for pos,v in vals.items() if v)


def pairs(a,b):
    if len(a)>len(b):
        a,b=b,a
    def row(i,x):
        for j,y in b:
            yield i+j,x*y
    for pos,group in groupby(merge(*(row(i,x) for i,x in a)),key=lambda p:p[0]):
        delta=sum(x for _,x in group)
        if delta:
            yield pos,delta


def pieces(text,pat):
    """Yield start, exclusive stop and four prefix moments of fourth differences."""
    W,N=pat.n,text.n
    last=N-W+1
    splits={(0,0),(last,0)}
    for k in text.knots[1:-1]:
        for x in (k,k-W):
            if 0<x<last:
                splits.add((x,0))
    events=((p-W+1,v) for p,v in pairs(text.impulses(),pat.reverse().impulses()))
    coeff=[0,0,0,0]
    lo=0
    for x,v in merge(sorted(splits),events):
        if x>lo:
            yield lo,x,tuple(coeff)
            lo=x
        if x>=last:
            break
        p=x+W-1
        for j in range(4):
            coeff[j]+=v
            v*=p


def dot_at(c,j):
    # j is the convolution index, equal to start + W - 1.
    a,b,d,e=c
    v=((j+1)*(j+2)*(j+3)*a-(3*j*j+12*j+11)*b+(3*j+6)*d-e)
    assert v%6==0
    return v//6


def intersect(a,b):
    i=j=0
    while i<len(a) and j<len(b):
        l,r=max(a[i][0],b[j][0]),min(a[i][1],b[j][1])
        if l<=r:
            yield l,r
        if a[i][1]<b[j][1]:
            i+=1
        else:
            j+=1


def matches(text_runs,pattern_runs,limit=Fraction(9999,10000)):
    """Pearson > limit for -1 <= limit <= 1. Use Fraction to specify exact cutoffs."""
    limit=Fraction(limit)
    if not -1<=limit<=1:
        raise ValueError('threshold outside [-1,1]')
    text,pat=Signal(text_runs),Signal(pattern_runs)
    W=pat.n
    if W>text.n:
        raise ValueError('template exceeds text length')
    y=pat.sums[-1]
    Y=W*pat.squares[-1]-y*y
    if not Y or limit==1:
        return []
    q2,p2=limit.denominator**2,limit.numerator**2
    if all(length==1 or not d for seq in (text,pat) for length,_,d in seq.ramps):
        pieces_out=match_steps(text,pat,q2,p2,y,Y,limit<0)
        return complement(pieces_out,text.n-W) if limit<0 else pieces_out
    return cubic_matches(text,pat,limit)


def complement(intervals,end):
    out=[]
    start=0
    for lo,hi in intervals:
        if start<lo:
            out.append((start,lo-1))
        start=hi+1
    if start<=end:
        out.append((start,end))
    return out


def cubic_matches(text,pat,limit):
    reject=limit<0
    W=pat.n
    y=pat.sums[-1]
    Y=W*pat.squares[-1]-y*y
    q2,p2=limit.denominator**2,limit.numerator**2
    out=[]
    for lo,hi,c in pieces(text,pat):
        linear,quad=[],[]
        for k in range(lo,min(lo+7,hi)):
            s0,q0=text.prefix(k)
            s1,q1=text.prefix(k+W)
            x=s1-s0
            C=W*dot_at(c,k+W-1)-x*y
            X=W*(q1-q0)-x*x
            linear.append(1-C if reject else C)
            quad.append(q2*C*C-p2*X*Y+reject)
        length=hi-lo-1
        sign=positive_intervals(newton_coefficients(linear[:4]),length)
        if sign:
            strong=positive_intervals(newton_coefficients(quad),length)
            for a,b in intersect(sign,strong):
                append_interval(out,a+lo,b+lo)
    return complement(out,text.n-W) if reject else out

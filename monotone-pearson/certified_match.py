"""Certified screening for integer signals with successive increments in {3,4,5}."""
from fractions import Fraction
from math import lcm
from ramp_match import Signal, pieces, dot_at, intersect, append_interval, matches
from pwl_variance import newton_coefficients, positive_intervals


def validate(signal):
    last=None
    for n,a,b in signal.ramps:
        if (last is not None and not 3<=a-last<=5) or (n>1 and not 3<=b<=5):
            raise ValueError('all sample increments must lie in [3,5]')
        last=a+(n-1)*b


def moment1(signal):
    """Global sum of i*y_i with i zero-based."""
    start=answer=0
    for n,a,b in signal.ramps:
        s1=n*(n-1)//2
        s2=n*(n-1)*(2*n-1)//6
        answer+=start*(a*n+b*s1)+a*s1+b*s2
        start+=n
    return answer


def project(template,blocks):
    """Approximate y_i by 4i + block mean of y_j - 4j."""
    W=template.n
    if type(blocks) is not int or blocks<1:
        raise ValueError('positive integer block count required')
    B=(W+blocks-1)//blocks
    scale=lcm(B,W%B or B)
    runs=[]
    volume=0
    for i in range(0,W,B):
        n=min(B,W-i)
        total=template.prefix(i+n)[0]-template.prefix(i)[0]
        runs.append((n,(scale//n)*total-2*scale*(n-1),4*scale))
        volume+=n**3-n
    P=Signal(runs)
    assert P.sums[-1]==template.sums[-1]*scale
    adjust=4*(scale*moment1(template)-moment1(P))
    return P,scale,adjust,volume


def bracket(text_runs,pattern_runs,limit=Fraction(9999,10000),blocks=16):
    """Return certified hits, possible hits and the exact rational score error bound.

    Both hit lists are inclusive intervals, zero-based. Every true hit is possible
    and every certified hit is true. Equal lists certify the exact answer.
    """
    text,pat=Signal(text_runs),Signal(pattern_runs)
    validate(text)
    validate(pat)
    W=pat.n
    limit=Fraction(limit)
    if not 0<=limit<=1 or W>text.n:
        raise ValueError('bad threshold or length')
    if W==1 or limit==1:
        return [],[],Fraction(0)
    P,S,offset,volume=project(pat,blocks)
    Y=W*pat.squares[-1]-pat.sums[-1]**2
    err=Fraction(volume,9*(W**3-W))
    # Bounds 12*S*C_true in [proxy-W*S*volume,proxy+W*S*volume].
    good,maybe=[],[]
    delta=W*S*volume
    for lo,hi,c in pieces(text,P):
        linear=[]
        power=[]
        for k in range(lo,min(lo+7,hi)):
            a,u=text.prefix(k)
            b,v=text.prefix(k+W)
            x=b-a
            proxy=12*(W*(dot_at(c,k+W-1)+offset)-x*P.sums[-1])
            X=W*(v-u)-x*x
            linear.append(proxy)
            power.append((12*S*limit.numerator)**2*X*Y)
        end=hi-lo-1
        for add,answer in [(-delta,good),(delta,maybe)]:
            vals=[a+add for a in linear]
            quad=[(limit.denominator*a)**2-b for a,b in zip(vals,power)]
            pos=positive_intervals(newton_coefficients(vals[:4]),end)
            high=positive_intervals(newton_coefficients(quad),end)
            for a,b in intersect(pos,high):
                append_interval(answer,a+lo,b+lo)
    return good,maybe,err


def certified(text,pattern,limit=Fraction(9999,10000),blocks=16):
    """Exact with automatic fallback on unresolved windows."""
    text,pattern=list(text),list(pattern)
    if len(pattern)<=blocks:
        return matches(text,pattern,limit)
    yes,maybe,_=bracket(text,pattern,limit,blocks)
    return yes if yes==maybe else matches(text,pattern,limit)


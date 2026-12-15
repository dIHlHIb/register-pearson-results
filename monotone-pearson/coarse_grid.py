"""Integer Pearson screening with exact fallback. Each screen computes
both a guaranteed set and a superset. Mode auto accepts arbitrary slopes.
"""
from bisect import bisect_right
from decimal import Decimal, localcontext, Inexact
from fractions import Fraction
from itertools import accumulate
from math import isqrt, lcm
from certified_match import validate, moment1
from ramp_match import Signal, matches, intersect, append_interval
from pwl_variance import newton_coefficients, positive_intervals


def multiply(a,b):
    """Signed convolution from a single carry-free integer multiplication."""
    n,m=len(a),len(b)
    if not n or not m:
        return []
    u,v=-min(0,min(a)),-min(0,min(b))
    top=min(n,m)*(max(a)+u)*(max(b)+v)
    size=n+m-1
    if not top and not (u or v):
        return [0]*size
    # NTT-capable libmpdec on standard CPython. The precision covers the
    # complete integer product. No input or intermediate is a binary float.
    d=len(str(top))
    if top:
        def pack(x,c):
            return Decimal(''.join(str(t+c).zfill(d) for t in reversed(x)))
        with localcontext() as ctx:
            ctx.prec=(size+1)*d+2
            ctx.Emax=max(ctx.Emax,ctx.prec)
            ctx.traps[Inexact]=True
            z=format(pack(a,u)*pack(b,v),'f').zfill(d*size)
        assert len(z)==d*size
        out=[int(z[i:i+d]) for i in range(0,len(z),d)][::-1]
    else:
        out=[0]*size
    if u or v:
        A,B=list(accumulate(a,initial=0)),list(accumulate(b,initial=0))
        for k in range(size):
            i,j=max(0,k-m+1),min(n,k+1)
            out[k]-=v*(A[j]-A[i])+u*(B[k+1-i]-B[k+1-j])+u*v*(j-i)
    return out


def cuts(x,W):
    end=x.n-W+1
    return {0,end}|{j for i in x.knots[1:-1] for j in (i,i-W) if 0<j<end}


def classify(x,y,limit,segments,start=0,stop=None,mask=False):
    """Each segment gives length, scaled dot product, radius, positive scale."""
    W=y.n
    Y=W*y.squares[-1]-y.sums[-1]**2
    good,maybe=[],[]
    count=0
    last=start
    for lo,hi,read,error,scale in segments:
        assert lo==last and lo<hi and scale>0 and error>=0
        last=hi
        count+=1
        C=[]; X=[]
        for k in range(lo,min(lo+7,hi)):
            a,b=x.prefix(k)
            u,v=x.prefix(k+W)
            C.append(W*read(k)-scale*(u-a)*y.sums[-1])
            X.append(W*(v-b)-(u-a)**2)
        if mask:
            live=positive_intervals(newton_coefficients(X[:5]),hi-lo-1) if Y>0 else []
        def passing(sign):
            values=[c+sign*W*error for c in C]
            q=[(limit.denominator*z)**2-(limit.numerator*scale)**2*w*Y
               for z,w in zip(values,X)]
            ends=hi-lo-1
            plus=positive_intervals(newton_coefficients(values[:4]),ends)
            if limit < 0:
                # For a live window, C>0 or C² < threshold² * denominator.
                smaller=positive_intervals(newton_coefficients([-z for z in q]),ends)
                inside=[]
                for i,j in sorted(plus+smaller):
                    append_interval(inside,i,j)
            else:
                inside=list(intersect(plus,positive_intervals(newton_coefficients(q),ends)))
            return list(intersect(inside,live)) if mask else inside
        left=passing(-1)
        right=passing(1) if error else left
        for result,intervals in [(good,left),(maybe,right)]:
            for a,b in intervals:
                append_interval(result,a+lo,b+lo)
    assert last==(x.n-W+1 if stop is None else stop)
    return good,maybe,count


def first_moments(x):
    base=[0]
    def part(i,t):
        _,a,b=x.ramps[i]
        u=t*(t-1)//2
        return x.knots[i]*(a*t+b*u)+a*u+b*t*(t-1)*(2*t-1)//6
    for i,(t,_,_) in enumerate(x.ramps):
        base.append(base[-1]+part(i,t))
    def prefix(k):
        if k==x.n:
            return base[-1]
        i=bisect_right(x.knots,k)-1
        return base[i]+part(i,k-x.knots[i])
    return prefix


def residual_blocks(x,h,last):
    """Prefix of u(i)=x(i)-x(0)-4i. Extend the last residual constantly."""
    z=x.ramps[0][1]
    m,a,b=x.ramps[-1]
    tail=a+(m-1)*b-z-4*(x.n-1)
    def prefix(k):
        i=min(k,x.n)
        return x.prefix(i)[0]-z*i-2*i*(i-1)+(k-i)*tail
    blocks=[prefix(k+h)-prefix(k) for k in range(0,last,h)]
    return blocks,prefix


def chords(x,y,gamma,stats):
    W=y.n
    n=x.n-W
    # 2*(5/9)*(h²-1)/(W²-1) < gamma whenever h>1.
    G=(gamma.denominator+gamma.numerator-1)//gamma.numerator
    h=isqrt(1+(W*W-1)//(2*G))
    B,t=divmod(W,h)
    count=(n+h-1)//h+1
    A,U=residual_blocks(x,h,(count+B-1)*h)
    D,V=residual_blocks(y,h,B*h)
    S=lcm(h,t or h)
    z=multiply(A,D[::-1])
    values=[z[B-1+j]*(S//h) for j in range(count)]
    if t:
        extra=(V(W)-V(W-t))*(S//t)
        for j in range(count):
            k=j*h+W
            values[j]+=extra*(U(k)-U(k-t))
    # The unscaled errors are multiplied by 12 to avoid fractions.
    volume=B*(h**3-h)+(t**3-t)
    radius=S*h*(volume+4*(W-1)*(h*h-1))
    scale=12*S*h
    stats.update(width=h,grid_nodes=count,template_blocks=B,products=1)
    J=first_moments(x)
    vx=V(W)
    vy=moment1(y)-4*(W-1)*W*(2*W-1)//6
    def read(k):
        j,i=divmod(k,h)
        dot=values[j]*(h-i)+(i*values[j+1] if i else 0)
        trend=4*(J(k+W)-J(k)-k*(x.prefix(k+W)[0]-x.prefix(k)[0])+k*vx+vy)
        return 12*dot+scale*trend
    points=sorted(cuts(x,W)|set(range(h,n+1,h)))
    for lo,hi in zip(points,points[1:]):
        yield lo,hi,read,radius,scale


def centered(ramps):
    a=list(ramps)
    if not a:
        raise ValueError('empty signal')
    s=Signal(a)
    validate(s)
    first=s.ramps[0][1]
    return Signal((l,v-first,d) for l,v,d in s.ramps)


def sandwich(text_runs,pattern_runs,limit=Fraction(9999,10000),gamma=Fraction(1,10000),
             mode='chord',stats=None):
    x,y=centered(text_runs),centered(pattern_runs)
    limit,gamma=Fraction(limit),Fraction(gamma)
    if not (0<=limit<=1 and 0<gamma<=1 and y.n<=x.n<=2*y.n):
        raise ValueError('require 0 <= threshold <= 1, 0 < tolerance <= 1 and W <= N <= 2W')
    if mode not in ('chord','bucket','dyadic'):
        raise ValueError('unknown coarse grid method')
    if y.n==1 or limit==1:
        return [],[],0
    if stats is None:
        stats={}
    # Select the direct algorithm when even the coarse lattice would
    # exceed the full pair budget. This also caps memory at tiny tolerances.
    cost=len(x.ramps)*len(y.ramps)
    R=len(x.ramps)+len(y.ramps)
    G=(gamma.denominator+gamma.numerator-1)//gamma.numerator
    if ((mode=='bucket' and R**3*G>cost**4) or (mode=='chord' and G>cost**2)
        or (mode=='dyadic' and 16*(1+isqrt(4*cost-1))**2*G>cost**4)):
        direct=matches(x.ramps,y.ramps,limit)
        stats['direct']=True
        return direct,direct,0
    if mode=='chord':
        stream=chords(x,y,gamma,stats)
    elif mode=='dyadic':
        from dyadic_grid import dyadic
        stream=dyadic(x,y,gamma,stats)
    else:
        from bucket_grid import buckets
        stream=buckets(x,y,gamma,stats)
    return classify(x,y,limit,stream)


def exact_flag(text_runs,pattern_runs,limit,gamma,mode):
    x,y=list(text_runs),list(pattern_runs)
    if mode in ('box','boxauto'):
        from box_grid import solve
        return solve(x,y,None if mode=='boxauto' else (gamma.denominator+gamma.numerator-1)//gamma.numerator,limit)
    if mode=='auto':
        from adaptive_grid import auto
        return auto(x,y,limit)
    stats={}
    a,b,_=sandwich(x,y,limit,gamma,mode,stats)
    if a==b:
        return a,not stats.get('direct',False)
    if mode=='chord':
        # A second certified pass can be much cheaper than resolving a
        # broad uncertainty band from the coarser chord screen.
        a,b,_=sandwich(x,y,limit,gamma,'bucket',stats)
        if a==b:
            return a,not stats.get('direct',False)
    from bucket_grid import localize
    resolved=localize(centered(x),centered(y),Fraction(limit),a,b)
    if resolved is not None:
        return resolved,True
    return matches(x,y,limit),False


def exact(text_runs,pattern_runs,limit=Fraction(9999,10000),gamma=Fraction(1,10000),mode='chord'):
    return exact_flag(text_runs,pattern_runs,limit,gamma,mode)[0]

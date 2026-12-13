"""Bucket the interior knot sums. Exact boundaries, integer moment products,
and range queries restricted to heavy buckets. No FFT roundoff."""
from bisect import bisect_left, bisect_right
from itertools import accumulate
from math import isqrt
from coarse_grid import multiply, cuts


def split(signal):
    border,interior=[],[]
    for i,a in signal.impulses():
        if 2<=i<signal.n:
            interior.append((i,a))
        else:
            border.append((i,a))
    return border,interior


def moments(i,a):
    return a,a*i,a*i*i,a*i*i*i


def plus(x,y):
    return tuple(a+b for a,b in zip(x,y))


def merge_pair(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return a*e,b*e+a*f,c*e+2*b*f+a*g,d*e+3*c*f+3*b*g+a*h


def basis(v,k):
    a,b,c,d=v
    return (k*k*k-k)*a-(3*k*k-1)*b+3*k*c-d


def table(events,h):
    rows=[[0]*(1+events[-1][0]//h) for _ in range(5)]
    for i,a in events:
        for row,v in zip(rows,(*moments(i,a),abs(a))):
            row[i//h]+=v
    return rows


def aggregate(X,Y,h):
    x,y=table(X,h),table(Y,h)
    mass=multiply(x[4],y[4])
    sums=[[0]*len(mass) for _ in range(4)]
    for j,weights in enumerate(((1,),(1,1),(1,2,1),(1,3,3,1))):
        for i,w in enumerate(weights):
            z=multiply(x[i],y[j-i])
            sums[j]=[a+w*b for a,b in zip(sums[j],z)]
    return list(accumulate(zip(*sums),plus,initial=(0,0,0,0))),mass


def query_builder(X,Y):
    if len(X)>len(Y):
        X,Y=Y,X
    ys=[i for i,_ in Y]
    p=list(accumulate((moments(i,a) for i,a in Y),plus,initial=(0,0,0,0)))
    w=list(accumulate((abs(a) for _,a in Y),initial=0))
    prepared=[(i,abs(a),moments(i,a)) for i,a in X]
    def query(k):
        A=(0,0,0,0); fee=0
        for i,a,v in prepared:
            j=bisect_left(ys,k-i)
            A=plus(A,merge_pair(v,p[j]))
            fee+=a*w[j]
        return A,fee
    return query


def buckets(x,y,gamma,stats,*,bins=None):
    W=y.n
    offset=W+1  # centered cubic is (k+W+1-i-j)^3 - (k+W+1-i-j)
    T=x.n-W+1
    L,X=split(x)
    H,Y=split(y.reverse())
    # All products involving at least one boundary are kept exactly.
    hard={}
    for a,b in ((L,H+Y),(X,H)):
        for i,u in a:
            for j,v in b:
                hard[i+j]=hard.get(i+j,0)+u*v
    loc=sorted(hard)
    boundary=list(accumulate((moments(i,hard[i]) for i in loc),plus,initial=(0,0,0,0)))
    R=len(x.ramps)+len(y.ramps)
    G=(gamma.denominator+gamma.numerator-1)//gamma.numerator
    B=1+isqrt(isqrt(R**3*G-1)) if bins is None else bins
    h=(W+B-1)//B
    stats.update(width=h,products=0,queries=0,heavy=0,depth=0,base_bins=0)
    zero=(0,0,0,0)
    if X and Y:
        sums,mass=aggregate(X,Y,h)
        stats['products']=11
        query=query_builder(X,Y)
    else:
        sums,mass=[zero],[]
    def fine(a,b,left,right,depth):
        stats['depth']=max(stats['depth'],depth)
        n=b-a
        # All events i+j < a have been included. Later ones have age at most n-1.
        err=(right[1]-left[1])*n*(n-1)*(n-2)
        if 8*G*err<=6*W**3:
            yield a,b,left[0],err
            return
        m=(a+b)//2
        center=query(m)
        stats['queries']+=1
        stats['heavy']+=1
        yield from fine(a,m,left,center,depth+1)
        yield from fine(m,b,center,right,depth+1)
    def coarse():
        for t in range(offset//h,(offset+T-1)//h+1):
            stats['base_bins']+=1
            a,b=max(offset,t*h),min(offset+T,(t+1)*h)
            err=sum(mass[max(0,t-1):t+1])*h*(h-1)*(h-2)
            if 8*G*err<=6*W**3:
                yield a,b,sums[min(t,len(sums)-1)],err
            else:
                stats['heavy']+=1
                stats['queries']+=2
                yield from fine(a,b,query(a),query(b),1)
    points=sorted(cuts(x,W)|{k-offset for k in loc if offset<k<offset+T})
    for start,stop,v,err in coarse():
        lo,hi=start-offset,stop-offset
        inside=points[bisect_right(points,lo):bisect_left(points,hi)]
        for end in inside+[hi]:
            c=plus(v,boundary[bisect_right(loc,lo+offset)])
            def read(k,c=c):
                return basis(c,k+offset)
            yield lo,end,read,err,6
            lo=end


def unresolved(exact,possible):
    """Intervals in possible minus exact, assuming sorted, disjoint subranges."""
    it=iter(exact)
    known=next(it,None)
    for lo,hi in possible:
        while known is not None and known[0]<=hi:
            if lo<known[0]:
                yield lo,known[0]-1
            lo=known[1]+1
            known=next(it,None)
        if lo<=hi:
            yield lo,hi


def localize(x,y,limit,yes,maybe,cap=None,stats=None):
    """Only re-evaluate undecided intervals. Each query scans one input.
    Abort to the direct solver if this becomes more costly than enumeration.
    """
    from coarse_grid import classify
    from ramp_match import append_interval
    W=y.n
    if cap is None:
        cap=2*max(len(x.ramps),len(y.ramps))
    full=query_builder(x.impulses(),y.reverse().impulses())
    cache={}
    def get(k):
        if k not in cache:
            if len(cache)>=cap:
                raise OverflowError
            cache[k]=full(k)
        return cache[k]
    points=sorted(cuts(x,W))
    def visit(a,b):
        # Direct evaluation at a singleton is exact (cubic vanishes at zero).
        base,_=get(a+W+1)
        size=b-a
        if size<=2:
            error=0
        else:
            # Full weights, including endpoint impulses. This applies without
            # requiring a separate split at any convolution event.
            error=(full_weight(b+W+1)-full_weight(a+W+1))*size*(size-1)*(size-2)
        def pieces():
            lo=a
            for hi in points[bisect_right(points,a):bisect_left(points,b)]+[b]:
                yield lo,hi,lambda k:basis(base,k+W+1),error,6
                lo=hi
        sure,possible,_=classify(x,y,limit,pieces(),a,b)
        confirmed.extend(sure)
        for lo,end in unresolved(sure,possible):
            hi=end+1
            if lo==a and hi==b:
                mid=(a+b)//2
                assert a<mid<b
                todo.extend([(a,mid),(mid,b)])
            else:
                todo.append((lo,hi))
    def full_weight(k):
        return get(k)[1]
    confirmed=list(yes)
    todo=[(a,b+1) for a,b in unresolved(yes,maybe)]
    try:
        while todo:
            visit(*todo.pop())
    except OverflowError:
        return None
    if stats is not None:
        stats['prefix_queries']=len(cache)
    out=[]
    for a,b in sorted(confirmed):
        append_interval(out,a,b)
    return out

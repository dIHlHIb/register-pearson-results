"""Adaptive power-of-two buckets with auditable collision budgets.

The seed affects work and bracket tightness, never the correctness of the
brackets. A sufficiently wide final pass is exact, even with adversarial draws.
"""
from bisect import bisect_left,bisect_right
from itertools import accumulate,product
from math import isqrt
from random import SystemRandom
from bucket_grid import split,moments,merge_pair,basis,plus,aggregate
from coarse_grid import cuts,multiply


def pow2(n):
    return 1 << (max(n,1)-1).bit_length()


def arrays(events,h,slots,D,a):
    data=[[[0]*slots for _ in range(5)] for _ in range(2)]
    for i,w in events:
        p,r=divmod(i,h)
        bit,r=divmod(r,h//2)
        z=(p*a//D)%slots
        for row,value in zip(data[bit],(*moments(r,w),abs(w))):
            row[z]+=value
    return data


def sketch(X,Y,h,slots,D,a):
    A,B=arrays(X,h,slots,D,a),arrays(Y,h,slots,D,a)
    mass={}; poly={}
    for b,c in product(range(2),repeat=2):
        x,y=A[b],B[c]
        mass[b,c]=multiply(x[4],y[4])
        if b==c:
            powers=[]
            for j,weights in enumerate(((1,),(1,1),(1,2,1),(1,3,3,1))):
                u=[0]*(2*slots-1)
                for i,w in enumerate(weights):
                    t=multiply(x[i],y[j-i])
                    u=[v+w*z for v,z in zip(u,t)]
                powers.append(u)
            poly[b]=powers
    def read(v,t):
        if t<0:
            return 0
        j=(t*a//D)%slots
        total=v[j]+(v[j+slots] if j+1<slots else 0)
        if D!=1:
            j=(j-1)%slots
            total+=v[j]+(v[j+slots] if j+1<slots else 0)
        return total
    def lookup(t):
        # Each child diagonal belongs to one of these eight routes.
        groups=[0]*4
        total=0
        for delta,b,c in product(range(2),repeat=3):
            w=read(mass[b,c],t-delta)
            total+=w
            z=2-2*delta+b+c
            if z:
                groups[z-1]+=w
        correction=[]
        for bit in (0,1):
            # Left child drops 11 from diagonal t-1. Right child adds 00 from t.
            p=1-bit
            local=tuple(read(v,t-p) for v in poly[p])
            correction.append(merge_pair(moments(t*h,2*bit-1),local))
        return total,(groups[0]+groups[1],groups[1]+groups[2]),correction
    return lookup


def refine(todo,X,Y,h,W,G,level,B,rng,stats,start_slots=None,mult=1):
    # Parent sums and targets are all strictly below Q. At D=1 no aliasing
    # and no carry remain. Doubling reaches the final exact table in finitely
    # many attempts. The previous upper-minus-lower error is carried forward.
    Q=pow2(2+max(max(z[0] for z in todo),X[-1][0]//h+Y[-1][0]//h))
    slots=min(Q,pow2(max(2,start_slots or 4*B)))
    pending=todo
    trials=0
    while pending:
        D=Q//slots
        a=1 if D==1 else 2*rng.randrange(Q//2)+1
        lookup=sketch(X,Y,h,slots,D,a)
        stats['products']+=24
        stats['passes']+=1
        stats['max_slots']=max(stats['max_slots'],slots)
        stats['hashed_passes']+=int(D!=1)
        again=[]
        for t,v,E,lb,ub in pending:
            total,children,correction=lookup(t)
            delta=total-lb
            assert delta>=0
            if 64*G*h**3*delta*(1<<level)>mult*W**3:
                assert D>1
                again.append((t,v,E,lb,ub))
                stats['retries']+=1
                continue
            stats['accepted_slack']+=delta
            for bit,w in enumerate(children):
                yield 2*t+bit,plus(v,correction[bit]),E+h**3*delta,max(0,w-delta),w
        if not again:
            break
        pending=again
        trials+=1
        if slots<16384*B or trials>=3+len(todo).bit_length():
            trials=0
            slots=min(Q,2*slots)


def dyadic(x,y,gamma,stats,*,rng=None,bins=None,start_slots=None,adaptive=False):
    W=y.n
    offset=W+1
    stop=x.n+2
    G=(gamma.denominator+gamma.numerator-1)//gamma.numerator
    R=1+isqrt(4*len(x.ramps)*len(y.ramps)-1)
    B=1+isqrt(isqrt(16*R*R*G-1)) if bins is None else bins
    h=pow2((W+B-1)//B)
    rng=SystemRandom() if rng is None else rng
    L,X=split(x)
    H,Y=split(y.reverse())
    mult=1
    if adaptive:
        # Adaptive mode replaces G/W^3 with B^4/(4*A*W^3), where A is
        # the product of the two total interior absolute masses.
        mult=4*max(1,sum(abs(a) for i,a in X)*sum(abs(a) for i,a in Y))
        G=B**4
    stats.update(products=0,passes=0,hashed_passes=0,max_slots=0,retries=0,
                 accepted_slack=0,heavy=0,depth=0,width=h,B=B)
    border={}
    for F,J in ((L,H+Y),(X,H)):
        for i,u in F:
            for j,v in J:
                border[i+j]=border.get(i+j,0)+u*v
    loc=sorted(border)
    boundary=list(accumulate((moments(i,border[i]) for i in loc),plus,initial=(0,0,0,0)))
    zero=(0,0,0,0)
    if X and Y:
        sums,mass=aggregate(X,Y,h)
        stats['products']=11
    else:
        sums,mass=[zero],[]
    pending=[]
    for t in range(offset//h,(stop-1)//h+1):
        w=sum(mass[max(0,t-1):t+1])
        pending.append((t,sums[min(t,len(sums)-1)],0,w,w))
    leaves=[]
    level=0
    while pending:
        todo=[]
        for t,v,E,lb,ub in pending:
            a,b=max(offset,t*h),min(stop,(t+1)*h)
            if a>=b:
                continue
            assert 0<=lb<=ub and 32*G*E<=mult*W**3
            err=ub*h*(h-1)*(h-2)
            if 16*G*err<=6*mult*W**3:
                leaves.append((a-offset,b-offset,v,E+err))
            else:
                todo.append((t,v,E,lb,ub))
        if not todo:
            break
        stats['heavy']+=len(todo)
        pending=list(refine(todo,X,Y,h,W,G,level,B,rng,stats,start_slots,mult))
        level+=1
        stats['depth']=level
        h//=2
    points=sorted(cuts(x,W)|{k-offset for k in loc if offset<k<stop})
    stats['leaves']=len(leaves)
    for lo,hi,v,err in sorted(leaves):
        inside=points[bisect_right(points,lo):bisect_left(points,hi)]
        for end in inside+[hi]:
            c=plus(v,boundary[bisect_right(loc,lo+offset)])
            def read(k,c=c):
                return basis(c,k+offset)
            yield lo,end,read,err,6
            lo=end


"""Compare integer feasibility with point enumeration, including thin strips."""
from integer_cell import feasible,cost,dot
from random import Random
from itertools import product
from math import gcd
from fractions import Fraction
from ramp_match import Signal, matches, cubic_matches
from step_sweep import match_steps, impulses, profile, shifted_dot, report
from drift_match import switches
import json


def check_solver():
    rng=Random(36743)
    yes=0
    for k in range(3200):
        a,b,c,d,e,f=[rng.randint(-17,17) for _ in range(6)]
        l,r=rng.randint(-11,3),rng.randint(-11,3)
        h,s=l+rng.randrange(18),r+rng.randrange(18)
        box=(l,h,r,s)
        if k%3==0:
            c=d=0
        u,v=rng.randrange(l,h+1),rng.randrange(r,s+1)
        e,f=-a*u-b*v+e,-c*u-d*v+f
        q=(a*a+c*c,2*(a*b+c*d),b*b+d*d,2*(a*e+c*f),2*(b*e+d*f),e*e+f*f-rng.randrange(-8,500))
        if k%5==0:
            q=(*q[:3],q[3]+rng.randrange(-12,13),q[4],q[5])
        g=tuple(rng.randint(-10,10) for _ in range(3)) if k%2 else (0,0,0)
        ans=feasible(box,q,g)
        truth=[p for p in product(range(l,h+1),range(r,s+1)) if cost(q,p)<=0 and dot(g,p)+g[2]>=0]
        assert (ans in truth if truth else ans is None), (box,q,g,truth,ans)
        yes+=int(bool(truth))
    for j in range(1,75):
        a,b=2**j+1,3**j+2
        a//=gcd(a,b)
        x,y=b//2,a//2
        d=a*x+b*y
        q=(a*a,2*a*b,b*b,-2*a*d,-2*b*d,d*d)
        assert feasible((0,b-1,0,a-1),q,(0,0,0))==(x,y)
        assert feasible((0,b-1,0,a-1),q,(1,0,-x-1)) is None
    return dict(boxes=3200,nonempty=yes,thin=148)


def check_cells():
    rng=Random(151324)
    tested=0
    for k in range(1200):
        # Matrices need not come from waveforms. Ensure X>0 at all points.
        p=rng.randrange(2,19)
        n=rng.randint(3*p,23*p)
        left=rng.randrange(p)
        w=rng.randint(1,p-left)
        c,d,e=[rng.randrange(-25,26) for _ in range(3)]
        s,m,b=[rng.randrange(-3,4) for _ in range(3)]
        g,h=[rng.randrange(-7,8) for _ in range(2)]
        f=max((s+m*j+b*t)**2-g*j-h*t for j in (0,n//p) for t in (0,w))+rng.randrange(1,6)
        z=rng.randrange(30)
        q=rng.randrange(1,8)
        neg=bool(k%2)
        if neg and not z:
            z=1
        ans=[]
        switches(ans,left,w,n,p,(c,d,e),(s,m,b),(f,g,h),q*q,z,neg,report)
        def bit(j,t):
            u=c+d*j+e*t
            v=f+j*g+t*h-(s+j*m+t*b)**2
            return (u<=0 and (q*u)**2>=z*v) if neg else (u>0 and (q*u)**2>z*v)
        ref=[j*p+left+t+1 for j in range(n//p+1) for t in range(w) if
             j*p+left+t<n and bit(j,t)!=bit(j,t+1)]
        assert sorted(ans)==ref
        tested+=len(ref)
    return tested


def check_signals():
    rng=Random(87563)
    drifting=starts=0
    for k in range(600):
        p=rng.randrange(1,11)
        n=rng.randrange(4*p,10*p)
        bands=rng.randrange(2,6)
        y=[(n,rng.randrange(-5,6),0) for _ in range(bands)]
        x=[]
        for b in range(bands+1):
            sub=[rng.randrange(-4,5) for _ in range(p)]
            x.extend((1,sub[i%p],0) for i in range(n))
        a,b=Signal(x),Signal(y)
        period,delta=profile(a,b,impulses(a),impulses(b,True),shifted_dot(a,b,0),*a.prefix(b.n))
        assert period and p%period==0
        if any(delta) and len({v for _,v,_ in y})>1:
            drifting+=1
        cut=Fraction(rng.randrange(-10,11),10)
        ref=cubic_matches(a,b,cut)
        assert matches(x,y,cut)==ref
        if len({v for _,v,_ in y})>1:
            s=b.sums[-1]
            lit=match_steps(a,b,cut.denominator**2,cut.numerator**2,s,b.n*b.squares[-1]-s*s,cut<0,False)
            if cut<0:
                from ramp_match import complement
                lit=complement(lit,n)
            assert ref==lit
        starts+=n+1
    return drifting,starts


def large():
    from trillion import construct
    from pwl_variance import append_interval
    P,W,L=2**32,10**18,10**16
    x,y,tau,_=construct(256,256,W,L,32768,16384,P)
    x=[(k,16384 if i<510 and a==32768 else a,0) for i,(k,a,_) in enumerate(x)]
    u,v=Signal(x),Signal(y)
    p,drift=profile(u,v,impulses(u),impulses(v,True),shifted_dot(u,v,0),*u.prefix(W))
    assert p==P and drift==(0,16384,805306368)
    Y=W*(2*L+512*16384**2+2*833549**2)
    answer=[]
    counts={}
    for j in range(256):
        f=2*(L+2**40)+(255-j)*16384**2+(j+1)*32768**2
        s=(255-j)*16384+(j+1)*32768
        X=W*f-s*s
        def hit(sign):
            return (10000*W*(2*L+sign*32768*16384))**2>9999**2*X*Y
        key=''.join(str(int(hit(i))) for i in (1,0,-1))
        counts[key]=counts.get(key,0)+1
        for t in range(512):
            if hit(1-2*(t%2)):
                append_interval(answer,j*P+t,j*P+t)
        if hit(0):
            append_interval(answer,j*P+512,(j+1)*P-1)
    assert matches(x,y,tau)==answer and len(answer)==768
    assert len(x)==1026 and len(y)==520
    return dict(period=p,drift=drift,counts=counts,intervals=len(answer))


if __name__=='__main__':
    res=check_solver()
    res['cells']=1200
    res['switches']=check_cells()
    res['signals']=600
    res['drifting'],res['starts']=check_signals()
    res['large']=large()
    print(json.dumps(res,indent=2))

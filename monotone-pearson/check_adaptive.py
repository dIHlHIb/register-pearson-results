"""Direct integer oracle on arbitrary signed and discontinuous runs."""
from fractions import Fraction
from random import Random
import json
from adaptive_grid import auto
from ramp_match import Signal, matches
from dyadic_grid import dyadic
from check_grid import values
from coarse_grid import classify
from check_certified import points


def wave(rng,n):
    cuts=sorted(rng.sample(range(1,n),rng.randrange(min(18,n))))+[n]
    x=0
    amp=rng.choice([1,1,10**21])
    u=amp*rng.randrange(-10,11)
    for j in cuts:
        a=amp*rng.randrange(-9,10)
        if rng.randrange(5)==0:
            u+=amp*rng.randrange(-60,61)
        yield j-x,u,a
        u+=(j-x)*a
        x=j


def check():
    rng=Random(90147)
    counts={k:0 for k in ('cases','windows','tested_radii','constant_windows','ties',
        'mixed','multislab','repeated','fallback','local','retries','strict_promise')}
    special=[([(49,-2,0),(55,-2,1),(64,0,0)],[(12,0,0),(52,-1,1)],Fraction(0)),
             ([(25,0,1),(15,0,-1)],[(20,0,1)],Fraction(1)),
             ([(128,0,0)],[(64,1,1)],Fraction(0)),
             ([(45,7,1)],[(1,4,0)],Fraction(0))]
    for j in range(310):
        W=rng.randint(2,119)
        N=rng.randint(W,2*W if j%4 else 5*W)
        special.append((list(wave(rng,N)),list(wave(rng,W)),
            rng.choice([Fraction(0),Fraction(1,7),Fraction(5,8),Fraction(999,1000)])))
    for a,b,lim in special:
        x,y=Signal(a),Signal(b)
        U,V=values(x),values(y)
        W=y.n; p,q=lim.numerator,lim.denominator
        Y=W*sum(t*t for t in V)-sum(V)**2
        ref=set()
        dots=[]; C=[]; energy=[]
        for i in range(x.n-W+1):
            u=U[i:i+W]
            dot=sum(z*w for z,w in zip(u,V))
            c=W*dot-sum(u)*sum(V)
            X=W*sum(z*z for z in u)-sum(u)**2
            if X*Y==0:
                counts['constant_windows']+=1
            elif c>=0 and (q*c)**2==p*p*X*Y:
                counts['ties']+=1
            if c>0 and (q*c)**2>p*p*X*Y:
                ref.add(i)
            dots.append(dot); C.append(c); energy.append(X*Y)
        counts['cases']+=1; counts['windows']+=len(dots)
        counts['mixed']+=0<len(ref)<len(dots)
        assert points(matches(a,b,lim))==ref
        for cap in [0,32]:
            stats={}
            got,flag=auto(a,b,lim,rng=rng,stats=stats,local_cap=cap)
            assert points(got)==ref and got==matches(a,b,lim)
            if cap==32:
                counts['local']+=stats['local']
                counts['multislab']+=stats['slabs']>1
                counts['fallback']+=int(not flag)
            else:
                counts['repeated']+=stats['rounds']>stats['slabs']
        if x.n<=2*W and W>1:
            # Force a too-coarse starting grid. Verify every scaled dot.
            stats={}
            B=rng.choice([1,2,4,8])
            seg=list(dyadic(x,y,Fraction(1),stats,bins=B,adaptive=True,start_slots=2,rng=rng))
            counts['retries']+=stats['retries']
            ax=sum(abs(w) for i,w in x.impulses() if 2<=i<x.n)
            ay=sum(abs(w) for i,w in y.reverse().impulses() if 2<=i<y.n)
            for lo,hi,read,err,scale in seg:
                assert 8*err*B**4<=13*ax*ay*W**3
                for i in range(lo,hi):
                    counts['tested_radii']+=1
                    assert abs(dots[i]*scale-read(i))<=err
            yes,maybe,_=classify(x,y,lim,seg,mask=True)
            assert points(yes)<=ref<=points(maybe)
            # |C - p/q sqrt(XY)| >= S W^4/B^4, using squared integers.
            z=ax*ay*W**4*q
            def separated(c,e):
                l=q*c*B**4
                t=e*(p*B**4)**2
                return not e or (l>=z and (l-z)**2>=t) or l+z<=0 or (l+z)**2<=t
            if all(separated(c,e) for c,e in zip(C,energy)):
                assert yes==maybe
                counts['strict_promise']+=1
    assert all(counts.values()),counts
    return counts

if __name__=='__main__':
    print(json.dumps(check(),indent=2))

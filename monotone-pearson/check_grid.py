"""Direct oracle over every sample, every window and both grid algorithms."""
import json
from fractions import Fraction
from random import Random
from coarse_grid import multiply,centered,chords,classify,sandwich,exact
from bucket_grid import buckets
from dyadic_grid import dyadic
from ramp_match import matches, Signal
from check_certified import points


def runs(rng,n,count):
    cuts=sorted(rng.sample(range(1,n),count-1))+[n]
    level=rng.randint(-10**25,10**25)
    a=0
    ramps=[]
    for b in cuts:
        step=rng.randint(3,5)
        ramps.append((b-a,level,step))
        level+=(b-a-1)*step+rng.randint(3,5)
        a=b
    return ramps


def values(x):
    return [a+i*d for n,a,d in x.ramps for i in range(n)]


def collision_oracle():
    # The dense clusters interact near a valid window. The single remote
    # impulses in both waveforms create a small, admissible false collision.
    def cluster(n,d,z,step):
        a=step; p=0; u=0; out=[]
        for i in [d*256+2*i for i in range(1,41)]+[z*256]:
            out.append((i-1-p,u,a))
            u+=a*(i-1-p)
            p=i-1
            if i==z*256:
                a+=1
            else:
                a+=2 if a==step else -2
        out.append((n-p,u,a))
        return Signal(out)
    x=centered(cluster(3072,5,9,3).ramps)
    y=centered(cluster(2048,4,5,-5).reverse().ramps)
    a,b=values(x),values(y)
    truth=[sum(u*v for u,v in zip(a[k:],b)) for k in range(1025)]
    stats={}
    segments=list(dyadic(x,y,Fraction(1,2),stats,rng=Random(0),bins=8,start_slots=8))
    assert stats['accepted_slack']>0 and stats['retries']>0
    last=0
    for lo,hi,read,err,scale in segments:
        assert lo==last<hi
        for k in range(lo,hi):
            assert abs(truth[k]*scale-read(k))<=err
        last=hi
    assert last==1025
    stats['windows']=last
    return stats


def check():
    rng=Random(92163)
    for _ in range(180):
        a,b=([rng.randint(-10**18,10**18) for i in range(rng.randrange(1,80))] for j in range(2))
        result=[0]*(len(a)+len(b)-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                result[i+j]+=u*v
        assert multiply(a,b)==result
    assert multiply([-9,-9],[1,2])==[-9,-27,-18]
    assert multiply([0]*3,[-1,0])==[0]*4
    totals={method:dict(windows=0,nonzero=0,unique=0,nonempty=0,heavy=0)
            for method in ('chord','bucket','refine','dyadic','stress')}
    cases=120
    for _ in range(cases):
        W=rng.randrange(2,152)
        N=W+rng.randrange(W+1)
        a=runs(rng,N,rng.randint(1,min(N,26)))
        b=runs(rng,W,rng.randint(1,min(W,20)))
        x,y=centered(a),centered(b)
        u,v=values(x),values(y)
        truth=[sum(p*q for p,q in zip(u[k:],v)) for k in range(N-W+1)]
        gamma=rng.choice([Fraction(1,2),Fraction(1,100),Fraction(3,10000),Fraction(1,10**9)])
        cutoff=rng.choice([Fraction(9999,10000),Fraction(999,1000),Fraction(99,100),Fraction(1,2)])
        reference=set()
        sy=sum(v); Y=W*sum(j*j for j in v)-sy**2
        for k,dot in enumerate(truth):
            w=u[k:k+W]; sx=sum(w)
            Z=W*dot-sx*sy
            if Z>0 and (cutoff.denominator*Z)**2>cutoff.numerator**2*(W*sum(j*j for j in w)-sx**2)*Y:
                reference.add(k)
        assert reference==points(matches(a,b,cutoff))
        for mode,d in totals.items():
            stats={}
            if mode=='chord':
                segments=list(chords(x,y,gamma,stats))
            elif mode in ('dyadic','stress'):
                opts=dict(bins=1,start_slots=2) if mode=='stress' else {}
                segments=list(dyadic(x,y,gamma,stats,rng=Random(277+W),**opts))
                for key in ['retries','passes','hashed_passes','accepted_slack']:
                    d[key]=d.get(key,0)+stats[key]
                d['depth']=max(d.get('depth',0),stats['depth'])
            elif mode=='refine':
                segments=list(buckets(x,y,gamma,stats,bins=1))
            else:
                segments=list(buckets(x,y,gamma,stats))
            for lo,hi,read,err,scale in segments:
                for k in range(lo,hi):
                    delta=abs(scale*truth[k]-read(k))
                    assert delta<=err,(mode,W,k,delta,err)
                    assert 2*err*W*12<gamma*scale*9*W**2*(W**2-1)
                    d['windows']+=1
                    d['nonzero']+=int(delta!=0)
            lower,upper,_=classify(x,y,cutoff,segments)
            assert points(lower)<=reference<=points(upper)
            d['unique']+=int(lower==upper)
            d['nonempty']+=int(lower==upper and bool(reference))
            d['heavy']+=stats.get('heavy',0)
            if mode not in ('refine','stress'):
                assert points(exact(a,b,cutoff,gamma,mode))==reference
    assert totals['stress']['retries']>0
    assert totals['refine']['heavy']>0
    assert totals['bucket']['nonzero']>0
    return dict(profiles=cases,signed_products=182,methods=totals,collision_case=collision_oracle())


if __name__=='__main__':
    print(json.dumps(check(),indent=2))

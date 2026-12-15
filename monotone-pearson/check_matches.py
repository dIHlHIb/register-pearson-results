"""Independent integer comparisons for compressed Pearson and two reductions."""
from random import Random
import csv,json
from fractions import Fraction
from itertools import product
from math import isqrt
from monotone_ov import encode,tiny
from monotone_sum import energy, reduce_sum, CUT, fill, signal
from ramp_match import Signal, dot_at, pieces, matches


def dense(x):
    return [a+i*b for n,a,b in x for i in range(n)]


def direct(text,pat,limit):
    # Pair differences avoid prefix identities, divisions and square roots.
    def contrast(x):
        return [u-v for i,u in enumerate(x) for v in x[:i]]
    y=contrast(pat)
    yy=sum(v*v for v in y)
    out=[]
    for j in range(len(text)-len(pat)+1):
        x=contrast(text[j:j+len(pat)])
        xx=sum(u*u for u in x)
        xy=sum(u*v for u,v in zip(x,y))
        left,right=xy**2*limit.denominator**2,xx*yy*limit.numerator**2
        if xx and yy and ((xy>0 and left>right) if limit>=0 else (xy>=0 or left<right)):
            if out and j==out[-1][1]+1:
                out[-1]=(out[-1][0],j)
            else:
                out.append((j,j))
    return out


def check_dense():
    rng=Random(91284)
    tests=shifts=dots=0
    def runs(m):
        dc=rng.choice([0,7,-13,10**36,-10**36])
        return [(rng.randint(1,7),dc+rng.randint(-6,6),rng.randint(-4,4)) for _ in range(m)]
    for _ in range(350):
        a=runs(rng.randint(4,8))
        b=runs(rng.randint(1,3))
        x,y=map(dense,(a,b))
        if len(y)>len(x):
            continue
        cursor=0
        for lo,hi,c in pieces(Signal(a),Signal(b)):
            assert lo==cursor and hi>lo
            for s in range(lo,hi):
                assert dot_at(c,s+len(y)-1)==sum(x[s+i]*v for i,v in enumerate(y))
                dots+=1
            cursor=hi
        assert cursor==len(x)-len(y)+1
        for p in [Fraction(0),Fraction(1,2),Fraction(3,4),CUT,Fraction(1)]:
            assert direct(x,y,p)==matches(a,b,p)
            tests+=1
            shifts+=cursor
    # Exact 1/2, one-unit perturbation, undefined, negative and perfect cases.
    for x in product([-1,0,1],repeat=3):
        for y in product([-1,0,1],repeat=3):
            p=Fraction(1,2)
            assert direct(x,y,p)==matches([(1,z,0) for z in x],[(1,z,0) for z in y],p)
            tests+=1
            shifts+=1
    return dict(profiles=tests,window_tests=shifts,independent_dot_products=dots)


def slopes(xs):
    prev=None
    for l,a,d in xs:
        assert l>0 and d in (3,4,5)
        if prev is not None:
            assert a-prev in (3,4,5)
        prev=a+d*(l-1)


def check_packets():
    cases=0
    for h in range(1,40):
        u=[v-(1+4*i) for i,v in enumerate(dense(signal(8*h,[(0,h)])))]
        assert sum(u)==sum(i*v for i,v in enumerate(u))==0
        assert sum(v*v for v in u)==energy(h)
        for d in range(1,len(u)+2):
            assert 2*sum(a*b for a,b in zip(u,u[d:]))+h<=2*energy(h)
            cases+=1
    for val in [1,14,80,21855,10**16,10**55,10**100]:
        t=list(fill(4*val))
        assert sum(map(energy,t))==4*val and sum(t)<=2*t[0]+21856
    return cases


def check_ov():
    rng=Random(448)
    count=total=0
    def trial(A,B):
        nonlocal count,total
        x,y,step=encode(A,B)
        slopes(x);slopes(y)
        intervals=matches(x,y,CUT)
        wanted=[(i*len(B)+j)*step for i,row in enumerate(A) for j,col in enumerate(B)
                if not any(u and v for u,v in zip(row,col))]
        assert intervals==[(s,s) for s in wanted],(A,B,intervals,wanted)
        total+=len(A)*len(B)
        count+=1
        return x,y,wanted
    x,y,where=trial(*tiny())
    for name,rows in [('text',x),('pattern',y),('starts',[(s+1,s+1) for s in where])]:
        with open('ov_'+name+'.csv') as f:
            assert [tuple(map(int,row)) for row in csv.reader(f)]==rows
    for a,b in product(product(range(2),repeat=2),repeat=2):
        trial([a],[b])
    for i in range(16):
        d=rng.randrange(1,6)
        def rows():
            return [[rng.randrange(2) for _ in range(d)] for _ in range(rng.randrange(1,5))]
        trial(rows(),rows())
    trial([[0]]*5,[[0]]*7)
    trial([[1]]*4,[[1]]*5)
    return dict(instances=count,pairs=total,example_text=sum(l for l,_,_ in x),
                example_pattern=sum(l for l,_,_ in y),example_starts=where)


def check_three():
    rng=Random(499)
    for i in range(10):
        A,B,C=[set(rng.sample(range(10),rng.randrange(1,5))) for _ in range(3)]
        x,y,s=reduce_sum(A,B,C)
        slopes(x);slopes(y)
        want=sorted(C & {a+b for a in A for b in B})
        assert matches(x,y,CUT)==[(s*c,s*c) for c in want]
    return 10


if __name__=='__main__':
    result=dict(dense=check_dense(),packet_offsets=check_packets(),ov=check_ov(),
                three=check_three())
    huge=matches([(10**12,7,4)],[(10**9+1,5,3)])
    assert huge==[(0,10**12-10**9-1)]
    result['trillion']=huge
    print(json.dumps(result,indent=2))

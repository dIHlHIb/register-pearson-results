"""Unpriced certificates for disagreement two sites apart in the interior.
No word-game solver, optimization package or text partition is required.
"""
from fractions import Fraction as F
from math import lcm
from itertools import product
import json

# Each filter may be used on a subword, its reversal or complement.
FIXED = {
    '0001010': (-40,-123,0,277,-163,83,-34),
    '0001011': (-29,-102,-124,273,-105,44,43),
    '0010100': (-2,-2,5,-2,5,-2,-2),
    '0010101': (-133,-128,230,-63,78,-36,52),
    '0010110': (-3,-3,4,-3,4,4,-3),
    '0011100': (-23,-249,303,0,117,-63,-85),
    '0011110': (-31,-190,141,76,24,179,-199),
    '0100001': (-176,418,-189,-80,-85,-21,133),
    '0101001': (-24,38,-57,163,-220,-59,159),
    '0110110': (-39,45,179,-336,165,31,-45),
    '0111110': (-229,138,57,41,53,131,-191),
    '0000010': (-11,-29,-59,-126,-164,600,-211),
    '0000011': (-37,-24,-70,0,-420,433,118),
    '01100': (-4,5,3,-3,-1),
    '0001110': (-13,-18,-282,220,141,239,-287),
    '0001111': (-37,-88,-374,416,21,31,31),
    '0101101': (-92,34,-137,167,151,-131,8),
    '1101101': (31,126,-329,150,53,-31,0),
    '0101110': (-167,178,-132,65,117,0,-61),
    '0101111': (-116,181,-244,27,109,39,4),
    '0110111': (-77,51,116,-343,140,54,59),
    '0011101': (-114,-120,71,101,200,-353,215),
    '1101111': (31,96,-360,125,54,23,31),
}


def variants(w):
    c = w.translate(str.maketrans('01','10'))
    return {w,c,w[::-1],c[::-1]}


def valid(w,f,d):
    assert len(f)==len(w) and sum(f)==0
    assert sum(z for z in f if z>0)==d>0
    assert all(v>=0 if b=='1' else v<=0 for b,v in zip(w,f))


def proof(w,f,g,d,u,y,T):
    """Certificate with contrast (f+p*g)/d, p and p² replaced by u,y."""
    h = len(w)-1
    N = 1<<h
    k = lcm(u.denominator,y.denominator,T.denominator)
    U,Y = int(k*u),int(k*y)
    den = k*d*d
    scale = lcm(*(n*max(1,n*n-1) for n in range(1,23)))
    target = int(T*den)
    assert target==T*den
    def fields(a):
        return [sum(t*((x>>j)&1) for j,t in enumerate(a)) for x in range(2*N)]
    F0,F1 = fields(f),fields(g)
    def sq(a,b):
        return k*a*a+2*U*a*b+Y*b*b
    def moments(x,n):
        s=t=a=b=0
        for j in range(n):
            i = (x>>j)%(2*N)
            s += F0[i]
            t += F1[i]
            a += (2*j+1-n)*F0[i]
            b += (2*j+1-n)*F1[i]
        return s,t,a,b
    def row(x,n):
        s,t,a,b = moments(x,n)
        r = max(1,n*n-1)
        return x%N,x>>n,r*sq(s,t)+3*sq(a,b),n*r
    # Every template length below h is enumerated directly.
    edges = {}
    def put(x,n):
        i,j,r,v = row(x,n)
        assert scale%v==0
        c = (scale//v)*r-scale*target
        if (i,j) not in edges or c>edges[i,j]:
            edges[i,j] = c
    for n in range(1,h):
        for x in range(N<<n):
            put(x,n)
    # For each start and end, use both homogeneous interiors.
    tails = []
    for i,j,z in product(range(N),range(N),range(2)):
        def field(n):
            return i+(j<<n)+z*((1<<n)-N)
        s,t,a,b = moments(field(h),h)
        ss,tt,A,B = moments(field(h+1),h+1)
        assert (s,t)==(ss,tt)
        v,w1 = A-a,B-b
        r = sq(s,t)
        for n in range(h,23):
            m = n-h
            val = (n*n-1)*r+3*sq(a+m*v,b+m*w1)
            mult = n*(n*n-1)
            assert scale%mult==0
            c = (scale//mult)*val-scale*target
            if (i,j) not in edges or c>edges[i,j]:
                edges[i,j] = c
        tails.append((i,j,r,a,b,v,w1))
    pi = [0]*N
    for _ in range(N):
        changed = False
        for (i,j),cost in edges.items():
            if pi[j]<pi[i]+cost:
                changed = True
                pi[j] = pi[i]+cost
        if not changed:
            break
    assert all(pi[i]+c<=pi[j] for (i,j),c in edges.items()), (w,u,T,'cycle')
    steps = 0
    for i,j,r,a,b,v,w1 in tails:
        fee = target*scale+pi[j]-pi[i]
        def slack(n):
            return (n*n-1)*(n*fee-r*scale)-3*scale*sq(a+(n-h)*v,b+(n-h)*w1)
        A,B,C,D = (slack(n) for n in range(23,27))
        e1,e2,e3 = B-A,C-2*B+A,D-3*C+3*B-A
        assert e3==6*fee and fee>=0
        it = 0
        while True:
            assert A>=0,(w,u,i,j,'tail')
            if e1>=0 and e2>=0:
                break
            A,e1,e2 = A+e1,e1+e2,e2+e3
            it += 1
            assert it<100
        steps = max(steps,it)
    return dict(word=w,constant=f,linear=g,divisor=d,u=str(u),y=str(y),
                T=str(T),unit=scale*den,potential=pi,
                span=str(F(max(pi)-min(pi),scale*den)),
                short=N*(N-2),tails=len(tails),extra=steps)


def constant(w,f,T=F(6,5)):
    d = sum(max(z,0) for z in f)
    valid(w,f,d)
    return proof(w,f,(0,)*len(f),d,F(),F(),T)


def pulse(p):
    y = (14*p-3)/3
    a = (-42,0,-703,1000,-255)
    b = (0,-1000,1000,0,0)
    valid('00010',[s+p*t for s,t in zip(a,b)],1000)
    return proof('00010',a,b,1000,p,y,2*(1-2*p+y))


def labels(n):
    return {y[i:i+n] for y in ('0001'*4,'1110'*4) for i in range(4)}, {
        (y*6)[:n] for y in ('01','10')}


def catalogue():
    excluded = {w:sorted(variants(w)) for w in FIXED}
    def witness(x):
        return next((w for w,V in excluded.items() if any(v in x for v in V)),None)
    pulses,alternating = labels(7)
    end = {b*7 for b in '01'} | variants('0000001')
    words = [''.join(z) for z in product('01',repeat=7)]
    free = {x for x in words if witness(x) is None}
    assert free==pulses|alternating|end
    from pathlib import Path
    import re
    source = Path(__file__).with_name("BulkPeriod.lean").read_text()
    table, = re.findall(r'\[([0-9,]+)\]\.contains code',source)
    assert list(map(int,table.split(',')))==sorted(int(s,2) for s in free)
    assert all(any(t in w for t in variants('00010')) for w in pulses)
    for kind in pulses,alternating:
        for w in kind:
            assert {b for b in '01' if w[1:]+b in free}=={w[3]}
            assert {b for b in '01' if b+w[:-1] in free}=={w[3]}
    return dict(allowed=sorted(free),excluded={x:witness(x) for x in words if x not in free})


def main():
    records = [constant(w,f) for w,f in FIXED.items()]
    assert max(F(t['span']) for t in records)<=F(4,5)
    l,r = F(22514,100000),F(22516,100000)
    root = lambda p: 3*p*p-14*p+3
    assert root(l)>0>root(r)
    for p in l,r:
        note = pulse(p)
        assert F(note['span'])<F(17,50)
        records.append(note)
    print(json.dumps(dict(**catalogue(),filters=records,
                          short=sum(r['short'] for r in records),
                          tails=sum(r['tails'] for r in records)),
                     sort_keys=True,indent=1))


if __name__=='__main__':
    main()

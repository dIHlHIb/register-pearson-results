"""Exact all-length certificate for the repeating 010 decision word.

The two streams are arbitrary and need not be independent. All tests
use integers. The final comparison allows the two streams to be shifts
of the same cyclic text.
"""
import json
from fractions import Fraction as F
from itertools import product

A = (-3,6,-3,-3,6,-3)
C = (1,0,-1,-1,0,1)
D = (1,0,-1)
SCALE = 36*120
# l, p, u are 36 times lambda, price and mu.
VERTICES = [(l,p,u) for l in (0,4) for p in (0,9+l) for u in (0,4)]


def moments(x,n,f):
    y = [sum(v*((x>>(i+j))&1) for j,v in enumerate(f)) for i in range(n)]
    return sum(y),sum((2*i+1-n)*v for i,v in enumerate(y))


def triples(x,n):
    return sum(((x>>j)&7) not in (0,7) for j in range(n))


def edges(n):
    r = max(1,n*n-1)
    k,rem = divmod(SCALE,36*n*r)
    assert rem==0
    g = 72 if n==2 else 0
    data = [(*moments(x,n,A),*moments(x,n,C),*moments(x,n,D),
             *moments(x>>3,n,D),triples(x,n)) for x in range(1<<(n+5))]
    for x,(a,b,c,d,e,f,_,_,cx) in enumerate(data):
        for y,(s,t,p,q,_,_,i,j,cy) in enumerate(data):
            cross = k*(r*(a*p+c*s)+3*(b*q+d*t))
            base = 36*(k*(r*a*s+3*b*t)+cross)-162*SCALE
            left = -4*cross-g*120
            price = 4*cross+(216-36*(cx+cy))*120
            right = (g-72)*120+36*k*(r*(e-i)**2+3*(f-j)**2)
            yield 32*(x%32)+y%32,32*(x>>n)+(y>>n),base,left,price,right


def potentials():
    short = [e for n in range(1,4) for e in edges(n)]
    def build(l,p,u):
        pi = [0]*1024
        rows = [(i,j,t+l*a+p*b+u*c) for i,j,t,a,b,c in short]
        for _ in range(1024):
            changed = False
            for i,j,w in rows:
                if pi[j]<pi[i]+w:
                    pi[j] = pi[i]+w
                    changed = True
            if not changed:
                return pi
        raise AssertionError("positive cycle")
    return [build(*v) for v in VERTICES]


def all_short(pi):
    assert len(pi)==8 and all(len(p)==1024 and max(p)-min(p)<=78*SCALE for p in pi)
    count = 0
    for n in range(1,6):
        for i,j,t,a,b,c in edges(n):
            for (l,p,u),v in zip(VERTICES,pi):
                assert v[i]+t+l*a+p*b+u*c<=v[j]
            count += 1
    assert count==sum(4**(n+5) for n in range(1,6))
    return count


def limits(pi):
    def bounds(p):
        rows = [p[i::32]+p[32*i:32*i+32] for i in range(32)]
        return [max(r) for r in rows],[min(r) for r in rows]
    return [(*abc,*bounds(p)) for abc,p in zip(VERTICES,pi)]


def check_long(data):
    # One-stream majorant. The two choices of shift are charged to
    # first and second factors separately.
    def values(n,x,cost,shift):
        r = n*n-1
        a,b = moments(x,n,A)
        c,d = moments(x,n,C)
        e,f = moments(x>>shift,n,D)
        i,j = x%32,x>>n
        for l,p,u,L,R in data:
            t = 36+4*(p-l)
            # Denominator 36^2 * n*r. The price for one stream is p/36.
            H = (36*a+t*c)**2*r+3*(36*b+t*d)**2+t*t*(c*c*r+3*d*d)
            H += 36*u*144*(e*e*r+3*f*f)
            budget = (36*162-p*(216-72*cost)+72*u)*36
            yield (budget*n*r-H)*SCALE+(R[j]-L[i])*36**2*n*r
    for n in (6,7):
        for x in range(1<<(n+5)):
            for shift in (0,3):
                assert min(values(n,x,triples(x,n),shift))>=0
    extra = 0
    for i,j,bit,shift in product(range(32),range(32),range(2),(0,3)):
        rows = []
        for n in range(8,12):
            x = i+(j<<n)+bit*((1<<n)-32)
            rows.append(list(values(n,x,triples(i,3),shift)))
        for a,b,c,d in zip(*rows):
            first,second,third = b-a,c-2*b+a,d-3*c+3*b-a
            assert third>=0
            steps = 0
            while True:
                assert a>=0
                if first>=0 and second>=0:
                    break
                a,first,second = a+first,first+second,second+third
                steps += 1
                assert steps<=100
            extra = max(extra,steps)
    return extra


def near_text():
    """No loss from projection is needed for the low-budget upper."""
    from word_game import extend
    from check_word import transitions
    rows = []
    for i in range(24):
        for j,c,b in extend(3,i):
            x = i//3+8*b
            assert (j,c) in transitions(i,x,1,3)
            v = moments(x,1,(1,-1,-1,1))[0]
            rows.append((i,j,v*v-4*c))
        assert {(j,c,b) for j,c,b in extend(3,i)}=={
            (j,c,b) for b in (0,1) for j,c in transitions(i,i//3+8*b,1,3)}
    p = [0]*24
    for _ in range(23):
        for u,v,g in rows:
            p[v] = max(p[v],p[u]+g)
    assert all(p[u]+g<=p[v] for u,v,g in rows)
    return p


def check_lower(d):
    H = [1,0,0]*d+[1,0,1,1]
    x = H+[1-t for t in H]
    u = [1,0,-1]*d+[0]*4
    r = [0]*(3*d)+[-2,1,1,-2]
    u += [-t for t in u]
    r += [-t for t in r]
    assert sum(t*t for t in u)==4*d and sum(t*t for t in r)==20
    assert sum(a*b for a,b in zip(u,r))==0
    xx = x+x
    for i in range(d+1):
        for j,(U,R) in enumerate(zip((d-i,-d,i),(-2,3,-2))):
            shifted = xx[3*i+j:3*i+j+len(x)]
            assert sum(a*b for a,b in zip(u,shifted))==2*U
            assert sum(a*b for a,b in zip(r,shifted))==2*R
    wave = ([0]*d+[1]*d)*2
    assert all(sum(wave[i:i+d])==i for i in range(d+1))


def lookup_checks():
    from periodic_curve import boundary, below
    from math import isqrt
    count = 0
    for d in [*range(1,25),100,10**4,10**20,2**200]:
        D = 9*d*d+4
        scale = 10**(10+5*len(str(d)))
        u = isqrt(scale*scale*D)
        lo,hi = [F(scale,v+3*d*scale) for v in (u+1,u)]
        def X(t):
            return F(3,2)-t/(F(3*d,2)+2*t)
        z1 = F(1,3*d)
        assert 0<lo<hi<z1 and 1<X(z1)<X(hi)<X(lo)<F(3,2)
        for x in [F(1,10),F(1),X(z1),(X(z1)+1)/2,X((z1+hi)/2),X(hi),X(lo),F(3,2),F(2)]:
            t,v,g = boundary(d+1,x)
            if x>=X(lo):
                assert v<0 and g==D
                assert not below(d+1,x,F(9,16)+lo*lo/4)
                assert below(d+1,x,F(9,16)+hi*hi/4)
            else:
                assert not v and not below(d+1,x,t) and below(d+1,x,t+F(1,scale))
                if x<=1:
                    assert t==x/2
                elif x<=X(z1):
                    assert 2*t==1+(x-1)*(F(1,4)+z1*z1)
                else:
                    # Recover primal mass from the budget alone and
                    # directly minimize the two-witness lower quadratic.
                    mass = (F(3,2)-x)*(d+2)
                    z = 3*d*mass/(2*(d+2-2*mass))
                    assert 2*t==(1-mass)*(F(9,8)+z*z/2)+mass*(d*(F(3,2)-z)**2+5)/(2*d+4)
            count += 1
    return count


def main():
    for d in range(1,65):
        check_lower(d)
    pi = potentials()
    count = all_short(pi)
    tail = check_long(limits(pi))
    print(json.dumps(dict(scale=SCALE,text_potential=near_text(),lookup=lookup_checks(),
                          lower_d=64,edge_pairs=count,tail_extra=tail,vertices=VERTICES,
                          potentials=pi,spans=[str(F(max(p)-min(p),SCALE)) for p in pi]),
                     indent=1,sort_keys=True))


if __name__=="__main__":
    main()

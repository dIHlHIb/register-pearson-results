"""Exact finite stabilization for all rotations of 0011.

Every short bit string is checked against all text modes. Tail families
are reduced by the fixed-length replacement lemma of WORDS.md.
"""
from fractions import Fraction as F
from itertools import product
import json
from math import lcm

from check_complete import code, matrix, moments, X
from check_complete import verify as verify_constant

PRICES = [(F(2,3),F(1,3)),(F(16,15),F(1,15)),(F(6,5),F(0))]
HIGH = F(917,500)
CONTROL = [(F(65,48),F(11,6)),((131-36*HIGH)/48,HIGH),((HIGH+9)/8,HIGH)]


def profile(word, which):
    """Integer basis f+u*g divided by d. y supplies the second moment."""
    if isinstance(which,int):
        t,p = PRICES[which]
        f = (-4,5,3,-3,-1) if word=='01100' else (-1,-2,3,3,-2,-1)
        return f,(0,)*len(f),sum(a for a in f if a>0),F(),F(),t,p
    u,y = which
    A,B = 1+y/10,1+(16-8*u+y)/35
    p = 4*(B-A)
    return (-1,4,-2,2,-3),(0,-2,2,-2,2),2,u,y,A-7*p/4,p


def potential(word,which):
    f,g,d,u,y,t,p = profile(word,which)
    assert len(f)==len(g)==len(word) and not sum(f) and not sum(g)
    assert t>0 and p>=0
    h = len(word)-1
    # Scale both the potential and the energy. Moment coefficients
    # stay integral even at the nonphysical control points.
    k = lcm(u.denominator,y.denominator,t.denominator,p.denominator)
    den = k*d*d
    T,P,U,Y = int(t*den),int(p*den),int(k*u),int(k*y)
    assert (T,P,U,Y)==(t*den,p*den,u*k,y*k)

    def row(bits,n):
        S,R = moments(f,bits,n)
        s,r = moments(g,bits,n)
        def sq(a,b):
            return k*a*a+2*U*a*b+Y*b*b
        z = max(1,n*n-1)
        e = z*sq(S,s)+3*sq(R,r)
        return code(bits[:h]),code(bits[n:]),matrix(bits,n),e,n*z

    def edges(bitrows):
        out = {}
        for a,b,m,r,v in bitrows:
            assert 1680%v==0
            e = r*(1680//v)
            for j,c in enumerate(m):
                if c<X:
                    key = 3*a+j//3,3*b+j%3
                    w = e-1680*(T+P*c)
                    if key not in out or out[key]<w:
                        out[key] = w
        return out

    def fields(N):
        for n in range(1,N):
            for bits in product((0,1),repeat=n+h):
                yield row(bits,n)

    graph = edges(fields(8))
    pi = [0]*(3<<h)
    for _ in range(len(pi)):
        changed = False
        for (a,b),w in graph.items():
            if pi[a]+w>pi[b]:
                pi[b] = pi[a]+w
                changed = True
        if not changed:
            break
    assert all(pi[a]+w<=pi[b] for (a,b),w in graph.items()), (word,which,'cycle')

    def slack(a,b,m,r,v):
        rhs = 1680*T + min(1680*P*c+pi[3*b+j%3]-pi[3*a+j//3]
                            for j,c in enumerate(m) if c<X)
        return rhs*v-1680*r

    record = dict(word=word,probe=list(map(str,[u,y])),filter=f,linear=g,
                  divisor=d,T=str(t),P=str(p),scale=1680*den,potential=pi)
    if not any(g):
        weights = [-a*b for i,a in enumerate(f) if word[i]=='1'
                   for j,b in enumerate(f) if word[j]=='0']
        rec = dict(weights=weights,potentials=[str(F(a,1680*den)) for a in pi],
                   price=str(p),upper=str((t+p)/2),ratio='1')
        record.update(verify_constant(word,rec))
        return record

    N = h+6
    small = tail = extra = 0
    for edge in fields(N):
        assert slack(*edge)>=0, (word,which,edge)
        small += 1
    for w in product((0,1),repeat=2*h+3):
        def edge(n):
            return row(w[:h+1]+(w[h+1],)*(n-h-2)+w[h+2:],n)
        terms = list(map(edge,range(N,N+4)))
        assert all(z[:3]==terms[0][:3] for z in terms)
        a,b,c,e = map(lambda z:slack(*z),terms)
        first,second,third = b-a,c-2*b+a,e-3*c+3*b-a
        assert third>=0
        steps = 0
        while True:
            assert a>=0
            if first>=0 and second>=0:
                break
            a,first,second = a+first,first+second,second+third
            steps += 1
            assert steps<200
        extra = max(extra,steps)
        tail += 1
    record.update(short=small,tails=tail,max_extra=extra)
    return record


def sums(bits, lengths, size):
    out = []
    pos = 0
    for n in lengths:
        rows = [[int(bits[(pos+k+j)%len(bits)]) for j in range(size)] for k in range(n)]
        out.append([list(map(sum,zip(*rows))),
                    [sum((2*k+1-n)*z for k,z in enumerate(col)) for col in zip(*rows)]])
        pos += n
    assert pos%len(bits)==0
    return out


def lower():
    # Integer moment columns for every weight, including zero endpoint weights.
    W = '0110011'
    Z = '011001100'
    rows = [sums(W,[3,4],6),sums(Z,[3,6],6)]
    for row,slope in zip(rows,([4,0,-1,1,0,-4],[0,-4,-3,3,4,0])):
        assert row[0]==[[2,2,1,1,2,2],[2,-2,-2,2,2,-2]]
        assert row[1]==[[2,2,3,3,2,2],slope]
    assert len(W*2)==14
    assert Z[1:]+Z[0]=='11'+'00'+'11'+'000'

    def energy(v,parts):
        j = 0
        total = F()
        for n in parts:
            a = [v[(j+i)%len(v)] for i in range(n)]
            s = sum(a)
            t = sum((2*i+1-n)*b for i,b in enumerate(a))
            total += F(s*s,n)+F(3*t*t,n*(n*n-1))
            j += n
        assert not j%len(v)
        return total/len(parts)
    # Three values determine each quadratic identically.
    for w in (-1,0,1):
        v = [1,w,-1,-w]
        assert energy(v,[2,2])==1+w*w
        assert energy(v,[3]*4)==F(7,6)*(1+w*w)
        assert energy(v,[3,5])==F(6,5)+F(4,15)*w*w
        f = [-w,w-1,1-w,w]
        for bits,parts,value in [('00110',[3,2],1+w*w),('01',[2],2*(1-2*w)**2)]:
            d = [sum(z*int(bits[(i+j)%len(bits)]) for j,z in enumerate(f))
                 for i in range(len(bits))]
            assert energy(d,parts)==value
    return rows


def roots():
    def left(u):
        return 36*u*u+48*u-131
    def right(u):
        return u*u-8*u+9
    def peak(u):
        return 30*u*u+96*u-185
    def X(u):
        return 2-(4-u)/(16+10*u)
    def P(u):
        return 4*((4-u)**2/35-u*u/10)
    def check(poly,l,r,sign):
        a,b = F(l,10**12),F(r,10**12)
        assert sign*poly(a)<0<sign*poly(b)
        assert b*b<HIGH and 0<P(b)<P(a)<F(1,3)
        return a,b
    l,L = check(left,1354059275497,1354059275498,1)
    k,K = check(peak,1354093205480,1354093205481,1)
    r,R = check(right,1354248688935,1354248688936,-1)
    assert 1<l<L<k<K<r<R<F(3,2)
    assert F(7,4)<X(l)<X(R)<2
    assert P(L)>F(1,15)>P(r)
    assert F(12,10**6)<X(r)-X(L)<X(R)-X(l)<F(13,10**6)
    assert F(11753789,10**12)<(k*k/10-F(11,60))/2
    assert (K*K/10-F(11,60))/2<F(11753791,10**12)
    assert set(CONTROL)=={(u,y) for u,y in CONTROL
        if 36*y+48*u>=131 and y>=8*u-9 and y<=HIGH}
    return [[str(X(a)),str(X(b))] for a,b in ((l,L),(k,K),(r,R))]


def main():
    probes = [(w,i) for w in ('01100','001100') for i in (0,1,2)
              if w=='001100' or i!=1]
    probes.extend(('01100',uv) for uv in CONTROL)
    records = [potential(w,i) for w,i in probes]
    print(json.dumps(dict(probes=records,moments=lower(),budget_brackets=roots(),
                          short=sum(r['short'] for r in records),tails=sum(r['tails'] for r in records)),
                     sort_keys=True,indent=2))


if __name__=='__main__':
    main()

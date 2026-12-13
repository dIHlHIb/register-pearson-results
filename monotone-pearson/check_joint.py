"""Independent construction and exact dense oracle for the joint lower bound."""
from collections import Counter
from fractions import Fraction
from math import isqrt
from random import Random
import json
from ramp_match import matches


def witness(R,W,H,G):
    assert R>=16 and W>=4 and H>=1 and G>=5
    r = min(R//16,W//4)
    h = min(r,max(1,H-3))
    b = (r+h-1)//h
    g = G//5
    m = min(r,g*g,isqrt(r*g*g//b),W//(4*r))
    q = (b*m+g*g-1)//(g*g)
    assert 1<=q<=b<=r and q*m<=2*r and b*m<=q*g*g
    P = 2*m
    S = r*P
    assert 2*m*(r+q)<=W
    x = [(j*P-1,1) for j in range(1,b)]
    x += [(W-1+j*P,1 << (max(0,j)//b)) for j in range(1-q,r)]
    y = [(k,1 if (W-1-k)%2==0 else -1) for k in range(W-q*P,W)]
    return x,y,r,m,q,b,S


def pack(events,n):
    k = 0
    out = []
    for j,v in events:
        assert k<=j<n
        if k<j:
            out.append((j-k,0,0))
        out.append((1,v,0))
        k = j+1
    if k<n:
        out.append((n-k,0,0))
    return out


def case(R,W,H,G,counts):
    X,Y,r,m,q,b,S = witness(R,W,H,G)
    N = W+S-1
    x,y = pack(X,N),pack(Y,W)
    assert len(x)+len(y)<=R
    assert matches(x,y,Fraction(0)) == [(j,j) for j in range(0,S,2)]
    text,pat = [0]*N,[0]*W
    for i,v in X:
        text[i] = v
    for i,v in Y:
        pat[i] = v
    assert sum(pat)==0
    Y2 = sum(a*a for a in pat)
    energy = []
    for i in range(S):
        win = text[i:i+W]
        c = sum(a*v for a,v in zip(win,pat))
        e = W*sum(a*a for a in win)-sum(win)**2
        assert e>0 and (c>0)==(i%2==0) and (G*c)**2*W>=Y2*e
        A = 1 << (i//(2*m)//b)
        assert W*b*A*A<=8*e and e<=3*W*b*A*A
        assert (q*A)**2<=4*c*c
        energy.append(e)
    assert max(energy)<=min(energy)*(1 << (2*(H-1)))
    counts['instances'] += 1
    counts['windows'] += S
    counts['hits'] += r*m
    counts['constant_energy'] += int(max(energy)==min(energy))
    counts['multiple_pulses'] += int(q>1)
    counts['padded'] += int(W>2*m*(r+q))
    counts['changing_energy'] += int(max(energy)>min(energy))


if __name__ == '__main__':
    counts = Counter()
    rng = Random(13056)
    for R in [16,32,80,128,256,512]:
        for W in [4,17,64,137,384]:
            for H in [1,2,5,11,50]:
                for G in [5,10,21,55]:
                    case(R,W,H,G,counts)
    for j in range(60):
        case(rng.randint(32,640),rng.randint(17,720),rng.randint(1,13),
             rng.randrange(5,51),counts)
    assert all(counts.values())
    print(json.dumps(dict(sorted(counts.items())),indent=2))

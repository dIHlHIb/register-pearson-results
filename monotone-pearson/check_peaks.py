"""Check the integer single-peak certificate without polynomial packing."""
import json
import re
from fractions import Fraction as F
from pathlib import Path
from golay_family import golay


def records():
    data=Path(__file__).with_name('PeakProof.lean').read_text()
    block=data.split('def peaks : List Tile := [',1)[1].split('\ndef base',1)[0]
    for line in block.strip().splitlines():
        a,b,r=re.fullmatch(r'\s*⟨(\d+),(\d+),\[(.*)\]⟩,?\]?',line).groups()
        parts=[tuple(map(int,t)) for t in re.findall(r'⟨(\d+),(-?\d+),(-?\d+)⟩',r)]
        assert ','.join('⟨%d,%d,%d⟩'%t for t in parts)==r
        n=sum(h for h,u,v in parts)
        assert 0<n<=60 and all(h>0 for h,u,v in parts) and int(a)>0
        assert int(b)<1<<n
        x=[2*((int(b)>>i)&1)-1 for i in range(n)]
        y=[u+v*i for h,u,v in parts for i in range(h)]
        yield int(a),len(parts),x,y


def direct(x,y,d):
    return sum(a*b for a,b in zip(x,y[d:])) if d>=0 else direct(y,x,-d)


def expanded(x,y):
    # Test actual 0/1 trains at every lag in both directions. One copy
    # of a length-four complementary pair per record suffices for this
    # independent check of sign, reflection and factor conventions.
    fields=[]
    for s in golay(4):
        for order in [1,-1]:
            for sign in [1,-1]:
                a=[(1+sign*t*v)//2 for t in s for v in x[::order]]
                b=[sign*t*v for t in s for v in y[::order]]
                fields.append((a,b))
    assert sum(sum(a) for a,b in fields)==16*len(x)
    assert sum(sum(b) for a,b in fields)==0
    assert sum(sum(v*v for v in b) for a,b in fields)==32*sum(v*v for v in y)
    for d in range(-4*len(x),4*len(x)+1):
        assert sum(direct(a,b,d) for a,b in fields)==8*(direct(x,y,d)+direct(y,x,d))
    return 8*len(x)+1


def main():
    rows=list(records())
    assert len(rows)==62
    k=energy=length=trains=0
    c=[0]*60
    count=0
    for m,p,x,y in rows:
        k+=m*p
        length+=m*len(x)
        energy+=m*sum(v*v for v in y)
        trains+=8*m.bit_count()
        for i,t in enumerate(x):
            for j,u in enumerate(y):
                c[abs(i-j)]+=m*t*u
        count+=expanded(x,y)
    assert c[0]%2==0 and min(c[1:])==max(c[1:])==0
    A=c[0]//2
    assert A>0 and A*A*10**7>2*k*energy*4782312
    result=dict(tiles=len(rows),cost=k,length=length,energy=energy,
                amplitude=A,ratio=str(F(A*A,2*k*energy)),trains=trains,
                signed_lags=[v*2 for v in c],expanded_lag_checks=count)
    # An integer layout at exactly ρ=0.4782, including guards and pads.
    N=10**18
    G=10**7
    W=2*4782*G**2*(8*k+trains+5)//10000
    assert W%8==0
    C=W//8
    g=N+60
    assert (trains+1)*g+4*length+C+N<W//2
    assert W*(2*C*8*energy+(8*A)**2)<=2*C*(8*A)**2*G*G
    assert F(W,2*(8*k+trains+5)*G**2)==F(2391,5000)
    result['finite']=dict(W=W,N=N,G=G,budget=8*k+trains+5,ratio='2391/5000')
    print(json.dumps(result,indent=1,sort_keys=True))


if __name__=='__main__':
    main()

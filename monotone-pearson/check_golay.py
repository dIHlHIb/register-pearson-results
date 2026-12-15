"""Exact numerical checks for the common-text query lower bounds."""
import json
import re
from pathlib import Path
from fractions import Fraction as F
from math import lcm
from golay_family import Family,design,response,energy
from lag_two import Signal,dot


def profiles():
    out=[]
    for J,Q in ((4,50),(4,80),(22,10**13)):
        c,m,w,a,e=design(J,Q)
        rows=[]
        total=F()
        for h in sorted(w,reverse=True):
            value=sum(t*response(j,h) for j,t in w.items())
            assert (value==0 if h!=1<<J else value<0)
            assert w[h]>=total
            total+=w[h]
            rows.append((h,int(w[h]),m[h]))
        assert a==sum(v*h*h for h,v,_ in rows)
        assert e==sum(F(v*v*energy(h),n) for h,v,n in rows)
        D=lcm(*m.values())
        out.append(dict(profile=rows[::-1],ratio=str(c),amplitude=str(a),
                        norm=str(e),denominator=D))
    proof=Path('GolayProfile.lean').read_text()
    fields=[tuple(map(int,t)) for t in re.findall(r'⟨(\d+),(\d+),(\d+)⟩',proof)]
    assert fields==out[1]['profile']+out[2]['profile']
    assert 'def denom : Int := '+str(out[2]['denominator']) in proof
    assert c>F(3622689366,10**10)
    return out


def trial(f,full):
    x=Signal(f.text())
    assert x.n==f.W+f.N-1 and x.sums[-1]==f.W//2
    assert x.ramps[0][0]>=f.N and x.ramps[-1][0]>=f.N-1
    assert all(a in (0,1) and b==0 for _,a,b in x.ramps)
    assert len(x.ramps)==8*f.B*sum(f.m.values())+f.T+3
    base=-f.C*f.A
    probes=0
    selected=range(f.N) if full else (0,f.N//2,f.N-1)
    for u in [None,*selected]:
        y=Signal(f.template(u))
        assert y.n==f.W and len(y.ramps)==f.k and y.sums[-1]==0
        assert y.squares[-1]==f.norm()
        center=u if u is not None else f.N//2
        tests=range(f.N) if full else {0,1,f.N//2,f.N-1,
            *(center+d for d in (-32,-31,-17,-3,-1,0,1,3,16,31,32))}
        for i in tests:
            if not 0<=i<f.N:
                continue
            v=dot(x,y,i)
            assert x.prefix(i+f.W)[0]-x.prefix(i)[0]==f.W//2
            assert v==f.score(u,i) and 4*f.G*f.G*v*v>=f.W*f.norm()
            assert (v>0)==(u==i)
            if u is None or abs(u-i)>=2<<f.J:
                assert v==base
            probes+=1
    return dict(W=f.W,N=f.N,G=f.G,k=f.k,text_pieces=len(x.ramps),ratio=str(f.ratio()),
                amplitude=f.A,norm=f.E,template_norm=f.norm(),baseline=base,
                tested_products=probes,full=full)


def main():
    data=profiles()
    short=Family(4,50,1,73,2**24,512)
    long=Family(4,50,64,10**12,9236880000000000,10**6)
    assert long.ratio()==F(9,25)
    print(json.dumps(dict(profiles=data,short=trial(short,True),long=trial(long,False)),
                     indent=1,sort_keys=True))


if __name__=='__main__':
    main()

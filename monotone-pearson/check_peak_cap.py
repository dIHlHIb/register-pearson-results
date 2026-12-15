"""Finite all-length certificate for the isolated-pass ceiling.
Integer branch bounds and a boundary potential. No optimizer is used.
"""
import json
from pathlib import Path

WEIGHT=(55910,16995,7112,6747,3468,3685,1932,2095,1155,902)
F=tuple(-t for t in WEIGHT[::-1])+(2*sum(WEIGHT),)+tuple(-t for t in WEIGHT)
H=len(F)-1
RATE=10180
UNIT=10000
LIMIT=40


def columns(n):
    """Coefficients of the mass and centered moment of the contrast."""
    for k in range(n+H):
        s=t=0
        for i in range(max(0,k-H),min(k+1,n)):
            s+=F[k-i]
            t+=F[k-i]*(2*i+1-n)
        if s or t:
            yield s,t,k


def bounds(pi,order):
    """Maximum source potential on every prefix of this bit ordering."""
    assert sorted(order)==list(range(H))
    index=[0]
    for j in reversed(order):
        mask=1<<j
        index.extend([mask+i for i in index])
    a=[pi[i] for i in index]
    out=[a]
    for j in range(H):
        a=[u if u>=v else v for u,v in zip(a[::2],a[1::2])]
        out.append(a)
    return out[::-1]


def check(n,pi):
    r=max(n*n-1,1)
    scale=n*r*(2*max(F))**2
    b=sorted(columns(n),key=lambda v:r*v[0]**2+3*v[1]**2,reverse=True)
    assert len(b)==min(n+H,2*H)
    ss=sum(abs(t) for t,_,_ in b)
    tt=sum(abs(t) for _,t,_ in b)
    floor=scale*(RATE-max(pi))
    if UNIT*(r*ss*ss+3*tt*tt)<=floor:
        return 0,0
    # Both boundary words include all h bits, even for overlapping words.
    maxsrc=bounds(pi,[i for s,t,i in b if i<H])
    count=leaves=0
    def visit(j,w,u,k,x,y,a,c):
        nonlocal count,leaves
        count+=1
        if UNIT*(r*(abs(x)+a)**2+3*(abs(y)+c)**2)<=scale*(RATE-maxsrc[k][u]):
            return
        if j==len(b):
            leaves+=1
            i=w%(1<<H)
            assert k==H and pi[i]==maxsrc[k][u]
            assert UNIT*(r*x*x+3*y*y)<=scale*(RATE+pi[w>>n]-pi[i]),(n,w)
            return
        s,t,i=b[j]
        a-=abs(s)
        c-=abs(t)
        if i<H:
            visit(j+1,w,u*2,k+1,x-s,y-t,a,c)
            visit(j+1,w+(1<<i),u*2+1,k+1,x+s,y+t,a,c)
        else:
            visit(j+1,w,u,k,x-s,y-t,a,c)
            visit(j+1,w+(1<<i),u,k,x+s,y+t,a,c)
    # Complementing all bits preserves both squared moments and potentials.
    s,t,i=b[0]
    visit(1,0,0,int(i<H),-s,-t,ss-abs(s),tt-abs(t))
    return count,leaves

def potential():
    """Half by bit complement. A negative number skips that many zeros."""
    data=Path(__file__).with_name('peak_potential.txt').read_text()
    pi=[]
    for t in map(int,data.split()):
        assert -(1<<(H-1))<=t<RATE and t!=0
        if t<0:
            pi.extend([0]*(-t))
        else:
            pi.append(t)
        assert len(pi)<=1<<(H-1)
    assert len(pi)==1<<(H-1) and min(pi)==0
    return pi+pi[::-1]


def tail(pi):
    n=LIMIT
    assert n>=H and sum(F)==sum(j*v for j,v in enumerate(F))==0
    a=list(columns(n))
    b=list(columns(n+1))
    assert len(a)==len(b)==2*H
    assert [(s,j if j<H else j-n) for s,t,j in a]==[
            (s,j if j<H else j-n-1) for s,t,j in b]
    # At length m>=n the two endpoint supports translate. Mass is
    # constant and moment affine. Bound n times the moment divided by m.
    S=sum(abs(s) for s,t,j in a)
    T=sum(max(abs(t),n*abs(t1-t)) for (s,t,j),(_,t1,_) in zip(a,b))
    r=n*n-1
    assert UNIT*(r*S*S+3*T*T)<=(RATE-max(pi))*n*r*(2*max(F))**2
    return S,T


def main():
    assert F==F[::-1] and sum(F)==0 and sum(v for v in F if v>0)==max(F)
    pi=potential()
    S,T=tail(pi)
    counts=[check(n,pi) for n in range(1,LIMIT)]
    print(json.dumps(dict(filter=F,denominator=max(F),states=len(pi),
                          unit=UNIT,energy_price=RATE,span=max(pi),tail_from=LIMIT,
                          mass_bound=S,moment_bound=T,counts=counts,
                          nodes=sum(a for a,b in counts),
                          leaves=sum(b for a,b in counts)),indent=1,sort_keys=True))


if __name__=='__main__':
    main()

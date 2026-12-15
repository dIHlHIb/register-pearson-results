"""Direct binary window and integer tests of the sparse dictionary."""
from fractions import Fraction
from itertools import product
import json
from sparse_book import SparseBook, TILES, C


def coefficients():
    scores=[]
    for d in range(-6,7):
        t=0
        for b,y in TILES:
            for i,v in enumerate(y):
                if 0<=i+d<len(y):
                    t+=v*(2*int(b[i+d])-1)
        scores.append(t)
    assert sum(u*u for _,y in TILES for u in y)==573
    assert all(a+b==(178 if i==6 else 0) for i,(a,b) in enumerate(zip(scores,reversed(scores))))
    return scores


def runs(y):
    # Greedy partition into maximal arithmetic prefixes.
    i,k=0,0
    while i<len(y):
        j=i+2
        while j<len(y) and y[j]-y[j-1]==y[i+1]-y[i]:
            j+=1
        i=j
        k+=1
    return k


def dense(n):
    d=SparseBook(n)
    x=[d.bit(i) for i in range(d.W+n-1)]
    assert set(x)=={0,1}
    assert all(2*sum(x[i:i+d.W])==d.W for i in range(n))
    legal=set()
    for word in product((0,1),repeat=n):
        h=tuple(i for i,b in enumerate(word) if b)
        if all(j-i>=12 for i,j in zip(h,h[1:])):
            legal.add(h)
    assert {d.unrank(b) for b in range(d.size)}==legal
    peak=0
    for b in range(d.size):
        h=d.unrank(b)
        assert d.rank(h)==b
        y=[0]*d.W
        for q,z in d.template(h):
            assert q+len(z)<=d.W and not any(y[q:q+len(z)])
            y[q:q+len(z)]=z
        assert sum(y)==0 and sum(t*t for t in y)==d.E
        peak=max(peak,runs(y))
        for i in range(n):
            s=sum(t*a for t,a in zip(y,x[i:i+d.W]))
            assert s==d.dot(h,i)==(C if i in h else -C)
            assert Fraction(2*s*s,109*d.E)==d.rho>Fraction(253,1000)
    assert peak<=109
    return dict(N=n,W=d.W,templates=d.size,dots=n*d.size,max_greedy_pieces=peak)


def large(n):
    d=SparseBook(n)
    for h in [(),(n-1,),tuple(range(0,n,12)),tuple(range(1,n,19)),
              d.unrank(d.size//3)]:
        assert d.unrank(d.rank(h))==h
        for i in range(n):
            assert d.dot(h,i)==(C if i in h else -C)
    return dict(N=n,W=d.W,templates=d.size,dots=n*5,ratio=str(d.rho))


if __name__=='__main__':
    print(json.dumps(dict(single_direction=coefficients(), expanded=[dense(n) for n in (1,7,13,15)],
                          implicit=[large(n) for n in (32,100,300)]),sort_keys=True,indent=2))

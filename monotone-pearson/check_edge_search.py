from edge_search import report,exists,gate,search
from bulk_search import certified
from fractions import Fraction as F
from itertools import product
import json


def permitted(w):
    return all(len(set(w[i-6:i]))!=1 or w[i-1]==w[i] for i in range(6,len(w)-6))


def trial(w):
    n=len(w)
    seen=set()
    def read(j):
        assert 0<=j<n and j not in seen
        seen.add(j)
        return w[j]
    assert exists(n,read)==any(w) and len(seen)<=12
    seen.clear()
    hits=list(report(n,read))
    assert [j for a,b in hits for j in range(a,b+1)]==[i for i,v in enumerate(w) if v]
    assert all(b+1<c for (_,b),(c,_) in zip(hits,hits[1:]))
    assert len(seen)<=10*len(hits)+12
    return len(seen)


def main():
    counts=[]
    for n in range(17):
        values=[trial(w) for w in product((False,True),repeat=n) if permitted(w)]
        counts.append((len(values),max(values)))
    N=10**18
    queries=[]
    def read(i):
        queries.append(i)
        return i==N-2
    assert list(report(N,read))==[(N-2,N-2)] and len(queries)==12
    # Highly compressed, nonconstant integer inputs. Each sign is fixed
    # by the overlap of the two half runs. The old five-probe test is
    # inconclusive here. Extra cuts are genuine jumps in the template.
    G=10**7
    W=22*G*G
    n=10**12
    x=[(W//2,0,0),(W//2,1,0),(n-1,0,0)]
    y=[(W//20,-1-(j%2),0)for j in range(10)]+[(W//20,1+j%2,0)for j in range(10)]
    M=F(W,4)
    assert gate(20,M,G,0) and not certified(20,M,G,0)
    assert gate(20,M,G,F(1,10)) and not gate(20,M,1,0)
    for a in (-1,1):
        r=[(l,t*a,d) for l,t,d in y]
        for tau in (0,F(1,10),F(-1,10)):
            assert search(x,r,G,tau)==(a>0)
            assert list(search(x,r,G,tau,all_intervals=True))==([(0,n-1)] if a>0 else [])
    print(json.dumps(dict(lengths=counts,total=sum(a for a,b in counts),long=queries,
                          compressed_starts=n,width=W,ratio=str(F(W,2*20*G*G))),
                     sort_keys=True,indent=1))


if __name__=='__main__':
    main()

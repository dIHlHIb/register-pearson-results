"""Independent enumeration of residue fibres, including wrap and disorder."""
from itertools import product, combinations_with_replacement
import json

def tables(n):
    for w in range(n+1):
        for mid in product(range(w+1), repeat=n-1):
            row = (0, *mid, w)
            if len(set(row)) == w+1:
                yield row

def spread(rows, M):
    cells = {0: (0,0)}
    for row in rows:
        new = {}
        for s,(lo,hi) in cells.items():
            for x,v in enumerate(row):
                key=(s+v)%M
                a,b=new.get(key, (lo+x,hi+x))
                new[key]=(min(a,lo+x),max(b,hi+x))
        cells=new
    return max(b-a for a,b in cells.values())

def exhaustive():
    n=5
    rows=list(tables(n))
    # The order of the two independent rows is immaterial.
    best={M:10**9 for M in (3,4,5)}
    cases=wrapped=disordered=0
    for pair in combinations_with_replacement(rows,2):
        bad=any(any(a>b for a,b in zip(f,f[1:])) for f in pair)
        for M in best:
            w=sum(f[-1] for f in pair)
            gap=spread(pair,M)
            assert gap>=min(4,2+2*(5-M))
            best[M]=min(best[M],gap)
            cases+=1
            wrapped+=w>=M
            disordered+=bad
    assert best=={3:4,4:4,5:2}
    return dict(rows=len(rows), unordered_pairs_times_moduli=cases,
                wrapped=wrapped,disordered=disordered,minimum_spread=best)

def jump():
    tries=qualifying=0
    for n in range(2,8):
        for f in tables(n):
            w=f[-1]
            if w==0: continue
            lo=[f.index(i) for i in range(w+1)]
            hi=[n-f[::-1].index(i) for i in range(w+1)]
            g=max(hi[i]-lo[i] for i in range(w+1))+2
            qualifying+=1
            for j in range(1,w+1):
                tries+=1
                assert min(lo[i+j]-hi[i] for i in range(w+1-j))<=g*(j-1)+1
    return dict(rows=qualifying,all_jump_sizes=tries)

def check():
    count=0
    for s in range(2,7):
        for g in range(s+1,s+5):
            n=s*g-1
            h=n//(s+1)+1
            for t in (2,3,4,5,7,8,9):
                if (g-1)*t>n*(t//2):continue
                for k in range(t+1):
                    M=s*t+1-k
                    want=min((g-1)*t,(h-1)*t+s*(g-h)*k)
                    z=g if want==(g-1)*t else h
                    c=[s-1 if i<k else s for i in range(t)]
                    rows=[tuple(min(x//z,v) for x in range(n+1)) for v in c]
                    assert spread(rows,M)==want
                    count+=1
    return count

if __name__=='__main__':
    print(json.dumps(dict(exhaustive=exhaustive(),reverse=jump(),constructions=check()),indent=2))

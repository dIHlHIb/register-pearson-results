"""Fixed 2022 catalogue. Reconstruct the activity signal without a time grid."""
import csv
import json
from collections import Counter
from fractions import Fraction
from ramp_match import Signal, matches, cubic_matches
from carrier import merge


def load():
    with open('quake_ms.csv',newline='') as f:
        points=[1000*int(a)+int(b) for a,b in csv.reader(f)]
    assert len(points)==127 and sorted(points)==points and 0<=points[0]<=points[-1]<365*86400000
    return points


def experiment(points,ms):
    day=86400000//ms
    W=30*day
    N=365*day
    steps=Counter({0:0,N:0})
    for t in points:
        j=t//ms
        steps[j]+=1
        steps[min(N,j+day)]-=1
    cuts=sorted(steps)
    active=0
    blocks=[]
    for a,b in zip(cuts,cuts[1:]):
        active+=steps[a]
        blocks.append((a,b,active))
    x=merge([(b-a,c) for a,b,c in blocks])
    out=[]
    for k in range(12):
        y=merge([(min(b,(k+1)*W)-max(a,k*W),c) for a,b,c in blocks if a<(k+1)*W and b>k*W])
        tau=Fraction(1,2)
        exact=matches(x,y,tau)
        assert exact==cubic_matches(Signal(x),Signal(y),tau)
        assert any(l<=k*W<=r for l,r in exact)
        out.append(exact)
    return dict(bin_ms=ms,samples=N,width=W,intervals=sum(map(len,out)),zero_based=[[k,a,b] for k,pairs in enumerate(out) for a,b in pairs])


if __name__=='__main__':
    points=load()
    print(json.dumps([experiment(points,t) for t in (3600000,600000,60000,1)],separators=(',',':')))

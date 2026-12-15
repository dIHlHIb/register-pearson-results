"""Certified upper and lower line counts on a continuum of budgets."""
from fractions import Fraction as F
from functools import lru_cache
import json

from price_table import refine, compress, packing, line
from word_game import game, solve_pair, upper
from check_word import direct, transitions
from check_complete import verify


def offer(G, x):
    lo,hi,p,price,mix = solve_pair(G,x,23)
    order,D,pairs,_ = G
    assert order == 12 and pairs == [(1,0),(2,0)]
    mass = charge = a = b = c = F()
    for w,cycle in mix:
        assert w >= 0 and cycle
        mass += w
        for i,(u,v,(fee,f,n,t)) in enumerate(cycle):
            assert cycle[(i+1)%len(cycle)][0] == v
            assert 1 <= n <= 12 and 0 <= t < 2**(n+2)
            assert D % (n*max(n*n-1,1)) == 0
            assert (v,fee) in transitions(u,t,n,2)
            assert direct(t,2,n,pairs,D) == f
            k = w/len(cycle)
            charge += k*fee
            a += k*f[0]/D
            b += k*f[1]/D
            c += k*f[2]/D
    assert mass <= 1 and charge <= x
    assert 2*lo == ((a*c-b*b)/(a+c-2*b) if min(a,c)>b else min(a,c))
    dual,pi = upper(G,x,[p.denominator-p.numerator,p.numerator],price)
    assert dual == 2*hi
    # Unlike the proposal graph, the inequality check has no length cutoff.
    verify('011',dict(p=p,price=price,potentials=pi,ratio=x,upper=hi))
    return lo,hi,price/2


def check(rows, anchors, tol):
    # Independently maximize min(lines)-chord on each cell. Lines on the
    # lower envelope can change only at pairwise intersections.
    lines = {(u-t*s,s) for t in anchors for _,u,s in [rows[t]]}
    points = sorted(rows)
    cuts = set(points)
    for a,b in lines:
        for c,d in lines:
            if b > d:
                t = (c-a)/(b-d)
                if points[0] < t < points[-1]:
                    cuts.add(t)
    worst = F()
    i = 0
    for t in sorted(cuts):
        while points[i+1] < t:
            i += 1
        l,r = points[i:i+2]
        chord = ((r-t)*rows[l][0]+(t-l)*rows[r][0])/(r-l)
        gap = min(a+b*t for a,b in lines)-chord
        assert 0 <= gap <= tol
        worst = max(worst,gap)
    return worst


def main():
    G = game('011',limit=12)
    @lru_cache(None)
    def get(x):
        return offer(G,x)
    results = []
    for d in (100,1000,10000):
        tol = F(1,d)
        rows,levels = refine(get,F(1,2),2,tol/(16 if d==10000 else 4),1)
        selected = compress(rows,tol)
        lower = packing(rows,tol)
        assert len(lower) == len(selected) == {100:3,1000:8,10000:14}[d]
        assert line(selected[0],rows[selected[0]],0) == 0 and rows[selected[-1]][2] == 0
        assert line(selected[0],rows[selected[0]],F(1,2)) <= rows[F(1,2)][0]+tol
        assert line(selected[-1],rows[selected[-1]],2) <= rows[F(2)][0]+tol
        bound = check(rows,selected,tol)
        results.append(dict(tolerance=str(tol),splits=levels,queries=len(rows),
                       necessary=len(lower),sufficient=len(selected),
                       certified_gap=str(bound),incompatible=list(map(str,lower)),
                       table=[[str(t),str(line(t,rows[t],0)),str(rows[t][2])] for t in selected]))
    print(json.dumps(dict(word="011",sample_interval=["1/2","2"],domain="all positive ratios",results=results),
                     indent=2,sort_keys=True))


if __name__ == '__main__':
    main()

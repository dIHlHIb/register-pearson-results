"""Exact verification over every dual direction for three prescribed scores."""
import json
from pathlib import Path
import re
from fractions import Fraction as F
from three_scores import FORMS, WITNESSES, norm3


def gram(bits):
    n = len(bits)-2
    x = list(map(int,bits))
    q = max(1,n*n-1)
    u = [x[i+2]-x[i] for i in range(n)]
    v = [2*x[i+1]-x[i]-x[i+2] for i in range(n)]
    def m(row):
        return sum((2*i+1-n)*a for i,a in enumerate(row))
    def pair(X,Y):
        return F(q*sum(X)*sum(Y)+3*m(X)*m(Y),4*n*q)
    return pair(u,u),pair(u,v),pair(v,v)


def state(bits):
    return int(bits[0]!=bits[1])


def short_edges():
    table = {(a,b):{} for a in range(2) for b in range(2)}
    for n in range(1,28):
        for a in ('00','01'):
            for b in ('00','01','10','11'):
                if n==1:
                    words = [a+b[1]] if a[1]==b[0] else []
                else:
                    words = [a+v*(n-2)+b for v in '01']
                for word in words:
                    table[state(a),state(b)].setdefault(gram(word),word)
    return table


def prune(rows):
    out = {}
    for q in sorted(rows, reverse=True):
        if not any(r[1]>=q[1] and r[2]>=q[2] for r in out):
            out[q] = rows[q]
    return out


def cycles(edges):
    candidates = {}
    for a in range(2):
        for q,w in edges[a,a].items():
            candidates[q] = (w,)
    for q,w in edges[0,1].items():
        for r,z in edges[1,0].items():
            candidates[tuple((a+b)/2 for a,b in zip(q,r))] = (w,z)
    return prune(candidates)


def low(form):
    a,b,c = form
    assert c>=0
    if b>=0:
        return a
    if b+c<=0:
        return a+2*b+c
    return a-b*b/c


def cover(form, champions, x, y, level=0):
    # If all three Bernstein coefficients of the difference are nonnegative,
    # it is nonnegative throughout this closed interval.
    for high in champions:
        a,b,c = (u-v for u,v in zip(high,form))
        if min(a+2*b*x+c*x*x, a+b*(x+y)+c*x*y, a+2*b*y+c*y*y)>=0:
            return 1,level
    assert level<32
    t = (x+y)/2
    l,d = cover(form, champions, x, t, level+1)
    r,e = cover(form, champions, t, y, level+1)
    return l+r,max(d,e)


def main():
    assert __debug__
    short = short_edges()
    edges = {ab:prune(r) for ab,r in short.items()}
    shapes = cycles(edges)
    for q,words in zip(FORMS,WITNESSES):
        assert q in shapes
        assert all(state(w[-2:])==state(words[(i+1)%len(words)]) for i,w in enumerate(words))
        assert tuple(sum(gram(w)[i] for w in words)/len(words) for i in range(3)) == q
    data = Path(__file__).with_name('ThreeSupport.lean').read_text(encoding='utf8')
    for name, matrices in [('champions', FORMS), ('remaining', shapes)]:
        region = data.split('def '+name+' : List Quadratic := [',1)[1].split(']',1)[0]
        literal = [tuple(F(int(v),110880) for v in s.split(','))
                   for s in re.findall(r'⟨([0-9,]+)⟩',region)]
        assert list(matrices) == literal
    intervals = []
    replacements = {}
    for order in (1,-1):
        for ab,r in short.items():
            best = max(r,key=lambda z: low(z[::order]))
            assert low(best[::order])>=F(13,28)
            replacements[str(ab)+(' forward' if order==1 else ' reverse')] = [
                r[best], str(low(best[::order]))]
        major = tuple(q[::order] for q in FORMS)
        for f in shapes:
            intervals.append(cover(f[::order],major,F(0),F(1)))
    for i,(d,b,a) in enumerate(((27,-40,-25),(113,-50,-215),(1,6,-7))):
        z = tuple(u-v for u,v in zip(FORMS[i],FORMS[i+1]))
        assert z[0]>0 and z[0]*b==2*z[1]*d and z[0]*a==z[2]*d
        lo,hi = ((F(51,100),F(52,100)), (F(61,100),F(62,100)), (F(1),F(1)))[i]
        assert d+b*lo+a*lo*lo>=0>=d+b*hi+a*hi*hi
    points = ((0,1,2),(0,1,0),(0,0,1),(1,-6,4),(1,0,0),(0,2,5),(1,1,1))
    for p in points:
        assert norm3(p)==norm3(p[::-1])==norm3([9-i for i in p])
    print(json.dumps(dict(short_entries=sum(map(len,short.values())),
                          retained_edges=sum(map(len,edges.values())),
                          cycle_forms=len(shapes), maximum_depth=max(d for _,d in intervals),
                          intervals=sum(n for n,_ in intervals), replacements=replacements,
                          directions=[[str(v) for v in w] for w in FORMS],
                          samples=[(list(p),format(norm3(p)**2,'.10f')) for p in points]),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

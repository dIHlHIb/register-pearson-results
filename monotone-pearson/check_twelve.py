"""Degree twelve is attained by a five-bit decision word.

The equations propose candidates. We check both saddle inequalities on
each actual path, including all lengths for the dual certificates.
"""
from fractions import Fraction as F
from itertools import permutations
from math import lcm
from pathlib import Path
import json
from check_quartic import (ONE,Root,add,scale,mul,sub,rem,at,tidy,primitive,signs,det,
                           forms,lincomb,matvec,dot,upper,cycle)
from check_five import variables,quad,monomials,reduce_rows
from check_phases import mod_gcd_degree


def product(f,g):
    out = {}
    for i,x in f.items():
        for j,y in g.items():
            k = tuple(a+b for a,b in zip(i,j))
            out[k] = out.get(k,0)+x*y
    return out


def gradient(A):
    # Partial derivatives of w'Aw divided by two. The last coordinate
    # of w is 1-w0-w1-w2.
    out = []
    for row in A[:-1]:
        p = {}
        for a,b,v in zip(row,A[-1],variables):
            for j,c in v.items():
                p[j] = p.get(j,0)+(a-b)*c
        out.append(p)
    return out


def stationarity(D,E,G):
    a,b,c = map(gradient,(D,E,G))
    out = {}
    for i,j,k in permutations(range(3)):
        s = (-1)**((i>j)+(i>k)+(j>k))
        for m,x in product(product(a[i],b[j]),c[k]).items():
            out[m] = out.get(m,0)+s*x
    return {i:x for i,x in out.items() if x}


def rows(eq):
    ms = monomials(5)[::-1]
    table = []
    for f,d in zip(eq,[2,2,3]):
        assert max(sum(i) for i in f)==d
        for i in monomials(5-d):
            a = product({i:1},f)
            table.append([a.get(v,0) for v in ms])
    return ms,table


def solve_system(eq):
    ms,table = rows(eq)
    piv,M = reduce_rows(table)
    free = [i for i in range(len(ms)) if i not in piv]
    assert len(ms)==56 and len(piv)==44
    d = len(free)
    assert d==12 and all(sum(ms[i])<=4 for i in free)
    def vec(a):
        j = ms.index(a)
        if j in piv:
            return [-M[piv[j]][i] for i in free]
        return [int(t==j) for t in free]
    def reduce(e):
        return [sum(k*vec(a)[j] for a,k in e.items()) for j in range(d)]
    L = {(1,0,0):1,(0,1,0):2,(0,0,1):3}
    cols = [reduce(product({ms[i]:1},L)) for i in free]
    powers = [vec((0,0,0))]
    for _ in range(d):
        powers.append([sum(x*y for x,y in zip(powers[-1],r)) for r in zip(*cols)])
    piv,M = reduce_rows(list(zip(*powers,*(reduce(v) for v in variables))))
    assert list(piv)==list(range(d))
    p = primitive([-r[d] for r in M]+[1])
    W = [tuple(r[d+1+i] for r in M) for i in range(4)]
    D = lcm(*(x.denominator for v in W for x in v))
    z = [tidy(int(x*D) for x in v) for v in W]
    assert add(*z)==(D,) and add(z[0],scale(2,z[1]),scale(3,z[2]))==(0,D)
    return p,z


class Selected(Root):
    def __init__(self,p,lo,hi):
        self.p = p
        d = 10**115
        a,b = lo*d//10**6,hi*d//10**6
        side = signs(at(p,F(a,d)))
        assert side*at(p,F(b,d))<0
        while a+1<b:
            m = (a+b)//2
            if side*at(p,F(m,d))>0:
                a = m
            else:
                b = m
        assert side*at(p,F(a,d))>0>side*at(p,F(b,d))
        self.interval = [a,b,d]
        self.lo = [a**j*d**(len(p)-2-j) for j in range(len(p)-1)]
        self.hi = [b**j*d**(len(p)-2-j) for j in range(len(p)-1)]
        assert self.sign(tuple(i*x for i,x in enumerate(p) if i))==-side

    def bracket(self,v,w):
        # Reduce once before repeatedly comparing multiples of the quotient.
        a,b = rem(v,self.p),rem(w,self.p)
        d = lcm(*(x.denominator for x in a+b))
        return super().bracket(tuple(int(x*d) for x in a),tuple(int(x*d) for x in b))


def lower(root,data,z,k):
    active = [i for i,y in enumerate(z) if root.sign(y)>0]
    assert len(data)==len(active)
    gradients = [matvec(M,z) for _,M in data]
    rows = [[ONE for _ in data]]
    rows.append([(r,) for r,_ in data])
    rows += [[sub(v[i],v[active[-1]]) for v in gradients] for i in active[:-2]]
    den = det(rows)
    s = root.sign(den)
    assert s
    den = scale(s,den)
    nums = []
    for j in range(len(data)):
        rhs = [ONE,(k,),(0,),(0,)]
        q = [r[:j]+[v]+r[j+1:] for r,v in zip(rows,rhs)]
        nums.append(scale(s,det(q)))
    assert root.sign(sub(add(*nums),den))==0
    assert root.sign(sub(add(*(scale(r,g) for (r,_),g in zip(data,nums))),scale(k,den)))==0
    gradient = [dot(nums,row) for row in zip(*gradients)]
    for i,v in enumerate(gradient):
        t = root.sign(sub(v,gradient[active[-1]]))
        assert t>=0 and (i not in active or t==0), (i,t)
    return nums,den


def rank(rows):
    return len(reduce_rows(rows)[0])


def gram_checks(p,z,data,D,E):
    # Every rational quadratic relation on w is spanned by the two ties.
    v = [rem(mul(z[i],z[j]),p) for i in range(4) for j in range(i,4)]
    assert rank([r+(0,)*(12-len(r)) for r in v])==8
    assert rank([[x for row in Q for x in row] for Q in (D,E)])==2
    # Positive combination of these PSD forms has a positive definite
    # restriction to the tangent space, sufficient for the implicit step.
    S = lincomb([(1,M) for _,M in data])
    H = [[S[i][j]-S[i][3]-S[3][j]+S[3][3] for j in range(3)] for i in range(3)]
    assert rank(H)==3


def group(p,patterns):
    for q,degrees in patterns.items():
        assert not any(q%i==0 for i in range(2,q)) and p[-1]%q
        assert not mod_gcd_degree(p,q)
        for j in range(1,13):
            assert mod_gcd_degree(p,q,j)==sum(i for i in degrees if j%i==0)


def witness(k,end,lo,patterns):
    old = json.loads(Path(__file__).with_name('five_checks.json').read_text())
    graph = old['maximal']
    paths = [graph['paths'][i] for i in graph[end]['cycles']]
    data = [cycle('00001',path) for path in paths]
    assert len(data)==4 and data[0][0]!=data[1][0]
    T,P,(D,E) = forms(data)
    G = lincomb([(1,T),(k,P)])
    eq = quad(D),quad(E),stationarity(D,E,G)
    p,z = solve_system(eq)
    r = Selected(p,lo,lo+1000)
    group(p,patterns)
    lean = Path(__file__).with_name('WordTwelve.lean').read_text()
    entry = lean.split('def parameter : List Int :=')[1 if end=='left' else 2]
    assert [int(x) for x in entry.split(']',1)[0].split('[')[1].split(',')]==list(p)
    gram_checks(p,z,data,D,E)
    # The price changes along the tie curve. Check a nonzero coefficient
    # of the determinant in the same algebraic field as the saddle.
    def tangent(M):
        g = matvec(M,z)
        return [sub(u,g[-1]) for u in g[:-1]]
    delta = rem(det([tangent(M) for M in (D,E,P)]),p)
    c = delta[0]
    assert c.numerator*pow(c.denominator,-1,13)%13 == (7 if end=='left' else 1)
    assert all(r.sign(x)>0 for x in z)
    for M in D,E:
        assert r.sign(dot(z,matvec(M,z)))==0
    t,u = [dot(z,matvec(M,z)) for M in (T,P)]
    assert r.sign(t)>0 and r.sign(u)>0
    v = scale(2,mul(add(*z),add(*z)))
    value = add(t,scale(k,u))
    assert len(v)==1 and v[0]>0
    residue = rem(value,p)
    assert len(residue)>1
    assert r.sign(sub(value,scale(F(63,100),v)))>0
    nums,den = lower(r,data,z,k)
    assert all(r.sign(x)>0 for x in nums)
    _,dual = upper('00001',r,z,T,P,normalize=True)
    for a,b in [(t,'intercept'),(u,'price')]:
        assert not r.sign(sub(scale(dual['scale'],a),scale(dual['divisor'],dual[b])))
    return dict(word='00001',ratio=str(k),paths=paths,root_poly=p,root=r.interval,
                factors=patterns,weights=z,dual=dual,rho=r.bracket(value,v),
                slope=r.bracket(u,v),masses=[r.bracket(x,den) for x in nums])


def main():
    from check_complete import EQUAL,times
    cube = times(EQUAL,times(EQUAL,EQUAL))
    assert times(cube,EQUAL)==cube
    a = witness(F(29,20),'left',929000,{13:[1,11],17:[12],131:[2,5,5]})
    b = witness(F(153,100),'right',918000,{61:[1,11],67:[12],139:[1,1,1,2,7]})
    print(json.dumps([a,b],sort_keys=True,indent=2))


if __name__=='__main__':
    main()

"""A threshold with Galois group S8 for five consecutive decisions.

The small quotient computation proposes the weights. Substitution in
the original cycle forms and the full dual inequalities certify them.
"""
from pathlib import Path
from math import gcd,lcm
from itertools import product
from check_complete import EQUAL,times as compose
from check_quartic import (F,add,mul,scale,rem,at,primitive,tidy,Root,cycle,
                           forms,dot,matvec,lower,upper,maximal,json)
from check_phases import mod_gcd_degree

PATHS = [
    [[0,45,1,4,240],
     [45,0,1,4,15]],
    [[10,10,2,7,499]],
    [[0,22,2,5,240],
     [22,16,0,2,23],
     [16,18,1,3,53],
     [18,15,1,2,22],
     [15,10,3,7,501],
     [10,45,1,4,243],
     [45,25,2,5,271],
     [25,31,0,2,40],
     [31,27,1,3,74],
     [27,30,1,2,41],
     [30,37,3,7,1546],
     [37,0,1,4,12]],
    [[16,18,1,3,53],
     [18,15,1,2,22],
     [15,20,2,3,53],
     [20,16,1,2,22]],
    [[18,20,2,3,54],
     [20,18,1,3,54]],
]

# Multivariate polynomials indexed by exponent triples. Use w0,w1,w2 as
# coordinates and eliminate w3 by the sum-to-one constraint.
zero = (0,0,0)
variables = [{tuple(int(a==b) for a in range(3)):1} for b in range(3)]
variables.append({zero:1,**{next(iter(a)):-1 for a in variables}})


def quad(A):
    v = {}
    for r,x in zip(A,variables):
        for c,y in zip(r,variables):
            for i,a in x.items():
                for j,b in y.items():
                    k = tuple(t+u for t,u in zip(i,j))
                    v[k] = v.get(k,0)+c*a*b
    return {i:x for i,x in v.items() if x}


def monomials(m):
    return [(i,j,s-i-j) for s in range(m+1) for i in range(s+1) for j in range(s-i+1)]


def rows(eq):
    ms = monomials(4)[::-1]
    table = []
    for f in eq:
        for i in monomials(2):
            a = {tuple(x+y for x,y in zip(i,j)):v for j,v in f.items()}
            table.append([a.get(v,0) for v in ms])
    return ms,table


def reduce_rows(table):
    M = [[F(x) for x in row] for row in table]
    piv = {}
    for i in range(len(M[0])):
        j = len(piv)
        k = next((v for v in range(j,len(M)) if M[v][i]),None)
        if k is None:
            continue
        M[j],M[k] = M[k],M[j]
        den = M[j][i]
        M[j] = [x/den for x in M[j]]
        for a,r in enumerate(M):
            if a!=j and r[i]:
                M[a] = [x-r[i]*y for x,y in zip(r,M[j])]
        piv[i] = j
    return piv,M


def solve_system(eq):
    ms,table = rows(eq)
    piv,M = reduce_rows(table)
    free = [i for i in range(len(ms)) if i not in piv]
    d = len(free)
    assert d==8 and all(sum(ms[i])<=3 for i in free)
    def vec(a):
        j = ms.index(a)
        if j in piv:
            return [-M[piv[j]][i] for i in free]
        return [int(t==j) for t in free]
    def reduce(e):
        return [sum(k*vec(a)[j] for a,k in e.items()) for j in range(d)]
    L = {(1,0,0):1,(0,1,0):2,(0,0,1):3}
    cols = [reduce({tuple(x+y for x,y in zip(ms[i],j)):v for j,v in L.items()})
            for i in free]
    powers = [vec(zero)]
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
    def __init__(self,p):
        self.p = p
        d = 10**64
        a,b = 924*d//1000,925*d//1000
        assert at(p,F(a,d))>0>at(p,F(b,d))
        # A negative derivative throughout the starting bracket.
        deriv = [(j+1)*v for j,v in enumerate(p[1:])]
        assert sum(c*(b if c>=0 else a)**j*d**(len(p)-2-j)
                   for j,c in enumerate(deriv))<0
        while a+1<b:
            m = (a+b)//2
            if at(p,F(m,d))>0:
                a = m
            else:
                b = m
        assert at(p,F(a,d))>0>at(p,F(b,d))
        self.interval = [a,b,d]
        self.lo = [a**j*d**(len(p)-2-j) for j in range(len(p)-1)]
        self.hi = [b**j*d**(len(p)-2-j) for j in range(len(p)-1)]


def certify_group(p):
    # gcd degrees for f' and X^(q^i)-X. Each reduction is squarefree.
    factors = {19:[8],47:[2,3,3],67:[1,7]}
    for q,parts in factors.items():
        assert p[-1]%q and mod_gcd_degree(p,q)==0
        for j in range(1,9):
            assert mod_gcd_degree(p,q,j)==sum(i for i in parts if j%i==0)
    return factors


OTHER = {
    '00010': ([145,303,184,368],386),
    '00011': ([0,33,783,112,73,0],267),
    '00100': ([147,354,353,146],294),
    '00101': ([113,276,278,333,0,0],233),
    '00110': ([0,584,115,185,115,0],333),
    '01001': ([87,490,175,248,0,0],0),
    '01110': ([0,365,136,135,364,0],228),
}


def exclusions():
    from word_game import game,upper as propose
    from check_complete import verify
    def canonical(w):
        t = ''.join('1' if a=='0' else '0' for a in w)
        return min(w,t,w[::-1],t[::-1])
    words = {canonical(''.join(bits)) for bits in product('01',repeat=5)}
    assert words-{'00000','01010','00001'}==set(OTHER)
    rows = []
    for word,(z,b) in OTHER.items():
        price = F(b,1000)
        # The finite pilot only proposes potentials for the full check.
        _,pi = propose(game(word,limit=12),F(3,2),z,price)
        assert 0<=price<=F(1,2)
        row = dict(weights=z,potentials=list(map(str,pi)),price=str(price),
                   upper='61/100',ratio='3/2')
        row['audit'] = verify(word,row)
        rows.append(row)
    return rows


def main():
    word = '00001'
    cube = compose(EQUAL,compose(EQUAL,EQUAL))
    assert compose(cube,EQUAL)==cube
    data = [cycle(word,path) for path in PATHS]
    T,P,eq = forms(data)
    p,z = solve_system(list(map(quad,eq)))
    factors = certify_group(p)
    lean = Path(__file__).with_name('WordFive.lean').read_text()
    coeff = lean.split('def parameter : List Int :=',1)[1].split(']',1)[0].split('[')[1]
    assert [int(x) for x in coeff.split(',')]==list(p)
    r = Selected(p)
    assert all(r.sign(x)>0 for x in z)
    for Q in eq:
        assert not r.sign(dot(z,matvec(Q,z)))
    t,u = [dot(z,matvec(M,z)) for M in (T,P)]
    v = scale(2,mul(add(*z),add(*z)))
    assert len(v)==1 and v[0]>0
    a,b = rem(t,p),rem(u,p)
    assert a[1]*b[2]!=a[2]*b[1]  # no rational ratio can cancel both powers
    coeff = a[1:3]+b[1:3]
    factor = lcm(*(x.denominator for x in coeff))
    raw = [int(x*factor) for x in coeff]
    lean_c = Path(__file__).with_name('WordConjugates.lean').read_text()
    cs = lean_c.split('def coefficients : List Int :=',1)[1].split(']',1)[0].split('[')[1]
    assert [int(x) for x in cs.split(',')]==[x//gcd(*raw) for x in raw]
    graph,dual = upper(word,r,z,T,P)
    for x,key in [(t,'intercept'),(u,'price')]:
        assert not r.sign(add(scale(dual['scale'],x),scale(-1,dual[key])))
    whole = maximal(word,r,z,graph)
    l,h = whole['left']['bracket'],whole['right']['bracket']
    assert F(145,100)<F(l[0],l[2])<F(l[1],l[2])<F(146,100)
    assert F(152,100)<F(h[0],h[2])<F(h[1],h[2])<F(153,100)
    for k in (F(146,100),F(3,2),F(152,100)):
        nums,_ = lower(r,data,z,k)
        assert all(r.sign(x)>0 for x in nums)
    assert r.sign(u)>0
    assert r.sign(add(t,scale(F(145,100),u),scale(F(-63,100),v)))>0
    # Every other dual price is at most 1/2, hence every other
    # rho-line rises at most 1/4 per unit of the budget ratio. Its
    # highest permitted point on this interval is at most 0.6175.
    other = exclusions()
    for row in other:
        bound = F(row['upper'])+(F(153,100)-F(row['ratio']))*F(row['price'])/2
        assert bound<=F(6175,10000)<F(63,100)
    assert r.sign(add(t,scale(F(3,2),u),scale(F(-65,100),v)))<0
    record = dict(word=word,root_poly=p,weights=z,root=r.interval,factors=factors,
                  cycles=PATHS,dual=dual,maximal=whole,other=other,
                  intercept=r.bracket(t,v),slope=r.bracket(u,v),
                  rho=r.bracket(add(t,scale(F(3,2),u)),v))
    print(json.dumps(record,sort_keys=True,indent=2))


if __name__=='__main__':
    main()

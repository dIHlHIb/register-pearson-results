"""Exact algebraic certificate for the joint 3:2 transition.

The two rational endpoint valuations interpolate to p = (sqrt(100317)-267)/164.
They need not be positive semidefinite. Only their common interpolation at
the true root is used for the convex replacement of arbitrary interiors.
"""
from fractions import Fraction as F
from itertools import product
import json
from check_complete import matrix,code


def square(a,b,p,q):
    return a*a+2*a*b*p+b*b*q


def data(x,n):
    # Contrast = first shift relative to zero, plus p times second minus first.
    v = [x[j+1]-x[j] for j in range(n+1)]
    s = sum(v[:-1])
    d = sum(v[1:])
    t = sum((2*j-n+1)*v[j] for j in range(n))
    k = sum((2*j-n+1)*v[j+1] for j in range(n))
    return s,d,t,k


def costs(x,n,p,q):
    S,B,T,K = data(x,n)
    return square(S,B,p,q)/n+3*square(T,K,p,q)/(n*max(1,n*n-1))


def cases():
    for n in range(1,8):
        for x in product((0,1),repeat=n+2):
            yield n,x,False
    for w in product((0,1),repeat=7):
        yield 8,w[:3]+(w[3],)*4+w[4:],True


def representative(n,x,long,p,q):
    a,b = code(x[:2]),code(x[n:])
    charge = matrix(x,n)
    if not long:
        return a,b,charge,[costs(x,n,p,q)]
    # All lengths n+j, j>=0. Determine exact projected numerator using
    # moments at j=0 and j=1. Values at j=0..3 determine a cubic.
    s,d,t,k = data(x,n)
    u = x[:4]+(x[3],)+x[4:]
    s1,d1,t1,k1 = data(u,n+1)
    assert s == s1 and d == d1 and matrix(u,n+1) == charge
    return a,b,charge,[(square(s,d,p,q)*(l*l-1)+
                        3*square(t+(l-n)*(t1-t),k+(l-n)*(k1-k),p,q))/(l*(l*l-1))
                       for l in range(n,n+4)]


def potentials(p,q,T,P):
    weights = {}
    records = [representative(n,x,long,p,q) for n,x,long in cases()]
    for a,b,charge,values in records:
        for i,c in enumerate(charge):
            if c>=10**6:
                continue
            u,v = 3*a+i//3,3*b+i%3
            z = max(values)-T-P*c
            if (u,v) not in weights or z>weights[u,v]:
                weights[u,v] = z
    pi = [F(0)]*12
    for _ in range(11):
        for (u,v),z in weights.items():
            pi[v] = max(pi[v],pi[u]+z)
    for (u,v),z in weights.items():
        assert z<=pi[v]-pi[u]
    return pi,records


def endpoint(p):
    q = (177-534*p)/164
    C = (38-32*p+7*q)/20
    assert C == (621-138*p+311*q)/420
    P = 6*((344-92*p+79*q)/210-C)
    T = C-F(3,2)*P
    assert (72-48*p+38*q)/45 == C-P/6
    assert 622*p-138>0 and 76*p-48<0 and 158*p-92<0
    assert min(P,T)>0
    pi,rows = potentials(p,q,T,P)
    for a,b,charge,values in rows:
        u = min(T+P*c+pi[3*b+i%3]-pi[3*a+i//3]
                for i,c in enumerate(charge) if c<10**6)
        if len(values)==1:
            assert u>=values[0]
            continue
        def g(t):
            return (u-values[t])*(8+t)*((8+t)**2-1)
        z = [g(i) for i in range(4)]
        first = z[1]-z[0]
        second = z[2]-2*z[1]+z[0]
        third = z[3]-3*z[2]+3*z[1]-z[0]
        assert third==6*u and third>=0
        gap = z[0]
        for _ in range(80):
            assert gap>=0
            if first>=0 and second>=0:
                break
            gap,first,second = gap+first,first+second,second+third
        else:
            raise AssertionError('tail incomplete')
    return dict(p=str(p),q=str(q),price=str(P),T=str(T),potentials=list(map(str,pi)))


def cycles():
    # Five integers per edge are the two states, cost, length and packed bits.
    paths = [[[3,5,2,3,9],[5,3,1,4,17]],
             [[0,6,2,6,188],[6,2,2,3,6],[2,5,1,2,4],[5,9,1,3,25],
              [9,3,2,6,67],[3,11,2,3,25],[11,8,1,2,11],[8,0,1,3,6]]]
    paths += [[[2,5,1,2,4],[5,3,1,4,17],[3,11,2,3,25],[11,8,1,2,11],
               [8,6,1,4,46],[6,2,2,3,6]],
              [[0,6,2,6,188],[6,8,2,3,22],[8,0,1,3,6]]]
    def row(cycle,p,ratio=F(3,2)):
        total = F(0)
        for j,(u,v,c,n,bits) in enumerate(cycle):
            x = tuple(bits>>i & 1 for i in range(n+2))
            assert u//3 == code(x[:2]) and v//3 == code(x[n:])
            assert v == cycle[(j+1)%len(cycle)][0]
            assert matrix(x,n)[3*(u%3)+v%3] <= c
            value = costs(x,n,p,p*p)
            # Compare with an independent computation on the original windows.
            y = [(1-p)*x[j+1]+p*x[j+2]-x[j] for j in range(n)]
            r = sum((2*j+1-n)*y[j] for j in range(n))
            assert value == sum(y)**2/n+3*r*r/(n*(n*n-1))
            total += value
        assert sum(e[2] for e in cycle) == ratio*len(cycle)
        return total/len(cycle)
    for p in [F(0),F(1),F(2)]:
        assert row(paths[0],p) == (38-32*p+7*p*p)/20
        assert row(paths[1],p) == (621-138*p+311*p*p)/420
        assert row(paths[2],p,F(4,3)) == (72-48*p+38*p*p)/45
        assert row(paths[3],p,F(5,3)) == (344-92*p+79*p*p)/210
    return paths


def middle():
    from check_complete import verify,coefficients,moments
    potential = ['1/12','0','0','3/4','3/4','0','0','1/12']
    audit = verify('0110',dict(weights=[0,1,1,0],potentials=[s for s in potential for _ in range(3)],
                                ratio='5/4',price='0',upper='5/8'))
    path = [[3,11,2,3,25],[11,20,1,2,27],[20,12,1,3,38],[12,3,1,2,4]]
    dots = [F(0)]*4
    for j,(u,v,c,n,bits) in enumerate(path):
        x = tuple(bits>>i & 1 for i in range(n+3))
        assert u//3 == code(x[:3]) and v//3 == code(x[n:])
        assert matrix(x,n)[3*(u%3)+v%3] <= c
        assert v == path[(j+1)%len(path)][0]
        s,t = moments([-1,1,1,-1],x,n)
        for i in range(4):
            f,g = moments(coefficients('0110',[int(h==i) for h in range(4)]),x,n)
            dots[i] += F(s*f,2*n)+F(3*t*g,2*n*(n*n-1))
    assert dots == [5]*4 and sum(e[2] for e in path)==5
    return dict(upper=audit,lower=path,potentials=potential,R='5/8')


def main():
    a,b = F(30322311,10**8),F(30322312,10**8)
    def eq(p):
        return 164*p*p+534*p-177
    assert eq(a)<0<eq(b)
    assert -32+14*b<0 and -138+622*a>0
    print(json.dumps(dict(triple=dict(endpoints=[endpoint(a),endpoint(b)],cycles=cycles()),
                          middle=middle()),sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
